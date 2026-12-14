import HanoiReplayGeneral
import HanoiEssentialShadows

/-! Finite obstruction sets at each slope, uniformly in the peg count.
The two paths can be shortened by deleting a disk with many moves.
The arm bounds use only the preceding peg count. -/
namespace Hanoi.Replay.General
open Essential Propagation

variable {p m μ D a b z i t : Nat} {U V : Word p}

def Paid (μ D m : Nat) (U V : Word p) : Prop :=
  ∃ j k, ∃ X Y : Word p, Plays j X ∧ X.Sublist U ∧ Plays k Y ∧ Y.Sublist V ∧
    2*μ*m + X.length + Y.length ≤ U.length + V.length + μ*(j+k) + D

/-- If this pair fails, deleting any disk that costs at least twice
the replay weight gives another failure on a smaller common board. -/
theorem Paid.extend {W Z : Word p} {s : Nat} (small : Paid μ D s W Z)
    (left : W.Sublist U) (right : Z.Sublist V)
    (budget : 2*μ*m + W.length + Z.length ≤ 2*μ*s + U.length + V.length) :
    Paid μ D m U V := by
  obtain ⟨j,k,X,Y,hx,l,hy,r,pay⟩ := small
  exact ⟨j,k,X,Y,hx,l.trans left,hy,r.trans right,by omega⟩

def Light (μ : Nat) (xs ys : List (Move m p)) : Prop :=
  ∀ d : Fin m, work (fun j => j = d) xs + work (fun j => j = d) ys < 2*μ

def OnLight (p μ D : Nat) : Prop :=
  ∀ {m} (c : Board m p) (xs ys : List (Move m p)) (P Q : Fin p),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light μ xs ys →
    Paid μ D m (word c xs) (word c ys)

theorem price_of_light (s : OnLight p μ D) : PairPrice p μ D := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro c xs ys P Q ne lx ly ox oy cover
    suffices good : Paid μ D m (word c xs) (word c ys) by
      simpa only [Paid,length_word] using good
    by_cases thin : Light μ xs ys
    · exact s c xs ys P Q ne lx ly ox oy cover thin
    obtain ⟨d,heavy⟩ := Classical.not_forall.mp thin
    let A : Fin m → Prop := fun j => ¬j = d
    have size : count A + 1 = m := by
      have eq := count_compl (fun j => j = d)
      rw [count_one] at eq
      exact (Nat.add_comm _ _).trans eq
    obtain ⟨as,u⟩ := focusRanks A lx
    obtain ⟨bs,v⟩ := focusRanks A ly
    have smaller : Paid μ D (count A) (word (c ∘ (ranks A).get) as)
        (word (c ∘ (ranks A).get) bs) := by
      simpa only [Paid,length_word] using
       ih (count A) (by omega) _ as bs P Q ne u.legal v.legal
        (ox.sub u.letters) (oy.sub v.letters)
        (fun j => (cover _).imp (u.hit j) (v.hit j))
    apply smaller.extend u.letters v.letters
    have split (ls : List (Move m p)) : work (fun j => j = d) ls + work A ls = ls.length :=
      work_split (fun _ a b => b a) (fun j _ => Classical.em (j=d))
    have eq := congrArg (fun n => 2*μ*n) size
    simp only [Nat.mul_add,Nat.mul_one] at eq
    simp only [length_word,u.len,v.len]
    have := split xs
    have := split ys
    omega

/-- A construction may delete letters from an arm and prepend an
arbitrary legal preparation avoiding a second peg. The augmented
word is required to move all a disks. No bound on a is assumed. -/
def Prepares (a c : Nat) (U V W : Word p) : Prop :=
  V.Sublist W ∧ Plays a (U++V) ∧
  (∃ P Q : Fin p, P ≠ Q ∧ Avoids P (U++V) ∧ Avoids Q U) ∧ U.length = c

theorem prepared_arm_upto {W X Y : Word (i+4)} {c : Nat} (prev : ∀ j, j ≤ t → Price i j)
    (prep : Prepares a c X Y W) :
    Score (2^(t+1)) W (2*2^(t+1)*a + (W.length-Y.length)) (A i t+c) := by
  obtain ⟨inc,aug,⟨P,Q,diff,off,away⟩,rfl⟩ := prep
  have full := aug.omit off
  rw [List.map_append] at full
  have price := Support.suffix (line i t (fun j hj => prev j (by omega))) (by omega) (prev t (by omega)) full
    (off.parts.1.mapOmit away diff)
  have score := price.map (liftPeg P) (fun _ _ => lift_inj P)
  have restore :
      ((X++Y).map (renameEdge (omitPeg P))).map (renameEdge (liftPeg P)) = X++Y := by
    obtain ⟨c,xs,_,_,eq⟩ := aug
    rw [← eq] at off ⊢
    exact off.restore
  rw [List.map_append,List.map_append] at restore
  rw [List.append_inj_right restore (by simp),List.length_map] at score
  exact score.sub inc (by unfold A; have := inc.length_le; omega)

theorem prepared_arm {W X Y : Word (i+4)} {c : Nat} (prev : AllPrices i)
    (prep : Prepares a c X Y W) :
    Score (2^(t+1)) W (2*2^(t+1)*a + (W.length-Y.length)) (A i t+c) :=
  prepared_arm_upto (fun j _ => prev j) prep

/-- Both preparations are independent. The remaining charge is
exactly the deficit on the common pegs. Used for projected boards
and virtual towers, without the original cap on replay sizes. -/
theorem prepared_pair_upto {U V X Y W Z : Word (i+5)} {c d : Nat}
    (prev : ∀ j, j ≤ t → Price (i+1) j)
    (left : Prepares a c U X W) (right : Prepares b d V Y Z)
    (gain : 2*2^(t+1)*m + K i (t+1) + c+d ≤
      2*2^(t+1)*(a+b) + (W.length-X.length) + (Z.length-Y.length)) :
    Paid (2^(t+1)) (charge (i+2) t) m W Z := by
  have l := prepared_arm_upto (t := t) prev left
  have r := prepared_arm_upto (t := t) prev right
  apply pair_of_scores l r
  rw [Nat.mul_add] at gain
  have eq := overlap_constant i t
  omega

theorem prepared_pair {U V X Y W Z : Word (i+5)} {c d : Nat}
    (prev : AllPrices (i+1))
    (left : Prepares a c U X W) (right : Prepares b d V Y Z)
    (gain : 2*2^(t+1)*m + K i (t+1) + c+d ≤
      2*2^(t+1)*(a+b) + (W.length-X.length) + (Z.length-Y.length)) :
    Paid (2^(t+1)) (charge (i+2) t) m W Z :=
  prepared_pair_upto (fun j _ => prev j) left right gain

/-- Three elementary choices on each arm: keep the active disks,
use the lower-peg replay, or erase all letters. Every one of the
nine combinations has to miss the target in a failing instance. -/
def choices (μ A a len : Nat) : Nat :=
  max (μ*a) (max (2*μ*a-A) len)

theorem choices_score {A : Nat} (active : Plays a U)
    (free : Score μ U (2*μ*a) A) : Score μ U (choices μ A a U.length) 0 := by
  unfold choices
  by_cases h : max (2*μ*a-A) U.length ≤ μ*a
  · rw [Nat.max_eq_left h]
    exact active.keep (by omega)
  rw [Nat.max_eq_right (by omega : μ*a ≤ max (2*μ*a-A) U.length)]
  by_cases enough : 2*μ*a-A ≤ U.length
  · rw [Nat.max_eq_right enough]
    exact Score.empty (by omega)
  rw [Nat.max_eq_left (by omega : U.length ≤ 2*μ*a-A)]
  exact free.weaken (by omega)

theorem lower_arm_upto (prev : ∀ j, j < t+2 → Price i j) {P : Fin (i+4)} {W : Word (i+4)}
    (play : Plays a W) (off : Avoids P W) :
    Score (2^(t+1)) W (choices (2^(t+1)) (A i t) a W.length) 0 ∧
    4*2^(t+1)*a ≤ W.length + K i (t+2) := by
  constructor
  · apply choices_score play
    exact Support.freeOff (k := i+2) (line i t (fun j hj => prev j (by omega))) (by omega) (prev t (by omega)) play off
  obtain ⟨Z,act,rfl⟩ := play.shrink off
  have h := Support.play (line i (t+2) prev) act
  rw [List.length_map,Nat.mul_assoc 4,← scale]
  exact h

def Window (i t m a b u v : Nat) : Prop :=
  let μ := 2^(t+1)
  choices μ (A i t) a u + choices μ (A i t) b v + charge (i+1) t < 2*μ*m ∧
  4*μ*a ≤ u + K i (t+2) ∧ 4*μ*b ≤ v + K i (t+2)

def Cases (i t : Nat) : Prop :=
  ∀ {m} (c : Board m (i+4)) (xs ys : List (Move m (i+4))) (P Q : Fin (i+4)),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light (2^(t+1)) xs ys →
    Window i t m (count (Visits xs)) (count (Visits ys)) xs.length ys.length →
    Paid (2^(t+1)) (charge (i+1) t) m (word c xs) (word c ys)

theorem price_of_cases_upto (prev : ∀ j, j < t+2 → Price i j) (s : Cases i t) : Price (i+1) t := by
  apply price_of_light
  intro m c xs ys P Q ne lx ly ox oy cover thin
  obtain ⟨l,hl⟩ := lower_arm_upto (t := t) prev (active c xs lx) ox
  obtain ⟨r,hr⟩ := lower_arm_upto (t := t) prev (active c ys ly) oy
  simp only [length_word] at l r hl hr
  by_cases window : Window i t m (count (Visits xs)) (count (Visits ys)) xs.length ys.length
  · exact s c xs ys P Q ne lx ly ox oy cover thin window
  apply pair_of_scores l r
  unfold Window at window
  dsimp only at window
  omega

theorem price_of_cases (prev : AllPrices i) (s : Cases i t) : Price (i+1) t :=
  price_of_cases_upto (fun j _ => prev j) s

variable {u v : Nat}

private theorem mul_union (μ : Nat) (cover : a+b=m+z) :
    2*μ*a + 2*μ*b = 2*μ*m + 2*μ*z := by
  rw [← Nat.mul_add,cover,Nat.mul_add]

/-- The test at each peg count and each slope has finitely many
inputs. These bounds do not require deciding a replay maximum. -/
theorem Window.bounds (h : Window i t m a b u v) (cover : a+b=m+z) :
    let μ := 2^(t+1)
    let D := charge (i+1) t
    D + μ*z < μ*m ∧
    2*μ*z + D < 2*A i t ∧
    2*μ*m + 4*μ*z + D < 2*K i (t+2) ∧
    u + v + D < 2*μ*m := by
  let μ := 2^(t+1)
  have all := mul_union μ cover
  have eq := congrArg (fun x => μ*x) cover
  simp only [Nat.mul_add] at eq
  unfold Window choices at h
  dsimp only at h ⊢
  simp only [Nat.mul_assoc 2,Nat.mul_assoc 4] at all h ⊢
  dsimp only [μ] at all eq
  omega

theorem Window.shared (h : Window (i+1) t m a b u v) (cover : a+b=m+z) :
    2*2^(t+1)*z < K i (t+1) := by
  have low := (h.bounds cover).2.1
  have high := overlap_constant i t
  rw [show i+1+1=i+2 by omega] at low
  omega

/-- Summing the per-disk cap without assuming that every disk moves. -/
private theorem capped (xs : List (Move m p)) (M : Nat)
    (limit : ∀ d, work (fun j => j = d) xs ≤ M) :
    xs.length ≤ M * count (Visits xs) := by
  classical
  have aux (A : Fin m → Prop) : work A xs ≤ M * count A := by
    induction eqk : count A using Nat.strongRecOn generalizing A with
    | ind k ih =>
      by_cases has : ∃ d, A d
      · obtain ⟨d,hd⟩ := has
        let B : Fin m → Prop := fun j => A j ∧ j ≠ d
        have sz : count B + 1 = k := (count_remove hd).trans eqk
        have rest := ih (count B) (by omega) B rfl
        have split (ls : List (Move m p)) :
            work A ls = work B ls + work (fun j => j = d) ls := by
          induction ls with
          | nil => rfl
          | cons a ls rec =>
            by_cases e : a.1 = d
            · simp [work,List.countP_cons,B,e,hd] at rec ⊢
              omega
            · by_cases act : A a.1 <;> simp [work,List.countP_cons,B,e,act] at rec ⊢ <;> omega
        rw [split xs,← sz,Nat.mul_add,Nat.mul_one]
        have := limit d
        omega
      · have nil (ls : List (Move m p)) : work A ls = 0 := by
          induction ls with
          | nil => rfl
          | cons a ls rec =>
            have no : ¬A a.1 := fun h => has ⟨_,h⟩
            simpa [work,List.countP_cons,no] using rec
        rw [nil]; omega
  have eq : work (Visits xs) xs = xs.length := by
    have split : work (Visits xs) xs + work (fun _ => False) xs = xs.length :=
      work_split (fun _ _ b => b) (fun _ v => .inl v)
    simpa [work] using split
  exact eq ▸ aux (Visits xs)

theorem Light.arm {xs ys : List (Move m p)} (h : Light μ xs ys) :
    xs.length ≤ (2*μ-1)*count (Visits xs) ∧ ys.length ≤ (2*μ-1)*count (Visits ys) := by
  constructor <;> apply capped <;> intro d <;> have := h d <;> omega

/-- Explicit first remaining six-peg window. The two arm sizes are
counts of active disks, not their lengths or the tower disk count. -/
theorem six_first {xs ys : List (Move m 6)}
    (h : Window 2 0 m (count (Visits xs)) (count (Visits ys)) xs.length ys.length)
    (thin : Light 2 xs ys) (cover : ∀ d, Visits xs d ∨ Visits ys d) :
    let z := count (fun d => Visits xs d ∧ Visits ys d)
    z ≤ 6 ∧ 28+z ≤ m ∧ m+z ≤ 76 ∧
    8 + 2*z ≤ count (Visits xs) ∧ count (Visits xs) ≤ 38 ∧
    8 + 2*z ≤ count (Visits ys) ∧ count (Visits ys) ≤ 38 := by
  have eq := count_union cover
  have caps := thin.arm
  unfold Window choices A at h
  simp only [charge,K,threeDeficit,IntervalBound.tri] at h
  dsimp only
  omega

/-- Active disks in one arm of a light pair, projected onto the
usable pegs. This retains the actual per-disk counts. -/
private theorem work_moves (d : Fin m) (ls : List (Move m p)) :
    work (fun j => j = d) ls = movesOf [d] ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    by_cases hit : a.1 = d <;> simp [work,movesOf,List.countP_cons,hit] at ih ⊢ <;> exact ih

private theorem moved (d : Fin m) (ls : List (Move m p)) :
    0 < movesOf [d] ls ↔ Visits ls d := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp h
    exact ⟨a,ha,by simpa using e⟩
  · rintro ⟨a,ha,e⟩
    exact List.countP_pos_iff.mpr ⟨a,ha,by simp [e]⟩

theorem cap_arm {k : Nat} {c : Board m (k+3)} {xs : List (Move m (k+3))}
    {P : Fin (k+3)} (leg : LegalPath c xs) (off : Avoids P (word c xs))
    (thin : ∀ d : Fin m, work (fun j => j = d) xs < 2*2^(t+1)) :
    count (Visits xs) ≤ 1 + k * (MoveCapacity.limit k t + 1) := by
  let f := (ranks (Visits xs)).get
  have hit (j) : Visits xs (f j) := mem_ranks.mp (List.get_mem ..)
  have kept : Throughout (fun u => ∀ i, u (f i) ≠ P) c xs := by
    apply throughout_of_prefixes
    intro us vs eq i atP
    exact off.stays (off.start (hit i)) ⟨us,vs,eq,atP⟩
  obtain ⟨ls,legal,_,_,moves⟩ := replay_counts f (order_get _ (ranks_sorted _))
    (· ≠ P) (omitPeg P) (fun _ _ => omit_inj) c xs leg kept
  apply EssentialShadows.capacity_from_evacuation (MoveCapacity.dyadic_capacity k t)
    (omitPeg P ∘ c ∘ f) ls legal
  · intro d
    rw [← moved,moves]
    exact (moved ..).mpr (hit _)
  · intro d
    rw [moves]
    have lim := thin (f d)
    rw [work_moves,Nat.pow_succ] at lim
    omega

/-- Join the arms by reversing the left arm. The common board gives
a genuine legal path with the same total cap. -/
theorem cap_total {k : Nat} {c : Board m (k+2)} {xs ys : List (Move m (k+2))}
    (lx : LegalPath c xs) (ly : LegalPath c ys)
    (cover : ∀ d, Visits xs d ∨ Visits ys d) (thin : Light (2^(t+1)) xs ys) :
    m ≤ 1 + k * (MoveCapacity.limit k t + 1) := by
  obtain ⟨back,legal,last,_,same⟩ := path_backwards_counts c xs lx
  have both : LegalPath (run c xs) (back++ys) :=
    (legalPath_append ..).mpr ⟨legal,by rw [last]; exact ly⟩
  have total (d : Fin m) :
      movesOf [d] (back++ys) = movesOf [d] xs + movesOf [d] ys := by
    rw [movesOf_append,MoveCapacity.count_as_beq d back,MoveCapacity.count_as_beq d xs,same]
  apply EssentialShadows.capacity_from_evacuation (MoveCapacity.dyadic_capacity k t) _ _ both
  · intro d
    rw [← moved,total]
    have side := cover d
    rw [← moved,← moved] at side
    omega
  · intro d
    have lim := thin d
    rw [work_moves,work_moves,Nat.pow_succ] at lim
    rw [total]
    omega

theorem first_six_sizes {c : Board m 6} {xs ys : List (Move m 6)} {P Q : Fin 6}
    (lx : LegalPath c xs) (ly : LegalPath c ys)
    (ox : Avoids P (word c xs)) (oy : Avoids Q (word c ys))
    (cover : ∀ d, Visits xs d ∨ Visits ys d) (thin : Light 2 xs ys) :
    count (Visits xs) ≤ 31 ∧ count (Visits ys) ≤ 31 ∧ m ≤ 61 := by
  exact ⟨cap_arm (k := 3) (t := 0) lx ox (fun d => by have := thin d; omega),
    cap_arm (k := 3) (t := 0) ly oy (fun d => by have := thin d; omega),
    cap_total (k := 4) (t := 0) lx ly cover thin⟩

/-- In the first missing slope, all six-peg pairs outside this
explicit finite range are eliminated. The remaining predicate is
still an assumption, not a completed enumeration. -/
def SixCore : Prop :=
  ∀ {m} (c : Board m 6) (xs ys : List (Move m 6)) (P Q : Fin 6),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light 2 xs ys →
    let a := count (Visits xs)
    let b := count (Visits ys)
    let z := count (fun d => Visits xs d ∧ Visits ys d)
    z ≤ 6 → 28+z ≤ m → m ≤ 61 → m+z ≤ 62 →
    8+2*z ≤ a → a ≤ 31 → 8+2*z ≤ b → b ≤ 31 →
    xs.length + ys.length + 54 < 4*m →
    Window 2 0 m a b xs.length ys.length →
    Paid 2 54 m (word c xs) (word c ys)

theorem first_price (core : SixCore) : Price 3 0 := by
  have first : Cases 2 0 := by
    intro m c xs ys P Q ne lx ly ox oy cover thin win
    obtain ⟨zmax,low,_,xmin,_,ymin,_⟩ := six_first win thin cover
    obtain ⟨xmax,ymax,total⟩ := first_six_sizes lx ly ox oy cover thin
    have sz := count_union cover
    have len := (win.bounds sz).2.2.2
    have d : charge 3 0 = 54 := by simp [charge,K,threeDeficit,IntervalBound.tri]
    rw [show 2+1=3 by decide,d] at len ⊢
    exact core c xs ys P Q ne lx ly ox oy cover thin zmax low total (by omega)
      xmin xmax ymin ymax len win
  intro m
  exact price_of_cases five first

/-- The exact tower and essential cells reached by this one test. -/
theorem six_tower (core : SixCore) (e : Nat) (fit : e ≤ 20) :
    distance 3 (15+e) = 49+8*e := by
  have next : ∀ j, j < 1 → Price 3 j := by
    intro j hj
    rw [show j=0 by omega]
    exact first_price core
  have h := tower_cell 3 1 e (by simpa [width] using fit) next
  simpa [start,cost,base] using h

theorem six_essential (core : SixCore) (e : Nat) (fit : e ≤ 35) :
    EssentialLowerBound (35+e) 6 (55+4*e) ∧ ChangingPath (35+e) 6 (55+4*e) := by
  have next : ∀ j, j < 1 → Price 3 j := by
    intro j hj
    rw [show j=0 by omega]
    exact first_price core
  obtain ⟨f,path,price,lo⟩ := essential 3 1 e (by simpa [width] using fit) next
  simp [cost,base] at price
  simp [start] at path lo
  rw [show 55+4*e=f by omega]
  exact ⟨lo,path⟩

/-- The next price addresses new tower sizes. The previous price
alone only reaches the already known tower range through 35. -/
def SixSecond : Prop :=
  ∀ {m} (c : Board m 6) (xs ys : List (Move m 6)) (P Q : Fin 6),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light 4 xs ys →
    let a := count (Visits xs)
    let b := count (Visits ys)
    let z := count (fun d => Visits xs d ∧ Visits ys d)
    z ≤ 10 → 49+z ≤ m → m+2*z ≤ 135 →
    14+2*z ≤ a → a+z ≤ 72 → 14+2*z ≤ b → b+z ≤ 72 →
    xs.length + ys.length + 194 < 8*m →
    Window 2 1 m a b xs.length ys.length →
    Paid 4 194 m (word c xs) (word c ys)

theorem second_price (core : SixSecond) : Price 3 1 := by
  have second : Cases 2 1 := by
    intro m c xs ys P Q ne lx ly ox oy cover thin win
    have sz := count_union cover
    have w := win
    unfold Window choices A at w
    simp only [charge,K,threeDeficit,IntervalBound.tri] at w
    have d : charge 3 1 = 194 := by simp [charge,K,threeDeficit,IntervalBound.tri]
    rw [show 2+1=3 by decide,d]
    apply core c xs ys P Q ne lx ly ox oy cover thin
    all_goals first | exact win | omega
  intro m
  exact price_of_cases five second

theorem six_through_seventy (first : SixCore) (second : SixSecond) (e : Nat) (fit : e ≤ 35) :
    distance 3 (35+e) = 209+16*e := by
  have next : ∀ j, j < 2 → Price 3 j := by
    intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · exact first_price first
    · exact second_price second
  have h := tower_cell 3 2 e (by simpa [width] using fit) next
  simpa [start,cost,base] using h

/-- Only the finite cases at each level from six pegs on are needed
for this reduction. There are still infinitely many levels. -/
theorem prices_of_cases (cases : ∀ i t, Cases (i+2) t) (i : Nat) : AllPrices i := by
  match i with
  | 0 => exact three
  | 1 => exact four
  | i+2 =>
    induction i with
    | zero => exact five
    | succ i ih =>
      intro t
      exact price_of_cases ih (cases i t)

theorem all_towers (cases : ∀ i t, Cases (i+2) t) (i n : Nat) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
    TowerLowerBound n (i+3) (distance i n) :=
  frame_stewart i n (prices_of_cases cases i)

/-- The implication in move-level terms. A split plan attaining f
exists, all split plans cost at least f, and so do all legal paths. -/
theorem exact_of_cases (cases : ∀ i t, Cases (i+2) t) (i n : Nat)
    (a b : Fin (i+3)) (ab : a ≠ b) :
    ∃ f, Plan i n f ∧ (∀ g, Plan i n g → f ≤ g) ∧
      (∃ ms : List (Move n (i+3)), LegalPath (fun _ => a) ms ∧
        run (fun _ => a) ms = (fun _ => b) ∧ ms.length = f) ∧
      ∀ ms : List (Move n (i+3)), LegalPath (fun _ => a) ms →
        run (fun _ => a) ms = (fun _ => b) → f ≤ ms.length := by
  obtain ⟨plan,best,low⟩ := all_towers cases i n
  obtain ⟨ms,leg,last,hi⟩ := plan.transfer a b
  exact ⟨_,plan,best,⟨ms,leg,last,Nat.le_antisymm hi (low a b ab ms leg last)⟩,low a b ab⟩

/-- The first open peg count does not depend on any hypothesis for
other peg counts. A failure of the tower equality in cell t forces
one of the finitely many earlier six-peg tests to fail. -/
theorem six_obstruction (t e : Nat) (room : e ≤ width 3 (t+2))
    (fail : distance 3 (start 3 (t+2)+e) ≠ cost 3 (t+2) e) :
    ∃ j, j < t ∧ ¬Cases 2 j := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply tower_cell 3 t e room
  intro j hj
  have pass : Cases 2 j := by
    apply Classical.byContradiction
    exact fun miss => no ⟨j,hj,miss⟩
  intro m
  exact price_of_cases five pass

/-- At a fixed cell on r+5 pegs, only a finite set of indices remains.
The lower peg counts require one extra slope per peg removed. -/
def Tests (r k : Nat) : Prop :=
  ∀ h j, h < r → h+j+1 < r+k → Cases (h+2) j

theorem finite_prices (r k : Nat) (tests : Tests r k) :
    ∀ j, j < k → Price (r+2) j := by
  induction r generalizing k with
  | zero => exact fun j _ => five j
  | succ r ih =>
    intro j hj
    have lower : Tests r (k+1) := by
      intro h s hh hs
      exact tests h s (by omega) (by omega)
    have prev : ∀ s, s < j+2 → Price (r+2) s :=
      fun s hs => ih (k+1) lower s (by omega)
    intro m
    exact price_of_cases_upto prev (tests r j (by omega) (by omega))

theorem finite_tower (r k e : Nat) (room : e ≤ width (r+2) (k+2)) (tests : Tests r k) :
    distance (r+2) (start (r+2) (k+2)+e) = cost (r+2) (k+2) e :=
  tower_cell _ _ _ room (finite_prices r k tests)

theorem finite_essential (r k e : Nat) (room : e ≤ width (r+2) (k+3)) (tests : Tests r k) :
    ∃ f, ChangingPath (start (r+2) (k+3)+e) (r+5) f ∧
      4*f = cost (r+2) (k+3) e + 2*(r+2)+5 ∧
      EssentialLowerBound (start (r+2) (k+3)+e) (r+5) f :=
  essential _ _ _ room (finite_prices r k tests)

/-- A tower failure at any peg count >= 5 localizes to a failing
bounded pair on at least six and at most the original number of pegs. -/
theorem finite_obstruction (r k e : Nat) (room : e ≤ width (r+2) (k+2))
    (fail : distance (r+2) (start (r+2) (k+2)+e) ≠ cost (r+2) (k+2) e) :
    ∃ h j, h < r ∧ h+j+1 < r+k ∧ ¬Cases (h+2) j := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply finite_tower r k e room
  intro h j hp hj
  apply Classical.byContradiction
  exact fun miss => no ⟨h,j,hp,hj,miss⟩

end Hanoi.Replay.General
