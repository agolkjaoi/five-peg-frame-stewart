import HanoiReplayOwnership

/-! Conditions on the actual trajectories of any failing pair, with
arbitrary independent erasures on both sides. -/
namespace Hanoi.Replay.General
open Essential Propagation Virtual

variable {p i n t credit : Nat} {P Q : Fin p} {c : Board n p}
    {xs ys : List (Move n p)} {X Y : Fin n → Prop} {T : List (Fin p)}

/-- Any disk on the set no larger than every retained resident must
itself have moved. Otherwise no retained visitor of sufficient rank
could ever be on its peg. -/
theorem swept_moves (h : Sweeps c xs X T) (leg : LegalPath c xs)
    (live : ∀ j, X j → Visits xs j)
    {d : Fin n} (mem : c d ∈ T) (least : ∀ j, X j → c j ∈ T → d ≤ j) : Visits xs d := by
  obtain ⟨j,k,x,init,y,jk,seen⟩ := h _ mem
  have dj := least _ x init
  by_cases e : d=k
  · exact e.symm ▸ live _ y
  apply Classical.byContradiction
  intro idle
  exact idle (seen.activation leg (show d < k by omega) (live _ y)
    (run_stationary c d xs (fun m hm eq => idle ⟨_,hm,eq⟩)))

def SharedFirst (c : Board n p) (xs ys : List (Move n p)) (T : List (Fin p)) : Prop :=
  ∃ d, c d ∈ T ∧ (∀ j, c j ∈ T → d ≤ j) ∧ Visits xs d ∧ Visits ys d

theorem shared_first (lx : LegalPath c xs) (ly : LegalPath c ys)
    (x : ∀ j, X j → Visits xs j) (y : ∀ j, Y j → Visits ys j)
    (room : 2 ≤ T.length) (l : Sweeps c xs X T) (r : Sweeps c ys Y T) :
    SharedFirst c xs ys T := by
  have any : ∃ j, c j ∈ T := by
    cases T with
    | nil => simp at room
    | cons A S =>
      obtain ⟨j,_,_,hit,_⟩ := l A List.mem_cons_self
      exact ⟨j,hit⟩
  obtain ⟨j,mem⟩ := any
  obtain ⟨_,⟨d,rfl,init⟩,least⟩ := least_witness
    (A := fun s => ∃ i, (i : Fin n).val = s ∧ c i ∈ T) ⟨_,j,rfl,mem⟩
  have small (k) (m : c k ∈ T) : d ≤ k := least _ ⟨k,rfl,m⟩
  exact ⟨d,init,small,swept_moves l lx x init (fun j _ => small j),
    swept_moves r ly y init (fun j _ => small j)⟩

/-- Every choice of retained disks must leave a residual set. Its
threshold depends on the actual erased letter counts. -/
def Obstructed (t : Nat) (c : Board n p) (xs ys : List (Move n p)) (P Q : Fin p) : Prop :=
  ∀ (X Y : Fin n → Prop) (credit : Nat),
    (∀ j, X j → Visits xs j) → (∀ j, Y j → Visits ys j) →
    2*2^(t+1)*n + credit ≤ 2*2^(t+1)*(count X+count Y) +
      (xs.length-work X xs)+(ys.length-work Y ys) →
    ∃ T : List (Fin p), T.Nodup ∧ P ∉ T ∧ Q ∉ T ∧ 2 ≤ T.length ∧ T.length ≤ p-2 ∧
      credit < need t T.length ∧ SharedFirst c xs ys T ∧ Sweeps c xs X T ∧ Sweeps c ys Y T

theorem obstructed {c : Board n (i+5)} {xs ys : List (Move n (i+5))} {P Q : Fin (i+5)}
    (prev : ∀ j, j ≤ t → Price (i+1) j) (ne : P ≠ Q)
    (lx : LegalPath c xs) (ly : LegalPath c ys)
    (ox : Avoids P (word c xs)) (oy : Avoids Q (word c ys))
    (miss : ¬Paid (2^(t+1)) (charge (i+2) t) n (word c xs) (word c ys)) :
    Obstructed t c xs ys P Q := by
  intro X Y credit x y pay
  obtain ⟨S,sz,nd,out,spec⟩ := MoveCapacity.other_pegs (p := i+3) P Q ne
  have other : Q ∉ S := fun h => ((spec Q).mp h).2 rfl
  obtain ⟨a,l,left⟩ := retain_with lx x
  obtain ⟨b,r,right⟩ := retain_with ly y
  have fail : ¬ Budget S t a b credit := by
    intro fund
    apply miss
    have u : Prep S a (word c xs) [] a.w := ⟨rfl,fun _ _ => by simp [Avoids],l.letters⟩
    have v : Prep S b (word c ys) [] b.w := ⟨rfl,fun _ _ => by simp [Avoids],r.letters⟩
    apply budget_price prev ne out other sz ox oy u v fund
    simpa only [List.length_nil,Nat.add_zero,l.size,r.size,l.len,r.len,
      length_word c xs,length_word c ys] using pay
  obtain ⟨T,sub,nt,room,short,no⟩ := residue_of_failure nd fail
  have first := left T (fun A m => (no A m).1)
  have second := right T (fun A m => (no A m).2)
  have le := Grosu.distinct_count T S nt (fun _ h => sub h)
  exact ⟨T,nt,fun h => out (sub h),fun h => other (sub h),room,by omega,
    short,shared_first lx ly x y room first second,first,second⟩

private theorem work_live (xs : List (Move n p)) : work (Visits xs) xs = xs.length := by
  have split := work_split (xs := xs) (B := fun _ => False)
      (A := Visits xs) (fun _ _ h => h) (fun _ v => .inl v)
  simpa [work] using split

/-- The unmodified pair already forces a set on which both sides
reach every peg using disks at least as large as its smallest resident. -/
theorem full_residue (obs : Obstructed t c xs ys P Q)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) :
    ∃ T : List (Fin p), T.Nodup ∧ P ∉ T ∧ Q ∉ T ∧ 2 ≤ T.length ∧ T.length ≤ p-2 ∧
      2*2^(t+1)*count (fun j => Visits xs j ∧ Visits ys j) < need t T.length ∧
      SharedFirst c xs ys T ∧ Sweeps c xs (Visits xs) T ∧ Sweeps c ys (Visits ys) T := by
  apply obs (Visits xs) (Visits ys) _ (fun _ => id) (fun _ => id)
  rw [count_union cover,Nat.mul_add,work_live,work_live]
  omega

/-- It suffices to discharge pairs surviving every choice of the two
projections. The parameter h counts pegs beyond six. -/
def Remaining (h t : Nat) : Prop :=
  ∀ {m} (c : Board m (h+6)) (xs ys : List (Move m (h+6))) (P Q : Fin (h+6)),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light (2^(t+1)) xs ys →
    Window (h+2) t m (count (Visits xs)) (count (Visits ys)) xs.length ys.length →
    2 ≤ count (fun d => Visits xs d ∧ Visits ys d) →
    Obstructed t c xs ys P Q →
    Paid (2^(t+1)) (charge (h+3) t) m (word c xs) (word c ys)

theorem cases_of_remaining {h t : Nat} (prev : ∀ j, j ≤ t → Price (h+2) j)
    (claim : Remaining h t) : Cases (h+2) t := by
  intro m c xs ys P Q ne lx ly ox oy cover thin win
  by_cases few : count (fun d => Visits xs d ∧ Visits ys d) ≤ 1
  · exact at_most_one (i := h+1) prev ne lx ly ox oy cover few
  apply Classical.byContradiction
  intro miss
  have obs := obstructed (i := h+1) prev ne lx ly ox oy miss
  exact miss (claim c xs ys P Q ne lx ly ox oy cover thin win (by omega) obs)

theorem prices_of_remaining (claim : ∀ h t, Remaining h t) (i : Nat) : AllPrices i := by
  match i with
  | 0 => exact three
  | 1 => exact four
  | h+2 =>
    induction h with
    | zero => exact five
    | succ h ih =>
      intro t m
      exact price_of_cases ih (cases_of_remaining (fun j _ => ih j) (claim h t))

theorem exact_of_remaining (claim : ∀ h t, Remaining h t) (i n : Nat)
    (a b : Fin (i+3)) (ab : a ≠ b) :
    ∃ f, Plan i n f ∧ (∀ g, Plan i n g → f ≤ g) ∧
      (∃ ms : List (Move n (i+3)), LegalPath (fun _ => a) ms ∧
        run (fun _ => a) ms = (fun _ => b) ∧ ms.length = f) ∧
      ∀ ms : List (Move n (i+3)), LegalPath (fun _ => a) ms →
        run (fun _ => a) ms = (fun _ => b) → f ≤ ms.length := by
  apply exact_of_cases _ i n a b ab
  intro h t m
  exact cases_of_remaining (fun j _ => prices_of_remaining claim (h+2) j) (claim h t)

theorem local_prices (r k : Nat)
    (claim : ∀ h j, h < r → h+j+1 < r+k → Remaining h j) :
    ∀ j, j < k → Price (r+2) j := by
  induction r generalizing k with
  | zero => exact fun j _ => five j
  | succ r ih =>
    intro j hj
    have lower := ih (k+1) (fun h s hh hs => claim h s (by omega) (by omega))
    have prev : ∀ s, s < j+2 → Price (r+2) s :=
      fun s hs => lower s (by omega)
    have reduced : Cases (r+2) j := cases_of_remaining (fun s hs => prev s (by omega))
      (claim r j (by omega) (by omega))
    intro m
    exact price_of_cases_upto prev reduced

theorem local_failure (r k e : Nat) (room : e ≤ width (r+2) (k+2))
    (fail : distance (r+2) (start (r+2) (k+2)+e) ≠ cost (r+2) (k+2) e) :
    ∃ h j, h < r ∧ h+j+1 < r+k ∧ ¬Remaining h j := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply tower_cell _ _ _ room
  apply local_prices
  intro h j hp hj
  apply Classical.byContradiction
  exact fun miss => no ⟨h,j,hp,hj,miss⟩

/-- On six pegs a residual set must have size three or four. At the
first slope any pair with three shared disks requires all four pegs. -/
theorem six_residue {c : Board n 6} {xs ys : List (Move n 6)} {P Q : Fin 6}
    (obs : Obstructed t c xs ys P Q) (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (many : 2 ≤ count (fun j => Visits xs j ∧ Visits ys j)) :
    let z := count (fun j => Visits xs j ∧ Visits ys j)
    ∃ T : List (Fin 6), T.Nodup ∧ P ∉ T ∧ Q ∉ T ∧
      (T.length = 4 ∨ (T.length = 3 ∧ z ≤ t+2)) ∧
      SharedFirst c xs ys T ∧ Sweeps c xs (Visits xs) T ∧ Sweeps c ys (Visits ys) T := by
  obtain ⟨T,nt,out,away,room,cap,lt,head,l,r⟩ := full_residue obs cover
  refine ⟨T,nt,out,away,?_,head,l,r⟩
  let z := count (fun j => Visits xs j ∧ Visits ys j)
  change 2 ≤ z at many
  change 2*2^(t+1)*z < need t T.length at lt
  have g := Nat.two_pow_pos (t+1)
  rcases (show T.length = 2 ∨ T.length = 3 ∨ T.length = 4 by omega) with h | h | h
  · rw [h,need] at lt
    have m := Nat.mul_le_mul_left (2*2^(t+1)) many
    omega
  · refine .inr ⟨h,?_⟩
    rw [h,need,K] at lt
    have e := three_exact (t+1)
    rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2] at e
    change z ≤ t+2
    apply Nat.le_of_not_gt
    intro large
    have m := Nat.mul_le_mul_left (2*2^(t+1)) (show t+1+2 ≤ z by omega)
    omega
  · exact .inl h

theorem need_increases (t h : Nat) : need t h ≤ need t (h+1) := by
  match h with
  | 0 => simp [need]
  | 1 => simp [need]
  | 2 =>
    rw [need,show 2+1=0+3 by decide,need,K,threeDeficit]
    omega
  | j+3 =>
    rw [need,show j+3+1=j+1+3 by omega,need,K]
    omega

theorem need_mono (t : Nat) {u v : Nat} (le : u ≤ v) : need t u ≤ need t v := by
  induction v with
  | zero => simp [show u=0 by omega]
  | succ v ih =>
    by_cases h : u = v+1
    · simp [h]
    exact Nat.le_trans (ih (by omega)) (need_increases t v)

/-- Delete a chosen set of shared disks from the first arm alone.
Every deleted letter pays once, each retained overlap pays lambda. -/
theorem erased_residue (obs : Obstructed t c xs ys P Q)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) (E : Fin n → Prop)
    (shared : ∀ j, E j → Visits xs j ∧ Visits ys j) :
    let X := fun j => Visits xs j ∧ ¬E j
    ∃ T : List (Fin p), T.Nodup ∧ P ∉ T ∧ Q ∉ T ∧ 2 ≤ T.length ∧ T.length ≤ p-2 ∧
      2*2^(t+1)*count (fun j => X j ∧ Visits ys j) + work E xs < need t T.length ∧
      SharedFirst c xs ys T ∧ Sweeps c xs X T ∧ Sweeps c ys (Visits ys) T := by
  let X := fun j => Visits xs j ∧ ¬ E j
  have all (j) : X j ∨ Visits ys j := by
    by_cases e : E j
    · exact .inr (shared _ e).2
    exact (cover j).imp_left (fun v => ⟨v,e⟩)
  have split := work_split (xs := xs) (A := X) (B := E) (fun _ a b => a.2 b)
    (fun i v => (Classical.em (E i)).symm.imp_left (fun h => ⟨v,h⟩))
  apply obs X (Visits ys) _ (fun _ h => h.1) (fun _ => id)
  rw [count_union all,Nat.mul_add,work_live]
  dsimp only [X] at *
  omega

/-- A stationary disk cuts the residual set down by one peg whenever
all smaller residents of the first arm were erased. -/
theorem erased_guard {c : Board n (i+5)} {xs ys : List (Move n (i+5))} {P Q : Fin (i+5)}
    (obs : Obstructed t c xs ys P Q) (ne : P ≠ Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) (E : Fin n → Prop)
    (shared : ∀ j, E j → Visits xs j ∧ Visits ys j)
    (d : Fin n) (idle : ¬Visits xs d) (cp : c d ≠ P) (cq : c d ≠ Q)
    (below : ∀ j, j < d → Visits xs j → c j ≠ P → c j ≠ Q → E j) :
    2*2^(t+1)*count (fun j => (Visits xs j ∧ ¬E j) ∧ Visits ys j) +
      work E xs < need t (i+2) := by
  obtain ⟨T,nt,out,away,_,_,short,_,l,_⟩ := erased_residue obs cover E shared
  have miss : c d ∉ T := by
    intro atT
    apply idle
    apply swept_moves l lx (fun _ h => h.1) atT
    intro j x mem
    exact Nat.le_of_not_gt (fun lt => x.2 (below j lt x.1 (fun e => out (e ▸ mem))
      (fun e => away (e ▸ mem))))
  obtain ⟨S,sz,_,_,spec⟩ := MoveCapacity.other_pegs (p := i+3) P Q ne
  have len := Grosu.distinct_count (c d::T) S (List.nodup_cons.mpr ⟨miss,nt⟩) (by
    intro A h
    rcases List.mem_cons.mp h with rfl | m
    · exact (spec _).mpr ⟨cp,cq⟩
    · exact (spec _).mpr ⟨fun e => out (e ▸ m),fun e => away (e ▸ m)⟩)
  rw [List.length_cons,sz] at len
  exact Nat.lt_of_lt_of_le short (need_mono t (by omega))

def smaller_shared (xs ys : List (Move n p)) (d j : Fin n) : Prop :=
  j < d ∧ Visits xs j ∧ Visits ys j

/-- In particular, when d is the smallest exterior exclusive and is
fixed on the left, the whole packet of smaller shared disks must be
large enough to pay for the remaining overlap. -/
theorem packet_bound {c : Board n (i+5)} {xs ys : List (Move n (i+5))} {P Q : Fin (i+5)}
    (obs : Obstructed t c xs ys P Q) (ne : P ≠ Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (d : Fin n) (idle : ¬Visits xs d) (cp : c d ≠ P) (cq : c d ≠ Q)
    (first : ∀ j, j < d → c j ≠ P → c j ≠ Q → Visits ys j) :
    let z := count (fun j => Visits xs j ∧ Visits ys j)
    let a := count (smaller_shared xs ys d)
    2*2^(t+1)*(z-a)+work (smaller_shared xs ys d) xs < need t (i+2) ∧
      a ≤ work (smaller_shared xs ys d) xs := by
  let E := smaller_shared xs ys d
  have price := erased_guard obs ne lx cover E (fun _ h => h.2) d idle cp cq
    (fun j lt x op oq => ⟨lt,x,first _ lt op oq⟩)
  have split : count (fun j => Visits xs j ∧ Visits ys j) =
      count E + count (fun j => (Visits xs j ∧ ¬E j) ∧ Visits ys j) := by
    apply count_union_disjoint
    · intro j
      by_cases e : E j
      · simp [e,e.2.1,e.2.2]
      · simp [e]
    · exact fun j h k => k.1.2 h
  dsimp only
  constructor
  · rw [split,show smaller_shared xs ys d = E from rfl,Nat.add_sub_cancel_left]
    exact price
  · obtain ⟨a,h⟩ := retain (X := E) lx (fun _ e => e.2.1)
    have moves := Grosu.disk_count _ _ a.c a.xs a.legal a.live
    change count E ≤ work E xs
    rw [← h.size,← h.len,length_word]
    exact moves

theorem first_six_packet {c : Board n 6} {xs ys : List (Move n 6)} {P Q : Fin 6}
    (obs : Obstructed 0 c xs ys P Q) (ne : P ≠ Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (d : Fin n) (idle : ¬Visits xs d) (cp : c d ≠ P) (cq : c d ≠ Q)
    (first : ∀ j, j < d → c j ≠ P → c j ≠ Q → Visits ys j) :
    4*count (fun j => Visits xs j ∧ Visits ys j) ≤ 10+3*count (smaller_shared xs ys d) := by
  obtain ⟨p,w⟩ := packet_bound (i := 1) obs ne lx cover d idle cp cq first
  have e : need 0 (1+2) = 11 := by simp [need,K,threeDeficit]
  rw [e] at p
  omega

/-- The projection keeping only the disks exclusive to one side is
also subject to the residual-set obstruction. -/
theorem exclusive_residue (obs : Obstructed t c xs ys P Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) :
    let Z := fun j => Visits xs j ∧ Visits ys j
    let X := fun j => Visits xs j ∧ ¬ Visits ys j
    ∃ T : List (Fin p), T.Nodup ∧ P ∉ T ∧ Q ∉ T ∧ 2 ≤ T.length ∧ T.length ≤ p-2 ∧
      count Z ≤ work Z xs ∧ work Z xs < need t T.length ∧ Sweeps c xs X T := by
  let Z := fun j => Visits xs j ∧ Visits ys j
  obtain ⟨T,nt,out,away,room,cap,cost,_,l,_⟩ :=
    erased_residue obs cover Z (fun _ h => h)
  have eq : (fun j => Visits xs j ∧ ¬ Z j) = (fun j => Visits xs j ∧ ¬ Visits ys j) := by
    funext j
    by_cases v : Visits xs j <;> simp [Z,v]
  rw [eq] at l
  have lo : count Z ≤ work Z xs := by
    obtain ⟨a,h⟩ := retain (X := Z) lx (fun _ v => v.1)
    have moves := Grosu.disk_count _ _ a.c a.xs a.legal a.live
    rw [← h.size,← h.len,length_word]
    exact moves
  exact ⟨T,nt,out,away,room,cap,lo,Nat.lt_of_le_of_lt (Nat.le_add_left ..) cost,l⟩

theorem exclusive_peg (obs : Obstructed t c xs ys P Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) :
    ∃ j, Visits xs j ∧ ¬Visits ys j ∧ c j ≠ P ∧ c j ≠ Q := by
  obtain ⟨T,_,out,away,room,_,_,_,sweep⟩ := exclusive_residue obs lx cover
  cases T with
  | nil => simp at room
  | cons A T =>
    obtain ⟨j,_,⟨x,y⟩,mem,_⟩ := sweep A List.mem_cons_self
    exact ⟨j,x,y,fun eq => out (eq ▸ mem),fun eq => away (eq ▸ mem)⟩

/-- On six pegs, two distinct initial pegs guarded by smaller disks
on the opposite arm force a strict bound on the erased letters. -/
theorem two_guards {c : Board n 6} {xs ys : List (Move n 6)} {P Q : Fin 6}
    (obs : Obstructed t c xs ys P Q) (ne : P ≠ Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (d e : Fin n) (before : d < e) (diff : c d ≠ c e)
    (xd : ¬Visits xs d) (xe : ¬Visits xs e)
    (dp : c d ≠ P) (dq : c d ≠ Q) (ep : c e ≠ P) (eq : c e ≠ Q)
    (first : ∀ j, j < e → c j ≠ P → c j ≠ Q → Visits ys j) :
    let Z := fun j => Visits xs j ∧ Visits ys j
    count Z ≤ work Z xs ∧ work Z xs < 2*2^(t+1)-1 := by
  obtain ⟨T,nd,out,away,_,_,lo,short,l⟩ := exclusive_residue obs lx cover
  have miss (d : Fin n) (le : d ≤ e) (idle : ¬ Visits xs d) : c d ∉ T := by
    intro mem
    apply idle
    apply swept_moves l lx (fun _ h => h.1) mem
    intro j x atT
    exact Nat.le_of_not_gt (fun lt => x.2 (first j (by omega) (fun u => out (u ▸ atT))
      (fun u => away (u ▸ atT))))
  have a := miss d (Fin.le_of_lt before) xd
  have b := miss e (Fin.le_refl e) xe
  obtain ⟨S,sz,_,_,spec⟩ := MoveCapacity.other_pegs (p := 4) P Q ne
  have nodup : (c d::c e::T).Nodup := by simp [diff,a,b,nd]
  have bound := Grosu.distinct_count _ S nodup (by
    intro A h
    rcases List.mem_cons.mp h with u | v
    · rw [u]; exact (spec _).mpr ⟨dp,dq⟩
    rcases List.mem_cons.mp v with u | atT
    · rw [u]; exact (spec _).mpr ⟨ep,eq⟩
    · exact (spec _).mpr ⟨fun u => out (u ▸ atT),fun u => away (u ▸ atT)⟩)
  simp only [List.length_cons,sz] at bound
  exact ⟨lo,Nat.lt_of_lt_of_le short (need_mono t (show T.length ≤ 2 by omega))⟩

theorem Obstructed.swap (obs : Obstructed t c xs ys P Q) : Obstructed t c ys xs Q P := by
  intro X Y credit x y cost
  have eq : count Y + count X = count X + count Y := Nat.add_comm _ _
  obtain ⟨T,nd,out,away,room,cap,lt,⟨d,atT,small,v,w⟩,l,r⟩ :=
    obs Y X credit y x (by rw [eq]; omega)
  exact ⟨T,nd,away,out,room,cap,lt,⟨d,atT,small,w,v⟩,r,l⟩

theorem six_remaining (a : Remaining 0 0) (b : Remaining 0 1) (e : Nat) (room : e ≤ 35) :
    distance 3 (35+e) = 209+16*e := by
  have tests : ∀ h j, h < 1 → h+j+1 < 1+2 → Remaining h j := by
    intro h j hh bound
    rw [show h = 0 by omega]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact a
    · exact b
  have eq := tower_cell 3 2 e (by simpa [width] using room) (local_prices 1 2 tests)
  simpa [start,cost,base] using eq

/-- If the smallest exterior disk is exclusive, keep any one shared
disk and erase the other shared disks on this arm. The remaining
residents must still sweep all three other exterior pegs. -/
theorem single_survivor {c : Board n 6} {xs ys : List (Move n 6)} {P Q : Fin 6}
    (obs : Obstructed t c xs ys P Q) (ne : P ≠ Q)
    (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (f : Fin n) (fp : c f ≠ P) (fq : c f ≠ Q)
    (early : ∀ j, Visits xs j → Visits ys j → f < j)
    (d : Fin n) (x : Visits xs d) (y : Visits ys d)
    (T : List (Fin 6)) (shape : ∀ A, A ∈ T ↔ A ≠ P ∧ A ≠ Q ∧ A ≠ c f) :
    Sweeps c xs (fun j => Visits xs j ∧ (¬Visits ys j ∨ j = d)) T := by
  let E := fun j => Visits xs j ∧ Visits ys j ∧ j ≠ d
  let X := fun j => Visits xs j ∧ ¬E j
  obtain ⟨U,un,up,uq,room,_,cost,⟨_,_,least,v,w⟩,l,_⟩ :=
    erased_residue obs cover E (fun _ h => ⟨h.1,h.2.1⟩)
  have eq : count (fun j => X j ∧ Visits ys j) = 1 := by
    apply count_single (i := d)
    · exact ⟨⟨x,fun h => h.2.2 rfl⟩,y⟩
    · intro j h
      exact Classical.byContradiction (fun e => h.1.2 ⟨h.1.1,h.2,e⟩)
  change 2*2^(t+1)*count (fun j => X j ∧ Visits ys j)+work E xs < need t U.length at cost
  rw [eq,Nat.mul_one] at cost
  have long : 3 ≤ U.length := by
    by_cases h : U.length = 2
    · rw [h,need] at cost; omega
    omega
  have uf : c f ∉ U := fun h => Nat.not_le_of_lt (early _ v w) (least _ h)
  have sub : U ⊆ T := by
    intro A hit
    exact (shape _).mpr ⟨fun e => up (e ▸ hit),fun e => uq (e ▸ hit),fun e => uf (e ▸ hit)⟩
  obtain ⟨S,sz,_,_,spec⟩ := MoveCapacity.other_pegs (p := 4) P Q ne
  have full : T ⊆ U := by
    intro A ma
    obtain ⟨ap,aq,af⟩ := (shape A).mp ma
    apply Classical.byContradiction
    intro no
    have distinct : (A::c f::U).Nodup := by simp [af,no,uf,un]
    have le := Grosu.distinct_count _ S distinct (by
      intro B h
      rcases List.mem_cons.mp h with rfl | h
      · exact (spec _).mpr ⟨ap,aq⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact (spec _).mpr ⟨fp,fq⟩
      exact (spec _).mpr ⟨fun e => up (e ▸ h),fun e => uq (e ▸ h)⟩)
    simp only [List.length_cons,sz] at le
    omega
  have same : X = (fun j => Visits xs j ∧ (¬Visits ys j ∨ j=d)) := by
    funext j
    by_cases a : Visits xs j <;> by_cases b : Visits ys j <;> simp [X,E,a,b]
  rw [← same]
  intro A ma
  obtain ⟨j,k,u,mu,z,le,touch⟩ := l A (full ma)
  exact ⟨j,k,u,sub mu,z,le,touch⟩

/-- The first exterior exclusive on the remaining three pegs must
exceed every shared disk, at every slope and for any overlap size. -/
theorem second_threshold {c : Board n 6} {xs ys : List (Move n 6)} {P Q : Fin 6}
    (obs : Obstructed t c xs ys P Q) (ne : P ≠ Q) (lx : LegalPath c xs)
    (cover : ∀ j, Visits xs j ∨ Visits ys j)
    (f : Fin n) (fp : c f ≠ P) (fq : c f ≠ Q)
    (early : ∀ j, Visits xs j → Visits ys j → f < j)
    (g : Fin n) (idle : ¬ Visits xs g) (gp : c g ≠ P) (gq : c g ≠ Q) (gf : c g ≠ c f)
    (first : ∀ j, j < g → c j ≠ P → c j ≠ Q → c j ≠ c f → Visits ys j)
    (d : Fin n) (x : Visits xs d) (y : Visits ys d) : d < g := by
  let T := (List.finRange 6).filter (fun A => decide (A ≠ P ∧ A ≠ Q ∧ A ≠ c f))
  have shape (A) : A ∈ T ↔ A ≠ P ∧ A ≠ Q ∧ A ≠ c f := by
    simp [T,rank_mem]
  have l := single_survivor obs ne cover f fp fq early d x y T shape
  apply Classical.byContradiction
  intro large
  apply idle
  apply swept_moves l lx (fun _ h => h.1) ((shape _).mpr ⟨gp,gq,gf⟩)
  intro j h mem
  obtain ⟨op,oq,of'⟩ := (shape _).mp mem
  apply Nat.le_of_not_gt
  intro lt
  have jd := h.2.resolve_left (fun no => no (first _ lt op oq of'))
  exact large (jd ▸ lt)

end Hanoi.Replay.General
