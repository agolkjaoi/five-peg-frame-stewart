import HanoiReplayCornerCut

/-! The price needed from each arm of a four-peg cut. The tower
condition is stated on the real disks before taking a replay. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n p r t : Nat} {c d : Board n p} {xs ys : List (Move n p)} {P Q : Fin p}

def AboveCut (r : Nat) (xs : List (Move n p)) (i : Fin n) := r ≤ i.val ∧ Visits xs i

theorem above_total (hr : r ≤ n) (lo : Covers r xs) :
    count (Visits xs) = r + count (AboveCut r xs) := by
  have h := count_union_disjoint (A := Visits xs) (B := fun i => i.val < r)
    (C := AboveCut r xs)
    (fun i => ⟨fun v => (Nat.lt_or_ge i.val r).imp id (fun g => ⟨g,v⟩),
       fun v => v.elim (lo i) And.right⟩)
    (fun i lt s => Nat.not_le_of_lt lt s.1)
  rwa [count_lt hr] at h

theorem off_start (off : Avoids P (high r c xs)) {i : Fin n}
    (hit : AboveCut r xs i) : c i ≠ P := by
  induction xs generalizing c with
  | nil => simp [AboveCut,Visits] at hit
  | cons a xs ih =>
    obtain ⟨le,v⟩ := hit
    rw [high] at off
    rcases (visits_cons ..).mp v with e|v
    · subst i
      simp only [if_neg (Nat.not_lt_of_le le)] at off
      exact off.step.1.1
    by_cases eq : i = a.1
    · subst i
      simp only [if_neg (Nat.not_lt_of_le le)] at off
      exact off.step.1.1
    have tail : Avoids P (high r (place c a.1 a.2) xs) := by
      split at off
      · exact off
      · exact off.step.2
    simpa [place,eq] using ih tail ⟨le,v⟩

def TowerEnd (r : Nat) (c : Board n p) (xs : List (Move n p)) (Q : Fin p) :=
  ∀ i, AboveCut r xs i → c i ≠ Q → ∃ B, OneEdge Q B (high i.val c xs)

section Four
variable {u v : Board n 4} {ls rs : List (Move n 4)} {I J : Fin 4}

theorem tower_end (diff : I ≠ J) (leg : LegalPath u ls)
    (left : Avoids I (high r u ls)) (right : Avoids J (high r v rs))
    (common : ∀ i : Fin n, r ≤ i.val → u i = v i)
    (apart : ∀ i, AboveCut r ls i → AboveCut r rs i → False)
    (early : ∀ i, AboveCut r ls i ∧ u i ≠ J →
      ∃ j, (AboveCut r rs j ∧ v j ≠ I) ∧ j ≤ i) :
    TowerEnd r u ls J := by
  intro i live ne
  obtain ⟨j,⟨hit,out⟩,le⟩ := early i ⟨live,ne⟩
  have forbid : Avoids I (high i.val u ls) := by
    rw [← letters_high]
    exact letters_off left (fun _ h lt => False.elim (Nat.not_le_of_lt lt (Nat.le_trans live.1 h)))
  have dead : ¬Visits ls j := fun h => apart j ⟨hit.1,h⟩ hit
  have eq := common j hit.1
  exact OneEdge.of_four diff.symm (by rw [eq]; exact off_start right hit)
    (by rwa [eq]) forbid (locked j le u ls leg dead)
    (fun e he => proper u ls leg e ((high_sub ..).subset he))

end Four

theorem above_view (r : Nat) (l : LegalPath c xs) :
    ∃ ms, Focus (AboveCut r xs) (ranks (AboveCut r xs)).get c xs ms ∧
      (∀ j, Visits ms j) ∧ word (c ∘ (ranks (AboveCut r xs)).get) ms = high r c xs := by
  obtain ⟨ms,h⟩ := focusRanks (AboveCut r xs) l
  have hi (i) : AboveCut r xs ((ranks (AboveCut r xs)).get i) :=
    mem_ranks.mp (List.get_mem _ i)
  refine ⟨ms,h,fun j => h.hit j (hi j).2,?_⟩
  have sub := h.upper r 0 (fun i _ => (hi i).1)
  rw [high_zero] at sub
  apply sub.eq_of_length
  rw [length_word,h.len]
  have split := work_split (A := fun i => i.val < r) (B := AboveCut r xs)
    (fun _ low high => Nat.not_le_of_lt low high.1)
    (fun i v => (Nat.lt_or_ge i.val r).imp id (fun g => ⟨g,v⟩))
  have e := split_cost r c xs
  omega

theorem above_play (r : Nat) (l : LegalPath c xs) :
    Plays (count (AboveCut r xs)) (high r c xs) := by
  obtain ⟨ms,h,all,eq⟩ := above_view r l
  exact ⟨_,ms,h.legal,all,eq⟩

theorem TowerEnd.tower (h : TowerEnd r c xs Q) (l : LegalPath c xs) :
    Tower (count (AboveCut r xs)) Q (high r c xs) := by
  obtain ⟨ms,pr,all,eq⟩ := above_view r l
  rw [← eq]
  have ord := order_get _ (ranks_sorted (AboveCut r xs))
  have one (i) (ne : (c ∘ (ranks (AboveCut r xs)).get) i ≠ Q) :
      ∃ B, OneEdge Q B (high i.val (c ∘ (ranks (AboveCut r xs)).get) ms) := by
    obtain ⟨B,k⟩ := h _ (mem_ranks.mp (List.get_mem _ i)) ne
    refine ⟨B,k.sub (pr.upper _ _ ?_)⟩
    intro j le
    by_cases same : i = j
    · subst j; exact Nat.le_refl _
    exact Nat.le_of_lt (ord i j (by omega))
  apply toTower _ _ pr.legal all
  intro j ne
  obtain ⟨B,e⟩ := one j ne
  constructor
  · intro i diff
    have lt : i < j := Nat.lt_of_not_ge (by
      intro le
      exact e.blocks pr.legal (Nat.le_refl _) (by omega)
        (e.starts (Nat.le_refl _) (all j)) (all i))
    refine ⟨lt,?_⟩
    apply Classical.byContradiction
    intro out
    obtain ⟨_,f⟩ := one i out
    exact f.blocks pr.legal (Nat.le_refl _) lt (f.starts (Nat.le_refl _) (all i)) (all j)
  intro us D vs eq idle
  rw [eq] at e
  exact OneEdge.first _ _ e idle ne


def ArmCharge (t r : Nat) (u : Board n 4) (ls : List (Move n 4)) (J : Fin 4) (D : Nat) :=
  D = 2^(t+1)*(t+4) ∨ D = 2^(t+1)*(t+2)+1 ∧ TowerEnd r u ls J

theorem ArmCharge.right {D : Nat} {u : Board n 4} {ls : List (Move n 4)} {I J : Fin 4}
    (h : ArmCharge t r u ls J D) (bound : r ≤ n) (leg : LegalPath u ls)
    (lo : Covers r ls) (off : Avoids I (high r u ls)) :
    Score (2^(t+1)) (word u ls)
      (2*2^(t+1)*count (AboveCut r ls) + 2^(t+1)*r) D := by
  apply reinsertScore bound u ls leg lo
  rcases h with rfl|⟨rfl,tower⟩
  · exact freeThreeOff t (above_play r leg) off
  exact towerThreeOff t (tower.tower leg) off

theorem upper_count {W : Word 4} (f : Fork n W) :
    count (Visits f.xs) + count (Visits f.ys) =
      n + (f.low + count (fun i => AboveCut f.low f.xs i ∧ AboveCut f.low f.ys i)) := by
  rw [count_union f.seen]
  congr 1
  have split := count_union_disjoint
    (A := fun i => Visits f.xs i ∧ Visits f.ys i) (B := fun i => i.val < f.low)
    (C := fun i => AboveCut f.low f.xs i ∧ AboveCut f.low f.ys i)
    (fun i => ⟨fun v => (Nat.lt_or_ge i.val f.low).imp id
      (fun g => ⟨⟨g,v.1⟩,⟨g,v.2⟩⟩),
      fun v => v.elim (fun h => ⟨f.loL i h,f.loR i h⟩) (fun h => ⟨h.1.2,h.2.2⟩)⟩)
    (fun i lt s => Nat.not_le_of_lt lt s.1.1)
  rwa [count_lt f.bound] at split

theorem charge_four (t : Nat) :
    charge 1 t = 2*2^(t+1)*(t+3)+1 := by
  have h := three_exact (t+1)
  rw [show t+1+2 = t+3 by omega,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  rw [charge,K]; omega

/-- The two upper arms can be charged using only their actual visits.
A shared high disk pays the difference between two free prices and
the usual free plus tower price. -/
theorem choose_charges {W : Word 4} (t : Nat) (f : Fork n W) :
    ∃ D E, ArmCharge t f.low f.u f.xs f.Q D ∧ ArmCharge t f.low f.v f.ys f.P E ∧
      2*2^(t+1)*n + D + E ≤
        2*2^(t+1)*(f.low + count (AboveCut f.low f.xs) + count (AboveCut f.low f.ys))
        + charge 1 t := by
  have size := upper_count f
  rw [above_total f.bound f.loL,above_total f.bound f.loR] at size
  rw [charge_four]
  by_cases sep : ∀ i, AboveCut f.low f.xs i → AboveCut f.low f.ys i → False
  · have le := Nat.mul_le_mul_left (2*2^(t+1))
      (show n ≤ f.low + count (AboveCut f.low f.xs) + count (AboveCut f.low f.ys) by omega)
    rcases earlier (fun i => AboveCut f.low f.xs i ∧ f.u i ≠ f.Q)
      (fun i => AboveCut f.low f.ys i ∧ f.v i ≠ f.P) with h|h
    · refine ⟨_,_,.inr ⟨rfl,tower_end f.diff f.left f.offL f.offR f.common sep h⟩,.inl rfl,?_⟩
      simp only [Nat.mul_add,Nat.mul_assoc] at le ⊢
      omega
    · refine ⟨_,_,.inl rfl,.inr ⟨rfl,tower_end f.diff.symm f.right f.offR f.offL
        (fun i le => (f.common i le).symm) (fun i y x => sep i x y) h⟩,?_⟩
      simp only [Nat.mul_add,Nat.mul_assoc] at le ⊢
      omega
  obtain ⟨i,h⟩ := Classical.not_forall.mp sep
  have both : AboveCut f.low f.xs i ∧ AboveCut f.low f.ys i :=
    Classical.byContradiction (fun no => h (fun x y => no ⟨x,y⟩))
  have pos : 0 < count (fun j => AboveCut f.low f.xs j ∧ AboveCut f.low f.ys j) :=
    List.length_pos_of_mem (mem_ranks.mpr both)
  have le := Nat.mul_le_mul_left (2*2^(t+1))
    (show n+1 ≤ f.low + count (AboveCut f.low f.xs) + count (AboveCut f.low f.ys) by omega)
  refine ⟨_,_,.inl rfl,.inl rfl,?_⟩
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at le ⊢
  omega


/-- Required bound on just the original left path, read forwards.
The upper ranks are priced twice, while low ranks are priced once. -/
def LeftBill (t r δ D : Nat) (ls : List (Move n 4)) :=
  2^(t+1)*count (Visits ls) + 2^(t+1)*count (AboveCut r ls) + δ ≤
    ls.length + K 1 t + D

def LeftArm (t : Nat) :=
  ∀ {n z r D} {S : List (Fin 4)} {A P Q : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
    {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)},
    Opening S A d F w a xs → Reversed w ((a::xs)++ys) u ls → r ≤ n → Covers r ls →
    P ≠ Q → Avoids P (high r u ls) → ArmCharge t r u ls Q D →
    LeftBill t r (excess S d A) D ls

theorem LeftArm.price (arm : LeftArm t) : CorrectedPrice t := by
  intro n z S A d F w a xs ys h leg all
  obtain ⟨cut⟩ := h.reserve leg all
  let f := cut.fork
  obtain ⟨D,E,dl,dr,cost⟩ := choose_charges t f
  have left := arm h cut.exactLeft f.bound f.loL f.diff f.offL dl
  have right := dr.right f.bound f.right f.loR f.offR
  apply right.sub cut.suffix.sublist
  have len := f.len
  rw [List.length_append,length_word,length_word] at len
  rw [LeftBill,above_total f.bound f.loL] at left
  rw [length_word,length_word,General.A]
  dsimp only [f] at left cost len ⊢
  simp only [Nat.mul_add,Nat.mul_assoc] at left cost ⊢
  omega

theorem corner_step_of_arm (arm : CorrectedLine t → LeftArm t) : CornerStep t :=
  fun line => LeftArm.price (arm line)

open Propagation

theorem six_fs_of_left_arms (cap : SlotCapacity.FiveCap)
    (arms : ∀ j, CorrectedLine j → LeftArm j)
    (schedules : ∀ j, 1 ≤ j → Schedules 0 j) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_corner_steps cap (fun j => corner_step_of_arm (arms j)) schedules n


/-- When the packet has zero excess the ordinary four-peg line suffices,
for either charge and with no restriction on the number of disks. -/
theorem ArmCharge.zero {D : Nat} {u : Board n 4} {ls : List (Move n 4)} {I J : Fin 4}
    (h : ArmCharge t r u ls J D) (bound : r ≤ n) (leg : LegalPath u ls)
    (lo : Covers r ls) (off : Avoids I (high r u ls)) :
    LeftBill t r 0 D ls := by
  have lower : Support 4 (2^(t+1)) (K 1 t) := line 1 t (fun k _ => four k)
  obtain ⟨_,_,play,_,pay⟩ := h.right bound leg lo off
  have low := lower.play play
  rw [length_word] at pay
  rw [LeftBill,above_total bound lo,Nat.mul_add]
  rw [Nat.mul_assoc] at pay
  omega

end Hanoi.Replay.Switch
