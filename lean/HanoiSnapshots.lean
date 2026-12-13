import HanoiOutsideIntervals

/-! Counting small-disk moves between snapshots of a legal path.
At each chosen cut, a selected disk outside P must move before the next
cut. A stationary disk can save a move only against a capacity on P. -/
namespace Hanoi.Snapshots

open MoveCapacity EvacuationCredits

variable {n p : Nat}

/-- The one-move capacity for evacuation to the other k pegs. -/
theorem one_capacity (k : Nat) : Capacity (k+2) 1 k := by
  intro m A X xs ax leg last cap
  obtain ⟨qs,sz,_,_,spec⟩ := other_pegs A X ax
  have nd : ((List.finRange m).map (finish A xs)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (Grosu.ranks_sorted m)
    intro d e lt eq
    have two := smaller_twice leg lt rfl eq (Ne.symm (last d).1)
    have := cap d
    omega
  have size := Grosu.distinct_count _ qs nd (fun v hv => by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    exact (spec _).mpr (last d))
  simpa [sz] using size

def cheap (u : Board n p) (P : Fin p) (xs : List (Move n p)) (i : Nat)
    (d : Fin n) := decide (run u xs d = P ∧ movesOf [d] xs ≤ i)

/-- Restrict to the disks which have already arrived cheaply at this
particular cut. The move bound is needed only up to the cut. -/
theorem cheap_on_peg {i K : Nat} (bound : Capacity p i K)
    (P X : Fin p) (px : P ≠ X) (u : Board n p) (xs : List (Move n p))
    (leg : LegalPath u xs) (ds : List (Fin n)) (order : ds.Pairwise (· < ·))
    (holes : ∀ d ∈ ds, u d ≠ P ∧ u d ≠ X) :
    (ds.filter (cheap u P xs i)).length ≤ K := by
  let onP := ds.filter (cheap u P xs i)
  have info (j : Fin onP.length) :
      onP.get j ∈ ds ∧ run u xs (onP.get j) = P ∧ movesOf [onP.get j] xs ≤ i := by
    obtain ⟨hd, ok⟩ := List.mem_filter.mp (List.get_mem onP j)
    exact ⟨hd, of_decide_eq_true ok⟩
  let test (v : Board n p) (j : Fin onP.length) := v (onP.get j) == P
  let W (v : Board n p) := ((List.finRange onP.length).filter (test v)).length ≤ K
  have all : Throughout W u xs := OutsideIntervals.occupancy_of_capacity bound P X px
    u xs leg onP.get (Essential.order_get onP (order.filter _))
    (fun j => holes _ (info j).1) (fun j => (info j).2.2)
  have final : W (run u xs) := throughout_suffix W u xs [] (by simpa using all)
  have every (j : Fin onP.length) : test (run u xs) j = true := by
    exact beq_iff_eq.mpr (info j).2.1
  have eq : (List.finRange onP.length).filter (test (run u xs)) = List.finRange onP.length :=
    List.filter_eq_self.mpr (fun j _ => every j)
  simp only [W,eq,List.length_finRange] at final
  exact final

private theorem sum_last (xs : List Nat) (d : Nat) :
    (xs ++ [d]).sum = xs.sum + d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private def paid (ds : List (Fin n)) (xs : List (Move n p)) (i : Nat) :=
  (ds.map (fun d => min i (movesOf [d] xs))).sum

private theorem paid_le (xs : List (Move n p)) (i : Nat) (ds : List (Fin n)) (nd : ds.Nodup) :
    paid ds xs i ≤ movesOf ds xs := by
  induction ds with
  | nil => simp [paid,movesOf]
  | cons d ds ih =>
    rw [movesOf_cons xs d ds nd]
    exact Nat.add_le_add (Nat.min_le_right i _) (ih (List.nodup_cons.mp nd).2)

private theorem step (P : Fin p) (u : Board n p) (xs ys : List (Move n p))
    (i : Nat) (ds : List (Fin n))
    (sweep : ∀ d ∈ ds, run u xs d ≠ P → 0 < movesOf [d] ys) :
    paid ds xs i + ds.length ≤
      paid ds (xs++ys) (i+1) + (ds.filter (cheap u P xs i)).length := by
  induction ds with
  | nil => simp [paid]
  | cons d ds ih =>
    have tail := ih (fun e mem => sweep e (List.mem_cons_of_mem _ mem))
    have single := sweep d List.mem_cons_self
    simp only [paid,List.map_cons,List.sum_cons,List.length_cons,movesOf_append,
      List.filter_cons] at tail ⊢
    by_cases h : run u xs d = P ∧ movesOf [d] xs ≤ i
    · simp only [cheap,decide_eq_true h,if_true,List.length_cons] at tail ⊢
      omega
    · simp only [cheap,decide_eq_false h,Bool.false_eq_true,if_false] at tail ⊢
      omega

/-- Over b gaps, a disk can contribute at most b to the truncated cost.
Every missing unit is charged to an occupancy bound at the start of a gap.
No optimality assumption is made on the path or on the number of pegs. -/
theorem cost_of_sweeps (P X : Fin p) (px : P ≠ X) (u : Board n p)
    (ds : List (Fin n)) (order : ds.Pairwise (· < ·))
    (holes : ∀ d ∈ ds, u d ≠ P ∧ u d ≠ X)
    (cuts : Nat → List (Move n p)) (K : Nat → Nat) (b : Nat)
    (leg : LegalPath u (cuts b))
    (bounds : ∀ i < b, Capacity p i (K i))
    (sweeps : ∀ i < b, ∃ ys, cuts (i+1) = cuts i ++ ys ∧
      ∀ d ∈ ds, run u (cuts i) d ≠ P → 0 < movesOf [d] ys) :
    b * ds.length ≤ movesOf ds (cuts b) + ((List.range b).map K).sum := by
  suffices b * ds.length ≤ paid ds (cuts b) b + ((List.range b).map K).sum from
    Nat.le_trans this (Nat.add_le_add_right (paid_le _ _ _ (order.imp Fin.ne_of_lt)) _)
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨ys,eq,hs⟩ := sweeps b (Nat.lt_succ_self b)
    rw [eq] at leg
    have first := ((legalPath_append ..).mp leg).1
    have prev := ih first (fun i hi => bounds i (by omega)) (fun i hi => sweeps i (by omega))
    have occupied := cheap_on_peg (bounds b (Nat.lt_succ_self b)) P X px u (cuts b)
      first ds order holes
    have inc := step P u (cuts b) ys b ds hs
    rw [eq,Nat.succ_mul,List.range_succ,List.map_append,List.map_cons,List.map_nil,sum_last]
    omega

/-- For five pegs, five swept intervals (six snapshots) cost at least
5N - 40 moves on the N selected disks. -/
theorem six_snapshots (P X : Fin 5) (px : P ≠ X) (u : Board n 5)
    (ds : List (Fin n)) (order : ds.Pairwise (· < ·))
    (holes : ∀ d ∈ ds, u d ≠ P ∧ u d ≠ X)
    (cuts : Nat → List (Move n 5)) (leg : LegalPath u (cuts 5))
    (sweeps : ∀ i < 5, ∃ ys, cuts (i+1) = cuts i ++ ys ∧
      ∀ d ∈ ds, run u (cuts i) d ≠ P → 0 < movesOf [d] ys) :
    5 * ds.length ≤ movesOf ds (cuts 5) + 40 := by
  let K (i : Nat) := if i = 0 then 0 else if i = 1 then 3 else if i ≤ 3 then 9 else 19
  have bounds : ∀ i < 5, Capacity 5 i (K i) := by
    intro i hi m A B xs ab legal last cap
    by_cases iz : i = 0
    · subst i
      by_cases pos : m > 0
      · let d : Fin m := ⟨0,pos⟩
        have moved := EvacuationCredits.positive_changes (c := fun _ => A) (ks := xs)
          d (Ne.symm (last d).1)
        have := cap d
        omega
      · omega
    by_cases io : i = 1
    · subst i; exact one_capacity 3 A B xs ab legal last cap
    by_cases low : i ≤ 3
    · have h := three_two_empty (k := 3) A B ab xs legal last
        (fun d => Nat.le_trans (cap d) low)
      change m+1 ≤ 10 at h
      simp [K,iz,io,low]
      omega
    · have h := four_two_empty (k := 3) A B ab xs legal last
        (fun d => Nat.le_trans (cap d) (by omega))
      change m+1 ≤ 20 at h
      simp [K,iz,io,low]
      omega
  have total : ((List.range 5).map K).sum = 40 := by rfl
  rw [←total]
  exact cost_of_sweeps P X px u ds order holes cuts K 5 leg bounds sweeps


section Selection
variable {k : Nat} {P : Fin (k+2)} {big small : List (Fin n)}
  {u : Board n (k+2)} {xs : List (Move n (k+2))}

private theorem first_board {W : Board n (k+2) → Prop}
    (h : Throughout W u xs) : W u := by
  cases xs with | nil => exact h | cons _ _ => exact h.1

private theorem front {W : Board n (k+2) → Prop} {ys : List (Move n (k+2))}
    (h : Throughout W u (xs++ys)) : Throughout W u xs := by
  induction xs generalizing u with
  | nil => exact first_board h
  | cons m xs ih => exact ⟨h.1,ih h.2⟩

/-- A waiting disk protects its peg through the step on which it first
departs. This includes the case where it never departs. -/
private theorem protected_peg (d : Fin n) (below : ∀ t ∈ big, d < t)
    (outside : u d ≠ P) (leg : LegalPath u xs) (off : Throughout (OffPeg P big) u xs)
    (idle : ∀ a m b, xs = a ++ m :: b → movesOf [d] a = 0) :
    EveryStep (ParkingFree P (omitPeg P (u d)) big) u xs := by
  induction xs generalizing u with
  | nil => trivial
  | cons m xs ih =>
    obtain ⟨e,Y⟩ := m
    refine ⟨?_,?_⟩
    · intro he
      have h := leg.1.2 d (below e he)
      have dest : Y ≠ P := by simpa [place] using first_board off.2 e he
      exact ⟨fun eq => h.1 (omit_inj outside (off.1 e he) eq),
             fun eq => h.2 (omit_inj outside dest eq)⟩
    · cases xs with
      | nil => trivial
      | cons m xs =>
        have zero := idle [(e,Y)] m xs rfl
        have same : place u e Y d = u d := Grosu.stationary_of_zero d u [(e,Y)] zero
        have still : ∀ a z b, m :: xs = a ++ z :: b → movesOf [d] a = 0 := by
          intro a z b eq
          have empty := idle ([(e,Y)]++a) z b (by simp [eq])
          rw [movesOf_append] at empty
          omega
        have use := ih (same ▸ outside) leg.2 off.2 still
        rwa [same] at use

private def Swept (P : Fin (k+2)) (ds : List (Fin n)) (u : Board n (k+2))
    (xs : List (Move n (k+2))) :=
  ∀ d ∈ ds, u d ≠ P → 0 < movesOf [d] xs

private theorem quiet_of_failure (h : ¬Swept P small u xs) :
    ∃ d ∈ small, u d ≠ P ∧ movesOf [d] xs = 0 := by
  apply Classical.byContradiction
  intro no
  exact h (fun d hd out => Nat.pos_of_ne_zero fun e => no ⟨d,hd,out,e⟩)

private theorem split_final {α : Type} (ys : List α) (h : ys ≠ []) :
    ∃ pre z, ys = pre ++ [z] := by
  induction ys with
  | nil => contradiction
  | cons d ds ih =>
    by_cases nil : ds = []
    · exact ⟨[],d,by simp [nil]⟩
    obtain ⟨ys,x,e⟩ := ih nil
    exact ⟨d::ys,x,by simp [e]⟩

private theorem first_sweep (below : ∀ d ∈ small, ∀ t ∈ big, d < t)
    (leg : LegalPath u xs) (off : Throughout (OffPeg P big) u xs)
    (h : Swept P small u xs) :
    ∃ pre post park, xs = pre ++ post ∧ Swept P small u pre ∧
      EveryStep (ParkingFree P park big) u pre := by
  let ok (i : Nat) := ∃ a b, xs = a ++ b ∧ a.length = i ∧ Swept P small u a
  obtain ⟨i,⟨a,b,eq,len,s⟩,least⟩ := least_witness (A := ok)
    ⟨xs.length,xs,[],by simp,rfl,h⟩
  by_cases nil : a = []
  · subst a; exact ⟨[],b,0,eq,s,True.intro⟩
  obtain ⟨pre,z,rfl⟩ := split_final a nil
  have earlier : ¬ Swept P small u pre := by
    intro swept
    have lt := least pre.length ⟨pre,z::b,by simpa using eq,rfl,swept⟩
    simp at len
    omega
  obtain ⟨d,hd,out,zero⟩ := quiet_of_failure earlier
  refine ⟨pre++[z],b,omitPeg P (u d),eq,s,protected_peg d (below d hd) out
    ((legalPath_append ..).mp (eq ▸ leg)).1 (front (eq ▸ off)) ?_⟩
  intro ys m tail e
  have size := congrArg List.length e
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  have le : ys.length ≤ pre.length := by omega
  have init := congrArg (List.take ys.length) e
  rw [List.take_append_of_le_length le,List.take_left] at init
  rw [←init]
  have sum := movesOf_append [d] (pre.take ys.length) (pre.drop ys.length)
  rw [List.take_append_drop,zero] at sum
  omega


/-- A schedule pays once per placement, including the first. The last
placement must lie on an allowed peg, so no final transfer is charged. -/
def Parkable (P : Fin (k+2)) (big : List (Fin n)) (u : Board n (k+2))
    (xs : List (Move n (k+2))) (allowed : Fin (k+1) → Prop) (limit : Nat) :=
  ∃ blocks : List (ParkingBlock n k), parkingMoves blocks = xs ∧
    LegalParking P big u blocks ∧ blocks.length ≤ limit ∧
    ∀ start, allowed (lastPark start blocks)

/-- If b stationary placements do not suffice, split into b gaps such
that each disk starting a gap off P must move in it. Empty gaps are
possible only when all selected disks are together on P. -/
theorem select_cuts (below : ∀ d ∈ small, ∀ t ∈ big, d < t)
    (leg : LegalPath u xs) (off : Throughout (OffPeg P big) u xs)
    (allowed : Fin (k+1) → Prop)
    (last : ∀ d ∈ small, run u xs d ≠ P → allowed (omitPeg P (run u xs d)))
    (b : Nat) (pos : 0 < b) (no : ¬Parkable P big u xs allowed b) :
    ∃ cuts : Nat → List (Move n (k+2)), cuts 0 = [] ∧ cuts b = xs ∧
      ∀ i < b, ∃ ys, cuts (i+1) = cuts i ++ ys ∧
        ∀ d ∈ small, run u (cuts i) d ≠ P → 0 < movesOf [d] ys := by
  induction b generalizing u xs with
  | zero => omega
  | succ b ih =>
    have moved : Swept P small u xs := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨d,hd,out,idle⟩ := quiet_of_failure bad
      have fixed := Grosu.stationary_of_zero d u xs idle
      have ok := last d hd (by rwa [fixed])
      rw [fixed] at ok
      let block : ParkingBlock n k := ⟨omitPeg P (u d),xs,.ordinary⟩
      have free := protected_peg d (below d hd) out leg off (by
        intro pre m post eq
        rw [eq,movesOf_append] at idle
        omega)
      exact no ⟨[block],by simp [parkingMoves,block],⟨leg,off,free,True.intro⟩,pos,
        fun _ => ok⟩
    by_cases z : b = 0
    · subst b
      refine ⟨fun i => if i = 0 then [] else xs,rfl,rfl,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨xs,rfl,moved⟩
    obtain ⟨pre,post,park,rfl,sweep,free⟩ := first_sweep below leg off moved
    have split := (legalPath_append ..).mp leg
    have tail := throughout_suffix _ _ _ _ off
    have last' : ∀ d ∈ small, run (run u pre) post d ≠ P →
        allowed (omitPeg P (run (run u pre) post d)) := by
      simpa only [run_append] using last
    have no' : ¬Parkable P big (run u pre) post allowed b := by
      rintro ⟨blocks,eq,valid,le,stop⟩
      let block : ParkingBlock n k := ⟨park,pre,.ordinary⟩
      exact no ⟨block::blocks,by simp [parkingMoves,block,eq],
        ⟨split.1,front off,free,valid⟩,Nat.succ_le_succ le,fun _ => stop park⟩
    obtain ⟨cuts,init,finish,steps⟩ := ih split.2 tail last' (by omega) no'
    let seq : Nat → List (Move n (k+2))
      | 0 => []
      | i+1 => pre ++ cuts i
    refine ⟨seq,rfl,by simp [seq,finish],?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨pre,by simp [seq,init],sweep⟩
    | succ i =>
      obtain ⟨ys,eq,moved'⟩ := steps i (by omega)
      exact ⟨ys,by simp [seq,eq],by simpa only [seq,run_append] using moved'⟩

/-- From the legal path alone: either a schedule uses at most b placements,
or small-disk moves plus the first b evacuation capacities pay b per disk. -/
theorem parking_or_cost (X : Fin (k+2)) (px : P ≠ X)
    (order : small.Pairwise (· < ·)) (below : ∀ d ∈ small, ∀ t ∈ big, d < t)
    (holes : ∀ d ∈ small, u d ≠ P ∧ u d ≠ X)
    (leg : LegalPath u xs) (off : Throughout (OffPeg P big) u xs)
    (allowed : Fin (k+1) → Prop)
    (last : ∀ d ∈ small, run u xs d ≠ P → allowed (omitPeg P (run u xs d)))
    (K : Nat → Nat) (b : Nat) (bounds : ∀ i < b, Capacity (k+2) i (K i)) :
    Parkable P big u xs allowed b ∨
    b * small.length ≤ movesOf small xs + ((List.range b).map K).sum := by
  by_cases pos : 0 < b
  · by_cases yes : Parkable P big u xs allowed b
    · exact .inl yes
    obtain ⟨cuts,_,finish,gaps⟩ := select_cuts below leg off allowed last b pos yes
    have h := cost_of_sweeps P X px u small order holes cuts K b (by rwa [finish])
      bounds gaps
    exact .inr (finish ▸ h)
  · right
    simp [Nat.eq_zero_of_not_pos pos]

theorem five_peg_dichotomy {P X : Fin 5} {big small : List (Fin n)}
    {u : Board n 5} {xs : List (Move n 5)}
    (px : P ≠ X) (order : small.Pairwise (· < ·))
    (below : ∀ d ∈ small, ∀ t ∈ big, d < t)
    (holes : ∀ d ∈ small, u d ≠ P ∧ u d ≠ X)
    (leg : LegalPath u xs) (off : Throughout (OffPeg P big) u xs)
    (allowed : Fin 4 → Prop)
    (last : ∀ d ∈ small, run u xs d ≠ P → allowed (omitPeg P (run u xs d))) :
    Parkable P big u xs allowed 5 ∨ 5 * small.length ≤ movesOf small xs + 40 := by
  by_cases yes : Parkable P big u xs allowed 5
  · exact .inl yes
  obtain ⟨cuts,_,finish,gaps⟩ := select_cuts below leg off allowed last 5 (by decide) yes
  have h := six_snapshots P X px u small order holes cuts (by rwa [finish]) gaps
  exact .inr (finish ▸ h)

private theorem transfer_blocks {j F : Nat}
    (transfer : ∀ a b : Fin (k+1), Reach (n := j) (fun _ => a) (fun _ => b) F)
    (sorted : big.Pairwise (· < ·)) (start : Fin (k+1))
    (blocks : List (ParkingBlock n k)) (valid : LegalParking P big u blocks) :
    Reach (joinRanks (j := j) (fun _ => start) (onRemaining P big u))
      (joinRanks (fun _ => lastPark start blocks) (onRemaining P big (run u (parkingMoves blocks))))
      (movesOf big (parkingMoves blocks) + blocks.length*F) := by
  induction blocks generalizing start u with
  | nil =>
    simpa [parkingMoves,lastPark,movesOf,run] using
      Reach.refl (joinRanks (j := j) (fun _ => start) (onRemaining P big u))
  | cons a tail ih =>
    obtain ⟨leg,off,free,rest⟩ := valid
    have placeTower := (transfer start a.park).above_fixed (onRemaining P big u)
    have keep := replay_parked (j := j) P a.park big sorted u a.moves leg off free
    have follow := ih a.park rest
    simp only [parkingMoves,run_append,lastPark,List.length_cons,movesOf_append,Nat.succ_mul]
    exact ((placeTower.trans keep).trans follow).weaken (by omega)

/-- The final parking peg is already permitted. The extra cost for
inserting a j-disk tower is bounded by b transfers including setup. -/
theorem price_of_parking {j F b : Nat}
    (transfer : ∀ a t : Fin (k+1), Reach (n := j) (fun _ => a) (fun _ => t) F)
    (sorted : big.Pairwise (· < ·)) (A X : Fin (k+1))
    (start : onRemaining P big u = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onRemaining P big (run u xs)))
    (schedule : Parkable P big u xs (fun q => q ≠ A ∧ q ≠ X) b) :
    evacuationDistance (j+big.length) A X ≤ movesOf big xs + b*F := by
  obtain ⟨blocks,rfl,valid,le,stop⟩ := schedule
  have follow := transfer_blocks transfer sorted A blocks valid
  have init : joinRanks (j := j) (k := big.length) (fun _ => A) (fun _ => A) =
      fun _ => A := by funext i; simp [joinRanks]
  rw [start,init] at follow
  obtain ⟨ms,legal,arrive,len⟩ := follow
  have ev : EvacuationLength (j+big.length) A X ms.length := by
    refine ⟨ms,legal,?_,rfl⟩
    rw [arrive]
    intro i
    unfold joinRanks
    split
    · exact stop A
    · exact finish _
  exact Nat.le_trans (evacuationDistance_spec ev).2
    (Nat.le_trans len (Nat.add_le_add_left (Nat.mul_le_mul_right F le) _))

end Selection
end Hanoi.Snapshots
