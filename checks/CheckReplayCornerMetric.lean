import HanoiReplayCornerProject

open Hanoi Hanoi.Essential Hanoi.Replay Hanoi.Replay.Switch Hanoi.Replay.General.Virtual

#print axioms Triangle.shortest
#print axioms Triangle.scale
#print axioms Triangle.packed_land
#print axioms Placed.opening
#print axioms corrected_base
#print axioms CorrectedPrice.double
#print axioms Packet.corrected
#print axioms fork_reserved
#print axioms Opening.reserve
#print axioms choose_charges
#print axioms LeftArm.price
#print axioms CorrectedLine.sparse
#print axioms CorrectedLine.small_arm
#print axioms CorrectedLine.low_guard
#print axioms Triangle.activate
#print axioms guard_omitted
#print axioms guard_kept
#print axioms CorrectedLine.low_packet
#print axioms Triangle.change_stack
#print axioms Triangle.from_tower
#print axioms Opening.cut_length
#print axioms Opening.replacement_budget
#print axioms step_of_high_packet
#print axioms six_fs_of_high_packet
#print axioms six_essential_of_high_packet
#check six_fs_of_high_packet
#check six_essential_of_high_packet
#print HighPacketArm

namespace CornerMetricTest

def S : List (Fin 4) := [0,1,2]
def top : Board 1 4 := fun _ => 0
def d : Board 2 4 := withBase top 1
def c : Board 3 4 := withBase d 2

theorem tri : Triangle S := ⟨by decide,rfl⟩

/-- In increasing rank order the packet ends on 0,1. The correction
is one because both corner distances together cost four moves. -/
theorem example_cost :
    cornerDist S d 0 = 3 ∧ nearCost S d 0 = 1 ∧ saved S d 0 = 2 ∧ excess S d 0 = 1 := by
  have a : (0 : Fin 4) ∈ S := by decide
  have b : (1 : Fin 4) ∈ S := by decide
  have e : (2 : Fin 4) ∈ S := by decide
  have x := tri.dist_other b a (by decide) 1
  have y := tri.dist_other e a (by decide) 1
  change cornerDist S top 1 + 1 = 2 at x
  change cornerDist S top 2 + 1 = 2 at y
  have dist := dist_base S top 0 1
  rw [if_neg (by decide),tri.unique a b (by decide) e (by decide) (by decide)] at dist
  have near := tri.near_bottom a b (by decide) top
  have cost := tri.saved_eq a d
  unfold d excess at *
  omega

theorem at_last {n : Nat} (u : Board n 4) (b : Fin 4) : withBase u b (Fin.last n) = b := by
  simp [withBase]

theorem opening :
    ∃ w xs, Opening S 0 d Fin.castSucc w (Fin.last 2,2) xs ∧
      run w ((Fin.last 2,2)::xs) = c := by
  have eq : c ∘ Fin.castSucc = d := by funext i; simp [c,withBase]
  have resident : Resident S d := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [d,at_last]; decide
    | cast i => simp [S,d,withBase,top]
  have pr : Placed S c (@Fin.castSucc 2) := by
    refine ⟨by rw [eq]; exact resident,fun _ _ lt => lt,?_⟩
    intro i j lt _
    induction j using Fin.lastCases with
    | last => have h := Fin.castSucc_lt_last i; omega
    | cast j => exact ⟨_,rfl⟩
  have base : c (Fin.last 2) = 2 := at_last d 2
  obtain ⟨w,xs,h,last⟩ := pr.opening (f := Fin.last 2) (A := 0) tri
    (by decide) (by rw [base]; decide) (by rw [base]; decide) Fin.castSucc_lt_last
    (by
      intro j lt _ _
      induction j using Fin.lastCases with
      | last => exact False.elim ((Fin.lt_irrefl _) lt)
      | cast j => exact ⟨_,rfl⟩)
  rw [eq,base] at h
  rw [base] at last
  exact ⟨_,_,h,last⟩


/-- The cut is still available when there is no suffix at all. All
four preparation moves and the board at their end must be retained. -/
theorem reserved_example :
    ∃ w ms, LegalPath w ms ∧ (∀ i, Visits ms i) ∧ run w ms = c ∧ ms.length = 4 ∧
      2*3 + excess S d 0 ≤ ms.length + 6 ∧ Nonempty (Reserved w ms []) := by
  obtain ⟨w,xs,h,last⟩ := opening
  let ms := (Fin.last 2,(2 : Fin 4))::xs
  have live : Visits ms (Fin.castSucc (Fin.last 1)) := by
    apply Classical.byContradiction
    intro no
    have fixed := run_stationary w _ ms (fun m hm e => no ⟨m,hm,e⟩)
    have done : run w ms (Fin.castSucc (Fin.last 1)) = 1 := by
      have b := congrFun h.finish (Fin.last 1)
      rw [d,at_last] at b
      exact b
    exact (by decide : (0 : Fin 4) ≠ 1) ((h.tower _).symm.trans (fixed.symm.trans done))
  have all (i) : Visits ms i := by
    induction i using Fin.lastCases with
    | last => exact ⟨_,List.mem_cons_self,rfl⟩
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact live
      | cast i =>
        apply Classical.byContradiction
        intro no
        have lt := h.ranks.order _ _ (Fin.castSucc_lt_last i)
        exact (barrier _ _ lt w ms h.legal no).1 ((h.tower _).trans (h.tower _).symm) live
  have l : LegalPath w (ms++[]) := by rw [List.append_nil]; exact h.legal
  have v (i) : Visits (ms++[]) i := by rw [List.append_nil];exact all i
  have pay := corrected_base h l v
  rw [show General.K 1 0 = 6 by simp [General.K,Hanoi.IntervalBound.tri]] at pay
  rw [List.append_nil] at pay
  exact ⟨w,ms,h.legal,all,last,by simp [ms,h.length,example_cost.1],
    pay,h.reserve l v⟩

#print axioms reserved_example

/-- Cut between the two packet ranks. Only the second packet disk
and the guard occur in the retained word. Two moves were low. -/
theorem projection_example :
    ∃ w ms, LegalPath w ms ∧ run w ms = c ∧ (high 1 w ms).length = 2 ∧
      work (fun i => i.val < 1) ms = 2 := by
  obtain ⟨w,xs,o,finish⟩ := opening
  have len := (o.cut_length (q := 1) (m := 1) (r := 1) (by decide)
    (fun _ => Iff.rfl)).2
  have board : upper (r := 1) (m := 1) d = fun _ => (1 : Fin 4) := by
    funext i
    have eq : Fin.natAdd 1 i = Fin.last 1 := by simp [Fin.ext_iff]
    rw [upper,eq,d,at_last]
  rw [board] at len
  have cost := tri.dist_other (A := 0) (B := 1) (by decide) (by decide) (by decide) 1
  have h := split_cost 1 w ((Fin.last 2,2)::xs)
  have size : (high 1 w ((Fin.last 2,2)::xs)).length = 2 := len.trans cost
  rw [size,List.length_cons,o.length,example_cost.1] at h
  refine ⟨w,_,o.legal,finish,size,?_⟩
  exact Nat.add_right_cancel h

#print axioms projection_example

end CornerMetricTest
