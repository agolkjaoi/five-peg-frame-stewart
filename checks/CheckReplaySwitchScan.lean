import HanoiReplaySwitchEntries

open Hanoi Hanoi.Essential Hanoi.Replay Hanoi.Replay.Switch

#print axioms tower_prefix_line
#print axioms Located.ordinary_distance
#print axioms Located.share_allowance
#print axioms gathered_direction
#print axioms Located.outsider
#print axioms Route.gather
#print axioms Located.few_requests
#print axioms scan
#print axioms Scan.route
#print axioms Scan.first_cost
#print axioms Cut.outside_play
#print axioms Located.one_free
#print axioms Located.one_scan
#print axioms Located.entries_copies
#print axioms Located.scan_tests
#print axioms schedules_of_remaining
#print axioms six_fs_of_remaining
#print axioms six_essential_of_remaining
#print ScanTests
#print RemainingSchedules
#check six_fs_of_remaining
#check six_essential_of_remaining

namespace ScanExample

/-- The three upper requests use 12, 34, 12. The middle request
closes one interval and starts another. Disk 0 moves once in each. -/
def c : Board 3 6 := fun i => if i = 0 then 4 else if i = 1 then 1 else 3
def path : List (Move 3 6) := [(1,2),(0,1),(2,4),(0,3),(1,1)]

theorem legal : LegalPath c path := by
  simp [path,LegalPath,Legal,c,place]
  decide

theorem two : Scan 0 5 1 c path 2 := by
  refine .step (us := [(1,2),(0,1)]) (x := (2,4)) (vs := [(0,3),(1,1)]) (by decide) ?_ ?_ ?_
  · intro full
    have := complete_many (e := edge 1 2) full
    omega
  · change Complete 0 5 ([edge 1 2,edge 3 4] : Word 6)
    intro A hp hq
    simp [requests,edge,Gates.ends]
    omega
  refine .step (us := [(2,4),(0,3)]) (x := (1,1)) (vs := []) (by decide) ?_ ?_ ?_
  · intro full
    have := complete_many (e := edge 3 4) full
    omega
  · change Complete 0 5 ([edge 3 4,edge 2 1] : Word 6)
    intro A hp hq
    simp [requests,edge,Gates.ends]
    omega
  · exact .stop (fun full => by
      have := complete_many (e := edge 2 1) full
      omega)

theorem work_exact : work (fun i => i.val < 1) path = 2 := by
  simp [path,work,List.countP_cons]

theorem serve (n : Nat) (d : Board n 6) (outside : ∀ i, CommonPeg 0 5 (d i)) :
    Service d 0 5 4 (high 1 c path) (5*frameFour n) := by
  obtain ⟨A,a,route⟩ := two.route (B := 4) ⟨by decide,by decide⟩
  exact route.gather (by decide) a outside

#print axioms legal
#print axioms two
#print axioms work_exact
#print axioms serve

end ScanExample
