import HanoiReplaySwitchDiscard

open Hanoi Hanoi.Replay Hanoi.Replay.Switch

#print axioms mixed_upper
#print axioms prefix_three
#print axioms upper_pair
#print axioms Cut.upper_score
#print axioms Located.right_with_discard
#print axioms Located.right_budget
#print axioms Located.before_paid
#print axioms Located.scan_bound
#print axioms Located.eight_no_scan
#print axioms Located.nine_free
#print axioms Located.prefix_line
#print axioms no_complete_budget
#print axioms Located.complete_live
#print axioms Located.complete_line
#print axioms Located.few_after
#print axioms Scan.zero_of_missed
#print axioms Located.range
#print axioms remaining_of_bounded

#check Located.scan_bound
#check Located.eight_no_scan
#check Located.nine_free
#check Located.few_after
#check Scan.missed_peg
#check Located.range
#check Range.level_five
#check Range.level_six
#check remaining_of_bounded

example {k g L} (h : Range 1 k g L) (nine : g = 9) :
    k ≤ 20 ∧ L + 24 ≤ 4*k := by
  obtain ⟨_,_,_,_,sum,_,pay⟩ := h.level_five
  omega

example {k g L} (h : Range 1 k g L) :
    L ≤ 88 := h.level_five.2.2.2.2.2.1

example {k g L} (h : Range 2 k g L) :
    9 ≤ k ∧ k+g ≤ 46 := ⟨h.level_six.1,h.level_six.2.2.2.2⟩
