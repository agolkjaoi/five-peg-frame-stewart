import HanoiReplayFiveExact

/-! A short audit of the statement. Run with
`lake env lean checks/CheckFivePeg.lean` after building. -/
open Hanoi Hanoi.Replay Hanoi.FrameLevels

namespace Audit

/-- f(0) = 0. For positive n the cost is the attained minimum of
2 f(u) + g(k) over u + k = n with k positive. -/
def Splits (f g : Nat → Nat) : Prop :=
  f 0 = 0 ∧
  (∀ u v, f (u+(v+1)) ≤ 2*f u + g (v+1)) ∧
  (∀ n, 0 < n → ∃ u v, n = u+(v+1) ∧ f n = 2*f u + g (v+1))

theorem four : Splits frameFour (fun k => 2^k-1) := by
  have bound (u v) : frameFour (u+(v+1)) ≤ 2*frameFour u + (2^(v+1)-1) :=
    (frameFour_spec _).2 _ (.split v (frameFour_spec _).1)
  refine ⟨Nat.eq_zero_of_le_zero ((frameFour_spec 0).2 0 .empty),bound,?_⟩
  suffices step : ∀ n f, FourSplitPlan n f → 0 < n → f = frameFour n →
      ∃ u v, n = u+(v+1) ∧ frameFour n = 2*frameFour u + (2^(v+1)-1) from
    fun n pos => step n _ (frameFour_spec _).1 pos rfl
  intro n f plan pos eq
  cases plan with
  | empty => omega
  | @split u f v small =>
    have le := (frameFour_spec _).2 _ small
    exact ⟨u,v,rfl,Nat.le_antisymm (bound u v) (by omega)⟩

theorem five : Splits frameFive frameFour := by
  have bound (u v) : frameFive (u+(v+1)) ≤ 2*frameFive u + frameFour (v+1) :=
    (frameFive_spec _).2 _ (.split v (frameFive_spec _).1)
  refine ⟨Nat.eq_zero_of_le_zero ((frameFive_spec 0).2 0 .empty),bound,?_⟩
  suffices step : ∀ n f, FiveSplitPlan n f → 0 < n → f = frameFive n →
      ∃ u v, n = u+(v+1) ∧ frameFive n = 2*frameFive u + frameFour (v+1) from
    fun n pos => step n _ (frameFive_spec _).1 pos rfl
  intro n f plan pos eq
  cases plan with
  | empty => omega
  | @split u f v small =>
    have le := (frameFive_spec _).2 _ small
    exact ⟨u,v,rfl,Nat.le_antisymm (bound u v) (by omega)⟩

example : Propagation.distance 2 27 = 223 :=
  (five_distance 27).trans (five_level 4 7 (by decide))

example : EssentialLowerBound 42 5 146 ∧ ChangingPath 42 5 146 := by
  obtain ⟨lo,hi,_⟩ := five_grosu 42 (by decide)
  rw [show frameFive 42 = 575 from five_level 5 7 (by decide)] at lo hi
  exact ⟨lo,hi⟩

end Audit

#print Hanoi.Legal
#print Hanoi.LegalPath
#print Hanoi.run
#print Hanoi.place
#print Hanoi.Essential.Visits
#check five_exact
#check five_essential_exact
#print axioms Audit.four
#print axioms Audit.five
#print axioms qFive
#print axioms five_frame_stewart
#print axioms five_distance
#print axioms five_grosu
#print axioms five_exact
#print axioms five_essential_exact
