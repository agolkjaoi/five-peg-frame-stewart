import HanoiReplaySwitchHigh
import HanoiReplaySwitchResidual

/-! Close all positive-index six-peg schedules and replay prices.
The five-peg capacity certificate is not used at this stage. -/
namespace Hanoi.Replay.Switch
open Essential General FrameLevels IntervalBound

theorem later_size (t : Nat) (lo : 11 ≤ t) :
    2*(t+4) ≤ Propagation.start 2 (t+2) := by
  rw [startFive]
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases bottom : t = 10
    · subst t; decide
    specialize ih (by omega)
    rw [show t+1+2=t+2+1 by omega,tet,tri_succ]
    omega

theorem later_schedules (t : Nat) (lo : 11 ≤ t) : BoundedSchedules t := by
  intro n
  have size := later_size t lo
  by_cases early : t < 14
  · obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp first_tests
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    have test : smallTest t := by
      have : t=11 ∨ t=12 ∨ t=13 := by omega
      rcases this with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    exact (small_sound test).schedules (by omega) size
  by_cases mid : t < 80
  · exact (middle_control (by omega) mid).schedules (by omega) size
  exact (high_control (by omega)).schedules (by omega) size

theorem six_bounded_schedules (t : Nat) (pos : 1 ≤ t) : BoundedSchedules t := by
  intro n
  by_cases small : t ≤ 10
  · exact checked_schedules t pos small
  exact later_schedules t (by omega)

theorem six_positive_prices (t : Nat) (pos : 1 ≤ t) : Price 3 t :=
  price_of_bounded pos (six_bounded_schedules t pos)

theorem six_residual (t : Nat) (lo : 11 ≤ t) : ResidualSchedules t := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg _ _ _ _ _ _
  exact later_schedules t lo c left xs P Q f b pre mid post r B u o obs short loc tight tests rg

end Hanoi.Replay.Switch
