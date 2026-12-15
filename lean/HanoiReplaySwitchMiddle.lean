import HanoiReplaySwitchLevelTest

/-! With half of the value of the free shares set aside, a
single test at the largest possible visitor count suffices. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {t a u : Nat}

def halfFund (t u : Nat) := 2^t*u

theorem half_cap (t u : Nat) : halfFund t u ≤ 2^(t+1)*u := by
  rw [halfFund,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]; omega

theorem margin_half (t a u : Nat) : 2^t*u ≤ margin t a u (halfFund t) := by
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [halfFund,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]; omega

theorem half_size (gap : margin t a u (halfFund t) < subsidy a t) :
    u < a ∧ 3*a+2*u < 4*(t+4) := by
  have h := margin_half t a u
  have more : 2^(t+1)*(a+(a+u))+2 - 2*2^(t+1)*(t+4) < subsidy a t :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) gap
  unfold subsidy at gap more
  constructor
  · exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le gap (Nat.sub_le _ _)))
  apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
  rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,← Nat.mul_assoc 2 2] at more
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm (2^t) 3,
    Nat.mul_left_comm (2^t) 4,Nat.mul_left_comm (2^t) 2] at more ⊢
  omega

def maxTouched (t u : Nat) := (4*(t+4)-2*u-1)/3

def midTest (t : Nat) : Bool :=
  budgetTest t (halfFund t) &&
    (List.range (t+4)).all fun u =>
      periodTest t (halfFund t) (maxTouched t u) u (2^t*u)

theorem mid_sound (ok : midTest t) : Control t (halfFund t) := by
  obtain ⟨init,tests⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun _ hu => budget_sound init hu,half_cap t,?_⟩
  intro a u _ size gap
  obtain ⟨lt,small⟩ := half_size gap
  have entry := List.all_eq_true.mp tests u (List.mem_range.mpr (by omega))
  obtain ⟨R,rate,fits⟩ := period_sound entry
  exact ⟨R,rate.weaken (by unfold maxTouched; omega) (margin_half ..),fits⟩

def testBand (start len : Nat) :=
  (List.range len).all fun i => midTest (start+i)

theorem testBand_sound {b len : Nat} (check : testBand b len)
    (lo : b ≤ t) (hi : t < b+len) : Control t (halfFund t) := by
  have hit := List.all_eq_true.mp check (t-b) (List.mem_range.mpr (by omega))
  apply mid_sound
  simpa [Nat.add_sub_of_le lo] using hit

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem check_14 : testBand 14 16 := by decide +kernel
theorem check_30 : testBand 30 10 := by decide +kernel
theorem check_40 : testBand 40 10 := by decide +kernel
theorem check_50 : testBand 50 10 := by decide +kernel
theorem check_60 : testBand 60 10 := by decide +kernel
theorem check_70 : testBand 70 10 := by decide +kernel

theorem middle_control (lo : 14 ≤ t) (up : t < 80) : Control t (halfFund t) := by
  by_cases next : t < 30
  · exact testBand_sound check_14 (by omega) next
  by_cases next : t < 40
  · exact testBand_sound check_30 (by omega) next
  by_cases next : t < 50
  · exact testBand_sound check_40 (by omega) next
  by_cases next : t < 60
  · exact testBand_sound check_50 (by omega) next
  by_cases next : t < 70
  · exact testBand_sound check_60 (by omega) next
  by_cases next : t < 80
  · exact testBand_sound check_70 (by omega) next
  omega

end Hanoi.Replay.Switch
