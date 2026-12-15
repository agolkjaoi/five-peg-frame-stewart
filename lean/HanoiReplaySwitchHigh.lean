import HanoiReplaySwitchMiddle
import HanoiReplaySwitchGrowth

/-! The unrestricted tail of the six-peg replay inequalities. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook FrameLevels IntervalBound

variable {t a u m h x w R b : Nat}

theorem outside_scaled (ht : 80 ≤ t) (lo : tri m ≤ u) (size : u < t+4)
    (eq : 2^t = 2^(m+1)*R) (cost : ActiveCost x w) (cheap : 2^t*u + R*w < b) :
    4*((2^(t+1)-1)*x+b) ≤ t*b := by
  have bill := cost.atExponent m
  have scale := Nat.mul_le_mul_left (4*R) bill
  have factor : 4*R*2^m = 2^(t+1) := by
    rw [Nat.pow_succ,eq,Nat.pow_succ]
    rw [show 4 = 2*2 by decide]
    ac_rfl
  rw [Nat.mul_add,← Nat.mul_assoc,factor,← Nat.mul_assoc (4*R) (2^m),factor,
    Nat.mul_assoc 4 R] at scale
  have less : (2^(t+1)-1)*x ≤ 2^(t+1)*x := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have small := outside_ratio ht lo size
  have c : 8*outsideConstant m ≤ (t-20)*u := by rw [Nat.sub_mul]; omega
  have fee : 4*(2^(t+1)*outsideConstant m) ≤ (t-20)*b := by
    calc
      _ = 2^t*(8*outsideConstant m) := by
        rw [Nat.pow_succ,show 8=4*2 by decide]; ac_rfl
      _ ≤ 2^t*((t-20)*u) := Nat.mul_le_mul_left _ c
      _ = (t-20)*(2^t*u) := Nat.mul_left_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul] at fee
  have := Nat.mul_le_mul_right b (show 20 ≤ t by omega)
  omega

theorem tail_rate (ht : 80 ≤ t) (lo : tri m ≤ u) (size : u < t+4)
    (thin : 2*a ≤ 3*t) (pos : 1 ≤ R) (eq : 2^t = 2^(m+1)*R) :
    LineRate t a (2^t*u) R := by
  refine ⟨pos,?_⟩
  intro h _ x w cost use
  by_cases fast : subsidy a (h+1) ≤ 2^t*u + R*w
  · exact .inl fast
  right
  have cheap : 2^t*u + R*w < 2^(h+1)*a := by unfold subsidy at fast; omega
  have big : 2^t < 2*(2^(h+1)*a) := by
    by_cases zero : u = 0
    · have first : m=0 := by
        cases m with
        | zero => rfl
        | succ m => rw [tri_succ] at lo; omega
      rw [first] at eq
      have := Nat.le_mul_of_pos_right R use
      change 2^t = 2*R at eq
      omega
    have := Nat.le_mul_of_pos_right (2^t) (show 0 < u by omega)
    omega
  have width := jump_large thin (high_exponent ht thin big)
  have line := outside_scaled ht lo size eq cost cheap
  have small : 2*subsidy a h ≤ 2^(h+1)*a := by
    rw [subsidy,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]; omega
  omega

theorem high_control (ht : 80 ≤ t) : Control t (halfFund t) := by
  refine ⟨?_,half_cap t,?_⟩
  · intro u size
    cases u with
    | zero =>
      rw [show frameFour 0=0 from four_level 0 0 (by decide)]
      omega
    | succ u =>
      obtain ⟨m,e,eq,le⟩ := fourCell u
      have lo : tri m ≤ u := by omega
      have hi : u < tri (m+1) := by rw [tri_succ]; omega
      obtain ⟨R,_,_,cost⟩ := exp_delay ht (half_exponent ht lo (by omega))
      have cheap := Nat.mul_le_mul_right (u+1) cost
      rw [Nat.mul_assoc] at cheap
      rw [halfFund]
      exact Nat.le_trans (Nat.mul_le_mul (by omega : 3 ≤ R+t+3) (transfer_unit lo hi)) cheap
  intro a u _ size gap
  obtain ⟨lt,small⟩ := half_size gap
  obtain ⟨m,e,eq,le⟩ := fourCell u
  have lo : tri m ≤ u := by omega
  have hi : u < tri (m+1) := by rw [tri_succ]; omega
  obtain ⟨R,pos,scale,cost⟩ := exp_delay ht (half_exponent ht lo (by omega))
  have rate := tail_rate (a := a) ht lo (by omega) (by omega) pos scale
  refine ⟨R,rate.weaken (Nat.le_refl _) (margin_half ..),?_⟩
  have cheap := Nat.mul_le_mul_right (u+1) cost
  rw [Nat.mul_assoc] at cheap
  exact Nat.le_trans (Nat.mul_le_mul_left _ (transfer_unit lo hi)) cheap

end Hanoi.Replay.Switch
