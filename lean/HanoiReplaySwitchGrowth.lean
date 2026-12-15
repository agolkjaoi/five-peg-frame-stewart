import HanoiReplaySwitchLevelTest

/-! Growth estimates for the simultaneous supporting lines.
All exponents and disk counts below are unbounded. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook FrameLevels IntervalBound

variable {t a u m h d : Nat}

theorem fourLine_value (h : Nat) :
    Switch.fourLine h = 2^(h+1)*(tri (h+2)+1)+1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Switch.fourLine,ih,show h+1+2 = h+2+1 by omega,tri_succ (h+2)]
    have e := three_exact (h+1)
    rw [show h+1+2=h+2+1 by omega] at e
    rw [Nat.pow_succ 2 (h+1),Nat.mul_comm _ 2] at e ⊢
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at e ⊢
    omega

theorem jump_value (h : Nat) :
    jump h+1 = 2^(h+1)*(tri (h+1)+1) := by
  cases h with
  | zero => decide
  | succ h =>
    rw [jump,fourLine_value,Nat.pow_succ 2 (h+1),Nat.mul_comm _ 2,Nat.mul_assoc]
    rw [show h+1+1=h+2 by omega]
    have pos : 0 < 2^(h+1)*(tri (h+2)+1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    omega

theorem five_constant_value (m : Nat) :
    General.K 2 m + 2 = 2^(m+1)*(tet (m+2)+(m+2)) := by
  induction m with
  | zero => simp [General.seed,tri,tet]
  | succ m ih =>
    have line := fourLine_value (m+1)
    rw [fourLine_eq,debit,towerChargeAt] at line
    rw [General.step,General.charge,show m+1+2=m+2+1 by omega,tet]
    rw [show m+1+2=m+2+1 by omega] at line
    rw [Nat.pow_succ 2 (m+1),Nat.mul_comm _ 2] at line ⊢
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at ih line ⊢
    omega

theorem transfer_unit (le : tri m ≤ u) (hi : u < tri (m+1)) :
    frameFour (u+1) ≤ 2^m*(u+1) := by
  have li : m ≤ tri m := by
    cases m with
    | zero => omega
    | succ m => rw [tri_succ]; omega
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [tri_succ] at hi
  rw [Nat.add_assoc,four_level m (e+1) (by omega),Nat.mul_add (2^m) (tri m)]
  have cost : costFour m ≤ 2^m*tri m := by
    cases m with
    | zero => decide
    | succ m =>
      rw [costFour_succ,Nat.mul_comm m]
      have pos := Nat.two_pow_pos (m+1)
      have le := Nat.mul_le_mul_left (2^(m+1)) li
      rw [Nat.mul_succ] at le
      omega
  omega

/-- There is room for both the delay and the initial gather even
when all the shares are still free. -/
theorem exp_delay (ht : 80 ≤ t) (small : 2*m ≤ t) :
    ∃ R, 1 ≤ R ∧ 2^t = 2^(m+1)*R ∧ (R+t+3)*2^m ≤ 2^t := by
  let d := t-(m+1)
  have eq : m+1+d=t := by unfold d; omega
  have big : t+3 ≤ 2^d := by
    have ld : 39 ≤ d := by omega
    have bound : 2*d+5 ≤ 2^d := by
      suffices more : ∀ z, 39 ≤ z → 2*z+5 ≤ 2^z from more d ld
      intro z
      induction z with
      | zero => omega
      | succ z ih =>
        intro hz
        by_cases small : z=38
        · subst z; decide
        specialize ih (by omega)
        rw [Nat.pow_succ]; omega
    omega
  have price : 2^t = 2^(m+1)*2^d := by rw [← Nat.pow_add,eq]
  refine ⟨2^d,Nat.two_pow_pos _,price,?_⟩
  rw [price,Nat.pow_succ 2 m,Nat.mul_assoc,Nat.mul_comm _ (2^m)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem half_exponent (ht : 80 ≤ t) (lo : tri m ≤ u) (size : u < 2*(t+4)) :
    2*m ≤ t := by
  have sq := twice_tri m
  rw [Nat.mul_succ] at sq
  by_cases big : 40 ≤ m
  · have := Nat.mul_le_mul_right m big
    omega
  omega

theorem sixth_exponent (ht : 80 ≤ t) (lo : tri m ≤ u) (size : u < t+4) :
    6*m ≤ t := by
  have sq := twice_tri m
  rw [Nat.mul_succ] at sq
  by_cases big : 14 ≤ m
  · have := Nat.mul_le_mul_right m big
    omega
  omega

def outsideConstant (m : Nat) := if m = 0 then 0 else tet (m+1)+(m+1)

theorem ActiveCost.atExponent {x w : Nat} (cost : ActiveCost x w) (m : Nat) :
    2^m*x ≤ w + 2^m*outsideConstant m := by
  cases m with
  | zero => simpa [outsideConstant] using cost.1
  | succ m =>
    have p := cost.2 m
    have k := five_constant_value m
    rw [outsideConstant,if_neg (Nat.succ_ne_zero _)]
    rw [show m.succ+1 = m+2 by rfl]
    omega

theorem outside_ratio (ht : 80 ≤ t) (lo : tri m ≤ u) (size : u < t+4) :
    8*outsideConstant m + 20*u ≤ t*u := by
  have sm := sixth_exponent ht lo size
  by_cases positive : 0 < m
  case neg =>
    rw [show m=0 by omega,outsideConstant,if_pos rfl]
    simpa using Nat.mul_le_mul_right u (show 20 ≤ t by omega)
  have basic : 8*m*m + 100*m + 96 ≤ 3*(t*m) := by
    by_cases big : 3 ≤ m
    · have h := Nat.mul_le_mul_right m sm
      have z := Nat.mul_le_mul_right m ht
      rw [Nat.mul_assoc] at h
      rw [Nat.mul_assoc 8]
      omega
    have e : m = 1 ∨ m = 2 := by omega
    rcases e with rfl|rfl <;> simp [Nat.mul_two] <;> omega
  have wide := Nat.mul_le_mul_right (m+1) basic
  have cub : 6*tet (m+1) ≤ (m+1)*(m+2)*(m+3) := by
    rw [tet_formula]
    exact Nat.mul_div_le _ _
  have price : 8*(tet (m+1)+(m+1)) + 20*tri m ≤ t*tri m := by
    have eq := twice_tri m
    have sc : 2*(t*tri m) = t*(m*(m+1)) := by rw [← eq,Nat.mul_left_comm]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm m 3,Nat.mul_comm m 2,Nat.mul_left_comm m 2,Nat.mul_left_comm m 3] at eq sc cub wide
    omega
  have ext := Nat.mul_le_mul_left (t-20) lo
  rw [Nat.sub_mul,Nat.sub_mul] at ext
  have enough := Nat.mul_le_mul_right u (show 20 ≤ t by omega)
  unfold outsideConstant
  split <;> omega

theorem high_exponent (ht : 80 ≤ t) (ha : 2*a ≤ 3*t)
    (big : 2^t < 2*(2^(h+1)*a)) : 7*t ≤ 8*(h+1) := by
  apply Nat.le_of_not_gt
  intro no
  let d := t-(h+1)
  have ld : 10 ≤ d := by unfold d; omega
  have power : ∀ q, 10 ≤ q → 24*q ≤ 2^q := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      intro ok
      by_cases bottom : q=9
      · subst q; decide
      specialize ih (by omega)
      rw [Nat.pow_succ]; omega
  have bound := power d ld
  have enough : 2*a ≤ 2^d := by unfold d at *; omega
  have := Nat.mul_le_mul_left (2^(h+1)) enough
  rw [← Nat.pow_add,show h+1+d=t by unfold d; omega,Nat.mul_left_comm] at this
  omega

theorem jump_large (ha : 2*a ≤ 3*t) (hi : 7*t ≤ 8*(h+1)) :
    t*(2^(h+1)*a) ≤ 4*(jump h+1) := by
  have sq := Nat.mul_le_mul hi hi
  have prod := Nat.mul_le_mul_left t ha
  have base : t*a ≤ 4*(tri (h+1)+1) := by
    have eq := twice_tri (h+1)
    rw [Nat.mul_mul_mul_comm 7, Nat.mul_mul_mul_comm 8] at sq
    rw [Nat.mul_left_comm t 2,Nat.mul_left_comm t 3] at prod
    rw [Nat.mul_succ] at eq
    omega
  rw [jump_value,Nat.mul_left_comm t,Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ base

end Hanoi.Replay.Switch
