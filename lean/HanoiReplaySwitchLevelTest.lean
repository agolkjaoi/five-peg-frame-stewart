import HanoiReplaySwitchControl

/-! Scalar tests for the line condition. The cost used for outsiders
is a maximum of six supporting lines and the disk count. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {t g a d k R v u x w h : Nat}

def workFloor (x : Nat) :=
  max 1 (max x (max (2*x-10) (max (4*x-50) (max (8*x-190)
    (max (16*x-638) (max (32*x-1982) (64*x-5822)))))))

theorem ActiveCost.floor (cost : ActiveCost x w) (le : u ≤ x) (pos : 0 < w) :
    workFloor u ≤ w := by
  have a := cost.1
  have b := cost.2 0
  have c := cost.2 1
  have d := cost.2 2
  have e := cost.2 3
  have f := cost.2 4
  have g := cost.2 5
  simp [General.K,threeDeficit,IntervalBound.tri] at b c d e f g
  unfold workFloor
  omega

def slopeTest (t a d R h : Nat) : Bool :=
  let b := subsidy a (h+1)
  let s := 2*subsidy a h
  let m := jump h + d + 1
  let y := (m-s)/(2^(t+1)-1)
  decide (b ≤ d + R) || (decide (s ≤ m) && decide (b ≤ d + R*workFloor (y+1)))

theorem slopeTest_sound (test : slopeTest t a d R h) (cost : ActiveCost x w) (pos : 0 < w) :
    subsidy a (h+1) ≤ d + R*w ∨
      (2^(t+1)-1)*x + 2*subsidy a h ≤ jump h + d + w + 1 := by
  have le : R ≤ R*w := Nat.le_mul_of_pos_right _ pos
  rcases Bool.or_eq_true_iff.mp test with yes|next
  · have := of_decide_eq_true yes
    exact .inl (by omega)
  obtain ⟨space,ok⟩ := Bool.and_eq_true_iff.mp next
  have enough := of_decide_eq_true space
  have bound := of_decide_eq_true ok
  let y := (jump h + d + 1-2*subsidy a h)/(2^(t+1)-1)
  by_cases high : y < x
  · have cm := cost.floor (u := y+1) high pos
    exact .inl (Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_left R cm) d))
  have posm : 0 < 2^(t+1)-1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos t; omega
  have small := (Nat.le_div_iff_mul_le posm).mp (show x ≤ y by omega)
  rw [Nat.mul_comm] at small
  exact .inr (by omega)

def rateTest (t a d R : Nat) :=
  decide (1 ≤ R) && (List.range t).all (slopeTest t a d R)

theorem rateTest_sound (test : rateTest t a d R) : LineRate t a d R := by
  obtain ⟨one,steps⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨of_decide_eq_true one,fun h lt _ _ cost pos =>
    slopeTest_sound (List.all_eq_true.mp steps h (List.mem_range.mpr lt)) cost pos⟩

theorem LineRate.weaken {b e : Nat} (rate : LineRate t a d R)
    (small : b ≤ a) (large : d ≤ e) : LineRate t b e R := by
  have mono (i : Nat) : subsidy b i ≤ subsidy a i := by
    have eq (z : Nat) : subsidy z i = (2^i-1)*z := by rw [Nat.sub_mul,Nat.one_mul,subsidy]
    rw [eq,eq]
    exact Nat.mul_le_mul_left _ small
  refine ⟨rate.1,?_⟩
  intro h lt x w cost pos
  have := mono h
  have := mono (h+1)
  rcases rate.2 h lt x w cost pos with le|le <;> omega

def period (t : Nat) (fund : Nat → Nat) (u : Nat) :=
  fund (u+1) / transferCost (u+1) - (t+3)

def periodTest (t : Nat) (fund : Nat → Nat) (a u d : Nat) :=
  let R := period t fund u
  decide ((R+t+3)*transferCost (u+1) ≤ fund (u+1)) && rateTest t a d R

theorem period_sound {fund : Nat → Nat} (test : periodTest t fund a u d) :
    ∃ R, LineRate t a d R ∧ (R+t+3)*frameFour (u+1) ≤ fund (u+1) := by
  obtain ⟨fit,ok⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨_,rateTest_sound ok,Nat.le_trans
    (Nat.mul_le_mul_left _ (transferCost_le _)) (of_decide_eq_true fit)⟩

def budgetTest (t : Nat) (fund : Nat → Nat) :=
  (List.range (2*(t+4))).all (fun u => decide (3*transferCost u ≤ fund u))

theorem budget_sound {fund : Nat → Nat} (ok : budgetTest t fund)
    (room : u < 2*(t+4)) : 3*frameFour u ≤ fund u :=
  Nat.le_trans (Nat.mul_le_mul_left _ (transferCost_le _))
    (of_decide_eq_true (List.all_eq_true.mp ok u (List.mem_range.mpr room)))

def smallFund (t u : Nat) :=
  if u = 1 then 2^(t+1)-2^(t+1)/3 else 2^t*u

def smallTest (t : Nat) : Bool :=
  budgetTest t (smallFund t) &&
    (List.range (2*(t+4))).all fun a => (List.range (2*(t+4)-a)).all fun u =>
      let d := margin t a u (smallFund t)
      decide (subsidy a t ≤ d) || periodTest t (smallFund t) a u d

theorem small_sound (ok : smallTest t) : Control t (smallFund t) := by
  obtain ⟨init,tests⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun _ hu => budget_sound init hu,?_,?_⟩
  · intro u
    unfold smallFund
    split
    · rename_i e; rw [e,Nat.mul_one]; exact Nat.sub_le _ _
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega
  intro a u _ size gap
  have row := List.all_eq_true.mp tests a (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row u (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp entry with no|yes
  · exact False.elim (Nat.not_le_of_gt gap (of_decide_eq_true no))
  exact period_sound yes

set_option maxHeartbeats 0 in
theorem first_tests : smallTest 11 && smallTest 12 && smallTest 13 := by decide +kernel

end Hanoi.Replay.Switch
