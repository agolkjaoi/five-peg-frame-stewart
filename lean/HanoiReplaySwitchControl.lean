import HanoiReplaySwitchTable

/-! A sufficient criterion for a whole replay level. At a copying
horizon the remaining transfers of all free shares fit in a fixed
budget. Moving one entry back preserves this inequality. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {t g a k K v u : Nat} {fund : Nat → Nat}

def margin (t a u : Nat) (fund : Nat → Nat) :=
  max (2^(t+1)*u + a - fund u) (2^(t+1)*(a+(a+u))+2 - 2*2^(t+1)*(t+4))

structure Control (t : Nat) (fund : Nat → Nat) : Prop where
  init : ∀ u, u < 2*(t+4) → 3*frameFour u ≤ fund u
  cap : ∀ u, fund u ≤ 2^(t+1)*u
  step : ∀ a u, 0 < a → a+u < 2*(t+4) → margin t a u fund < subsidy a t →
    ∃ R, LineRate t a (margin t a u fund) R ∧ (R+t+3)*frameFour (u+1) ≤ fund (u+1)

theorem Payment.margin_lt (pay : Payment t (a+u) a K k v)
    (budget : (K+3)*frameFour u ≤ fund u) (cap : fund u ≤ 2^(t+1)*u) :
    v + margin t a u fund < 2^(t+1)*a := by
  have late := pay.wide
  rw [WideFits,show a+u-a=u by omega,Nat.mul_add,Nat.mul_assoc 2] at late
  have side := pay.right
  rw [Nat.mul_add (2^(t+1)) a u,show 4*2^(t+1)*(t+4) = 2*(2*2^(t+1)*(t+4)) by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]] at side
  rw [margin,Nat.mul_add,Nat.mul_add]
  omega

theorem Payment.next_budget (ctl : Control t fund) (pay : Payment t (a+u) a K k v)
    (pos : 0 < a) (size : a+u < 2*(t+4)) (budget : (K+3)*frameFour u ≤ fund u) :
    (k+1+3)*frameFour (u+1) ≤ fund (u+1) := by
  have under := pay.margin_lt budget (ctl.cap u)
  have bound := pay.below (by omega)
  have more := rise_linear t k (a+(2^(t+1)*a-v))
  obtain ⟨R,rate,fit⟩ := ctl.step a u pos size (by unfold subsidy; omega)
  have limit : k < R+t := Nat.lt_of_not_ge (fun many =>
    Nat.not_le_of_gt under (pay.deadline _ _ rate many))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) fit

theorem Walk.controlled (ctl : Control t fund) (walk : Walk t g a K)
    (room : a ≤ g) (size : g < 2*(t+4)) (budget : (K+3)*frameFour (g-a) ≤ fund (g-a)) :
    False := by
  induction a generalizing K with
  | zero =>
    rw [Walk] at walk
    apply walk.2
    simp only [WideFits,Nat.sub_zero,Nat.add_zero,Nat.mul_assoc 2]
    rw [Nat.sub_zero] at budget
    have := ctl.cap g
    omega
  | succ a ih =>
    obtain ⟨k,v,pay,next⟩ := walk
    apply ih next (by omega)
    have p : Payment t (a+1+(g-(a+1))) (a+1) K k v := by rwa [Nat.add_sub_of_le room]
    have le := Payment.next_budget ctl p (by omega) (by omega) budget
    rwa [show g-(a+1)+1=g-a by omega] at le

theorem Control.schedules (ctl : Control t fund) (pos : 1 ≤ t)
    (size : 2*(t+4) ≤ Propagation.start 2 (t+2)) : BoundedSchedules t := by
  apply schedules_of_no_walk pos size
  intro g a room cap walk
  exact walk.controlled ctl room cap (ctl.init _ (by omega))

end Hanoi.Replay.Switch
