import HanoiReplaySwitchSeven

/-! Verify a bound on the number of intervals before the next
entry. Each row ends with an inequality valid for the entire tail. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {t a g k h K v m u : Nat}

/-- Updating the loans weakly decreases each entry, preserving the
order in the slope index. -/
theorem advance_order {w : Nat → Nat} (order : ∀ i, w i ≤ w (i+1)) (t : Nat) :
    (∀ i, advanceLine t w i ≤ w i) ∧
      (∀ i, advanceLine t w i ≤ advanceLine t w (i+1)) := by
  have down (i : Nat) : advanceLine t w i ≤ w i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ h =>
      have := order h
      rw [advanceLine,updateLine]
      omega
  refine ⟨down,fun i => Nat.le_trans (down i) ?_⟩
  rw [advanceLine,updateLine]
  omega

theorem reprice_down {w : Nat → Nat} (order : ∀ i, w i ≤ w (i+1)) (t k h : Nat) :
    reprice t (k+1) w h ≤ reprice t k w h := by
  induction k generalizing w with
  | zero => exact (advance_order order t).1 h
  | succ k ih => exact ih (advance_order order t).2

theorem loans_mono (t a : Nat) (le : m ≤ k) : loans t a k ≤ loans t a m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans _ ih
    apply reprice_down
    intro i
    simp only [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

/-- A computable sequence of valid four-peg split plans. The length
argument controls only the candidate splits examined. -/
def stairs : Nat → Nat → Nat
  | 0, n => 2^n-1
  | h+1, n =>
      if h+1 ≤ n ∧ h*(h+1)/2 < n then 2*stairs h (n-(h+1)) + (2^(h+1)-1)
      else stairs h n

theorem stairs_plan (h n : Nat) : FourSplitPlan n (stairs h n) := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => exact .empty
    | succ n => simpa [stairs] using FourSplitPlan.split (u := 0) n .empty
  | succ h ih =>
    rw [stairs]
    split
    · rename_i ok
      have plan := FourSplitPlan.split h (ih (n-(h+1)))
      rwa [Nat.sub_add_cancel ok.1] at plan
    exact ih _

def transferCost (n : Nat) := stairs n n

theorem transferCost_le (n : Nat) : frameFour n ≤ transferCost n :=
  (frameFour_spec n).2 _ (stairs_plan n n)

def buysAll (t g a K v : Nat) : Prop :=
  2^(t+1)*g+(K+3)*transferCost (g-a) ≤ 2*2^(t+1)*(g-a)+a+v

instance (t g a K v : Nat) : Decidable (buysAll t g a K v) := by
  unfold buysAll; infer_instance

theorem buysAll.fits (ok : buysAll t g a h u) (up : K ≤ h) (cost : u ≤ v) :
    WideFits t g a K v := by
  have := Nat.mul_le_mul (Nat.add_le_add_right up 3) (transferCost_le (g-a))
  unfold buysAll at ok
  unfold WideFits
  omega

def earned (t a k : Nat) := 2^(t+1)*a - loans t a k

def buys (t g j K v : Nat) : Prop :=
  2^(t+1)*g+(K+2)*limit j ≤ 2*2^(t+1)*j+(g-j)+v

instance (t g j K v : Nat) : Decidable (buys t g j K v) := by unfold buys; infer_instance

/-- Upper bounds for the incoming scan count, indexed by the
number of shares still free at this observation. -/
def settled (t g a K k : Nat) : Prop :=
  let v := earned t a k
  buys t g (min 6 (g-a)) K v ∨
    4*2^(t+1)*(t+4) < 2*(v+2^(t+1)*g+3)+(k+1) ∨ 2^(t+1)*g ≤ v ∨
    buysAll t g a K v

instance (t g a K k : Nat) : Decidable (settled t g a K k) := by
  unfold settled; dsimp; infer_instance

def admissible (t g a m k : Nat) : Prop :=
  (2 ≤ a ∧ k+1 ≤ m) ∨ buys t g (min 6 (g-a+1)) (k+1) (earned t a k)

instance (t g a m k : Nat) : Decidable (admissible t g a m k) := by
  unfold admissible; infer_instance

def verifyRow (t g a K m : Nat) : Nat → Nat → Bool
  | 0, k => decide (settled t g a K k)
  | len+1, k => decide (settled t g a K k) ||
      (decide (admissible t g a m k) && verifyRow t g a K m len (k+1))

theorem Payment.unsettled (pay : Payment t g a K k v) (room : a ≤ g)
    (up : K ≤ h) (before : u ≤ k) : ¬settled t g a h u := by
  have le := loans_mono t a before
  have funds := pay.lines
  have cheap : earned t a u ≤ v := by unfold earned; omega
  have side := pay.right
  have gap := pay.empty
  rintro (ok|over|stop|all)
  · apply pay.latest
    refine ⟨min 6 (g-a),by omega,by omega,?_⟩
    have := Nat.mul_le_mul_right (limit (min 6 (g-a))) (Nat.add_le_add_right up 2)
    unfold buys at ok
    omega
  · omega
  · omega
  · exact pay.wide (all.fits up cheap)

theorem Payment.row {len : Nat} (pay : Payment t g a K k v) (room : a ≤ g) (pos : 0 < a)
    (up : K ≤ h) (before : u ≤ k) (test : verifyRow t g a h m len u = true) :
    2 ≤ a ∧ k+1 ≤ m := by
  induction len generalizing u with
  | zero =>
    rw [verifyRow] at test
    exact False.elim (pay.unsettled room up before (of_decide_eq_true test))
  | succ len ih =>
    rw [verifyRow,decide_eq_false (pay.unsettled room up before),Bool.false_or] at test
    obtain ⟨action,next⟩ := Bool.and_eq_true_iff.mp test
    by_cases now : u = k
    · subst u
      rcases of_decide_eq_true action with ok|ok
      · exact ok
      apply False.elim
      apply pay.earlier
      refine ⟨min 6 (g-a+1),by omega,by omega,?_⟩
      have le := pay.lines
      unfold buys earned at ok
      omega
    exact ih (by omega) next

def limitsEight : Nat → Nat
  | 1 => 11
  | 2 => 9
  | 3 => 1
  | _ => 0

def verifyCount (t maxSteps : Nat) (bound : Nat → Nat) (g : Nat) :=
  (List.range g).all fun u =>
    verifyRow t g (g-u) (bound u) (bound (u+1)) maxSteps 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem eight_table : (List.range 12).all (verifyCount 4 22 limitsEight) := by decide +kernel

theorem Walk.checked {bound : Nat → Nat} {steps : Nat}
    (walk : Walk t g a K) (room : a ≤ g) (up : K ≤ bound (g-a))
    (table : verifyCount t steps bound g) : a = 0 := by
  induction a generalizing K with
  | zero => rfl
  | succ a ih =>
    obtain ⟨k,v,pay,earlier⟩ := walk
    have row := List.all_eq_true.mp table (g-(a+1)) (List.mem_range.mpr (by omega))
    rw [show g-(g-(a+1)) = a+1 by omega,show g-(a+1)+1 = g-a by omega] at row
    obtain ⟨many,le⟩ := pay.row room (by omega) up (Nat.zero_le _) row
    have := ih earlier (by omega) le
    omega

theorem Walk.impossible {bound : Nat → Nat} {steps : Nat}
    (walk : Walk t g a 0) (room : a ≤ g)
    (table : verifyCount t steps bound g)
    (last : buys t g (min 6 g) 0 0) : False := by
  have zero := walk.checked room (Nat.zero_le _) table
  subst a
  rw [Walk] at walk
  exact walk.1 ⟨min 6 g,by omega,by omega,last⟩

theorem no_walk_eight (walk : Walk 4 g a 0) (room : a ≤ g) (size : g ≤ 11) : False := by
  have mem := List.mem_range.mpr (show g < 12 by omega)
  have last : (List.range 12).all (fun n => decide (buys 4 n (min 6 n) 0 0)) := by decide +kernel
  exact walk.impossible room (List.all_eq_true.mp eight_table g mem)
    (of_decide_eq_true (List.all_eq_true.mp last g mem))

end Hanoi.Replay.Switch
