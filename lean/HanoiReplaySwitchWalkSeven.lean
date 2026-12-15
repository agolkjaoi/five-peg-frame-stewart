import HanoiReplaySwitchWalk

/-! At weight 16, a walk involving up to ten shares cannot pass
all the tests. The arithmetic uses only the two packet sizes nearest
the available number of free disks, capped at six. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {k K t a g u v x : Nat}

/-- Apply the inverse of the minimum increase for weight sixteen. -/
def retreat : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => (15 * retreat k x)/16

theorem rise_retreat {y : Nat} (h : rise 3 k x ≤ y) : x ≤ retreat k y := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [rise] at h
    have le := ih h
    rw [retreat]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    change x + ((x-1)/15+1) ≤ _ at le
    omega

def nextLimit : Nat → Nat
  | 1 => 6
  | 2 => 2
  | _ => 0

def chargeAtSeven (g j N : Nat) := 16*g + (N+2)*limit j
def fundsAtSeven (g j v : Nat) := 32*j + (g-j) + v

def checkStep (a u K k : Nat) : Bool :=
  let g := a+u
  let v := 17*a-retreat k (8*a)
  let w := v+additional g a K k
  let j := min 6 u
  let i := min 6 (u+1)
  decide ((2 ≤ a ∧ k+1 ≤ nextLimit (u+1)) ∨
    448 < 2*(w+16*g+3)+(k+1) ∨
    chargeAtSeven g j K ≤ fundsAtSeven g j v ∨
    chargeAtSeven g i (k+1) ≤ fundsAtSeven g i w)

def checkCount (a u K : Nat) : Bool :=
  let g := a+u
  let j := min 6 u
  decide (chargeAtSeven g j K ≤ fundsAtSeven g j (16*a)) &&
    (List.range (7*a)).all (checkStep a u K)

def checkSeven (g : Nat) : Bool :=
  (List.range g).all fun u =>
    checkCount (g-u) u 0 && checkCount (g-u) u (nextLimit u)

set_option maxHeartbeats 0 in
theorem seven_walk_table : (List.range 11).all checkSeven := by decide +kernel

theorem Payment.seven (pay : Payment 3 g a K k v)
    (pos : 0 < a) (room : a ≤ g) (size : g ≤ 10) (small : K ≤ nextLimit (g-a)) :
    2 ≤ a ∧ k+1 ≤ nextLimit (g-a+1) := by
  let u := g-a
  let b := if K=0 then 0 else nextLimit u
  have up : K ≤ b := by unfold b u; split <;> omega
  have same : additional g a b k = additional g a K k := by
    unfold additional b
    split
    · rename_i e; simp [e]
    rename_i no
    have ne : nextLimit u ≠ 0 := by unfold u; omega
    simp [ne,no]
  have tests : checkCount a u b = true := by
    have test := List.all_eq_true.mp seven_walk_table g (List.mem_range.mpr (by omega))
    have h := List.all_eq_true.mp test u (List.mem_range.mpr (by unfold u; omega))
    obtain ⟨zero,max⟩ := Bool.and_eq_true_iff.mp h
    rw [show g-u=a by unfold u; omega] at zero max
    unfold b
    split <;> assumption
  have add : a+u=g := by unfold u; omega
  rw [checkCount,add] at tests
  obtain ⟨sat,rows⟩ := Bool.and_eq_true_iff.mp tests
  have enough := of_decide_eq_true sat
  let j := min 6 u
  let i := min 6 (u+1)
  have late : fundsAtSeven g j v < chargeAtSeven g j b := by
    apply Nat.lt_of_not_ge
    intro h
    apply pay.latest
    refine ⟨j,by unfold j; omega,by unfold j; omega,?_⟩
    have le := Nat.mul_le_mul_right (limit j) (Nat.add_le_add_right up 2)
    unfold fundsAtSeven chargeAtSeven at h
    simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul]
    omega
  have early : fundsAtSeven g i (v+additional g a K k) < chargeAtSeven g i (k+1) := by
    apply Nat.lt_of_not_ge
    intro h
    exact pay.earlier ⟨i,by unfold i; omega,by unfold i; omega,h⟩
  have under : v < 16*a := by
    change chargeAtSeven g j b ≤ fundsAtSeven g j (16*a) at enough
    unfold fundsAtSeven at enough late
    omega
  have limit := pay.below under
  change rise 3 k (a+(16*a-v)) ≤ 8*a at limit
  have lin := rise_linear 3 k (a+(16*a-v))
  have upper := rise_retreat limit
  have row := List.all_eq_true.mp rows k (List.mem_range.mpr (by omega))
  rw [checkStep,add] at row
  have options := of_decide_eq_true row
  let p := 17*a - retreat k (8*a)
  have paid : p ≤ v := by unfold p; omega
  change (2 ≤ a ∧ k+1 ≤ nextLimit (u+1)) ∨
    448 < 2*(p+additional g a b k+16*g+3)+(k+1) ∨
    chargeAtSeven g j b ≤ fundsAtSeven g j p ∨
    chargeAtSeven g i (k+1) ≤ fundsAtSeven g i (p+additional g a b k) at options
  have right := pay.right
  rw [same] at options
  unfold fundsAtSeven at early late options
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at right
  change 2 ≤ a ∧ k+1 ≤ nextLimit (u+1)
  omega

theorem Walk.seven (walk : Walk 3 g a K) (room : a ≤ g) (size : g ≤ 10)
    (small : K ≤ nextLimit (g-a)) : a = 0 := by
  induction a generalizing K with
  | zero => rfl
  | succ a ih =>
    obtain ⟨k,v,pay,earlier⟩ := walk
    have step := pay.seven (by omega) room size small
    have same : g-(a+1)+1 = g-a := by omega
    rw [same] at step
    have := ih earlier (by omega) step.2
    omega

theorem no_walk_seven (walk : Walk 3 g a 0) (room : a ≤ g) (size : g ≤ 10) : False := by
  have zero := walk.seven room size (Nat.zero_le _)
  subst a
  rw [Walk] at walk
  apply walk.1
  by_cases six : 6 ≤ g
  · exact ⟨6,by decide,by omega,by simp [limit]; omega⟩
  by_cases three : 3 ≤ g
  · exact ⟨3,by decide,by omega,by simp [limit]; omega⟩
  by_cases one : g = 1
  · exact ⟨1,by decide,by omega,by simp [limit]; omega⟩
  by_cases two : g = 2
  · exact ⟨2,by decide,by omega,by simp [limit]; omega⟩
  exact ⟨0,by decide,by omega,by simp [limit]; omega⟩

theorem Located.seven_small {n r : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 3 c left xs)
    (rg : Range 3 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 3 <
      2^(3+1)*count (Low xs r) + towerChargeAt 1 3)
    (small : count (Shares c xs P r) ≤ 10) :
    CanClear 0 3 c xs left (pre++mid) r P Q B := by
  apply Classical.byContradiction
  intro fail
  have lower := rg.lower
  simp [Propagation.start] at lower
  have miss := loc.few_after o short (by decide) tight
  obtain ⟨y,z,hor⟩ := horizon miss
  have walk := (hor.landing xs).walk loc o short (by decide) (by omega) miss tight fail
  exact no_walk_seven walk (count_subset (fun _ h => h.1)) small

end Hanoi.Replay.Switch
