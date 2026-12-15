import HanoiReplaySwitchMissed

/-! Size and work constraints on the low group. We compare the two
strict estimates on the *same* full prefix with adjacent tower slopes. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation

theorem tower_step (i t : Nat) :
    towerChargeAt i (t+1) = towerChargeAt i t + 2^(t+1)*start i (t+4) := by
  rw [towerChargeAt,towerChargeAt,step,← free_constant,General.A]
  omega

theorem gap_step (t : Nat) :
    towerChargeAt 2 (t+1) + towerChargeAt 1 t =
      towerChargeAt 2 t + towerChargeAt 1 (t+1) + 2^(t+1)*start 2 (t+3) := by
  have h : start 2 (t+4) = start 2 (t+3) + start 1 (t+4) := by
    rw [show t+4=t+3+1 by omega,start]
  rw [tower_step,tower_step 1,h,Nat.mul_add]
  omega

/-- k is the ordinary tower size, g counts only the low shares, and
L includes every low move strictly before the switch. -/
structure Range (t k g L : Nat) : Prop where
  positive : 1 ≤ g
  shares : g+1 ≤ 2*(t+4)
  lower : start 2 (t+2) < k + 2*(t+4)
  upper : k < start 2 (t+3) + (t+4)
  total : k+g < start 2 (t+3) + 2*(t+4)
  work : L + towerChargeAt 2 t + 1 < 2^(t+1)*k + towerChargeAt 1 t + 2^(t+1)*(t+4)
  empty : L + towerChargeAt 2 t < 2^(t+1)*(k+g) + towerChargeAt 1 t
  joint : L + 2^(t+1)*g + towerChargeAt 2 t + 2 <
    2^(t+1)*k + towerChargeAt 1 t + 2*2^(t+1)*(t+4)

/-- For each slope the gap between the charges is the intercept
of the corresponding tower line on five pegs. -/
theorem size_range {t k g L : Nat} (pos : 1 ≤ t) (live : 1 ≤ g)
    (tower : ∀ j, 1 ≤ j → 2^(j+1)*k + towerChargeAt 1 j ≤ L + towerChargeAt 2 j)
    (tight : L + towerChargeAt 2 t < 2^(t+1)*(k+g) + towerChargeAt 1 t)
    (right : L + 2^(t+1)*g + towerChargeAt 2 t + 2 <
      2^(t+1)*k + towerChargeAt 1 t + 2*2^(t+1)*(t+4)) :
    Range t k g L := by
  have curr := tower t pos
  have next := tower (t+1) (by omega)
  have add := gap_step t
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc] at next
  rw [Nat.mul_add] at tight
  rw [Nat.mul_assoc 2 _ (t+4)] at right
  have work : L + towerChargeAt 2 t + 1 <
      2^(t+1)*k + towerChargeAt 1 t + 2^(t+1)*(t+4) := by omega
  refine ⟨live,?_,?_,?_,?_,work,by rw [Nat.mul_add]; exact tight,by rw [Nat.mul_assoc 2 _ (t+4)]; exact right⟩
  · apply Nat.lt_of_not_ge
    intro bad
    have h := Nat.mul_le_mul_left (2^(t+1)) bad
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at h
    omega
  · cases t with
    | zero => omega
    | succ t =>
      by_cases small : t = 0
      · subst t
        simp [level_five_constants.2.2,start] at work ⊢
        omega
      have prev := tower t (by omega)
      have dif := gap_step t
      rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_assoc] at work
      apply Nat.lt_of_not_ge
      intro bad
      have h := Nat.mul_le_mul_left (2^(t+1)) bad
      rw [Nat.mul_add,← Nat.mul_assoc _ 2,Nat.mul_comm _ 2,Nat.mul_assoc] at h
      change _ ≤ 2^(t+1)*start 2 (t+3) at h
      omega
  · apply Nat.lt_of_not_ge
    intro bad
    have h := Nat.mul_le_mul_left (2^(t+1)) bad
    rw [Nat.mul_add] at h
    omega
  · apply Nat.lt_of_not_ge
    intro bad
    have h := Nat.mul_le_mul_left (2^(t+1)) bad
    rw [Nat.mul_add,Nat.mul_add _ k g,← Nat.mul_assoc _ 2,Nat.mul_comm _ 2,Nat.mul_assoc] at h
    omega

variable {n t k g L r : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}

theorem Located.range (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs) (pos : 1 ≤ t)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t) :
    Range t (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)) := by
  have g := loc.share_allowance pos tight
  rw [loc.group_size] at tight
  apply size_range pos _ _ tight (loc.right_budget o short)
  · by_cases zero : count (Shares c xs P r) = 0
    · rw [zero,Nat.mul_zero] at g; omega
    omega
  · intro j hj
    have line := loc.ordinary_line (i := 1) hj (fun a _ => five a)
    have le := work_mono (A := Ordinary c xs P b) (C := fun i => i.val < r)
      loc.ordinary pre
    rw [show 1+1=2 by decide] at line
    rw [work_append]
    omega

theorem Range.level_five (h : Range 1 k g L) :
    2 ≤ k ∧ k ≤ 24 ∧ 1 ≤ g ∧ g ≤ 9 ∧ k+g ≤ 29 ∧ L ≤ 88 ∧ L+4*g ≤ 4*k+12 := by
  obtain ⟨a,b,_,d,e,f,h₁,h₂⟩ := h
  simp [start,level_five_constants.2.2] at *
  omega

theorem Range.level_six (h : Range 2 k g L) :
    9 ≤ k ∧ k ≤ 40 ∧ 1 ≤ g ∧ g ≤ 11 ∧ k+g ≤ 46 := by
  obtain ⟨a,b,c,d,e,_,_,_⟩ := h
  simp [start] at *
  omega

/-- Only the indicated range of disk counts and low work can remain.
The second scan has zero completions. The tower size is unrestricted. -/
def BoundedSchedules (t : Nat) : Prop :=
  ∀ {n} (c : Board n 6) (left xs : List (Move n 6)) (P Q : Fin 6)
    (f b : Fin n) (pre mid post : List (Move n 6)) (r : Nat) (B : Fin 6) (u : Nat),
    Oriented c left xs P Q f → Obstructed t c left xs P Q →
    ShortRight 0 t c left xs → Located c xs P Q f b pre mid post r B →
    work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t →
    ScanTests t c left xs P Q r pre mid u 0 →
    Range t (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)) →
    CanClear 0 t c xs left (pre++mid) r P Q B

theorem remaining_of_bounded (pos : 1 ≤ t) (s : BoundedSchedules t) : RemainingSchedules t := by
  intro n c left xs P Q f b pre mid post r B u v o obs short loc tight tests
  have zero := tests.after.zero_of_missed (loc.few_after o short pos tight)
  subst v
  exact s _ _ _ _ _ _ _ _ _ _ _ _ _ o obs short loc tight tests (loc.range o short pos tight)

end Hanoi.Replay.Switch
