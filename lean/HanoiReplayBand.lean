import HanoiReplayResidue
import HanoiParkingExtension

/-! Finite tests at the same slope index on all smaller peg counts.
The price reduction trades a wider size window for one fewer index.
Same-size clipping then recovers one additional tower cell. -/
namespace Hanoi.Replay.General
open Essential Propagation

variable {i t a b m u v z : Nat}

def Band (i t m a b u v : Nat) : Prop :=
  let μ := 2^(t+1)
  choices μ (A i t) a u + choices μ (A i t) b v + charge (i+1) t < 2*μ*m ∧
  2*μ*a ≤ u + K i (t+1) ∧ 2*μ*b ≤ v + K i (t+1)

private theorem arm_bound {s n w k : Nat} (pos : 0 < s)
    (lo : s*n ≤ w+k) (hi : w ≤ (s-1)*n) : n ≤ k := by
  rw [Nat.sub_mul, Nat.one_mul] at hi
  have le : n ≤ s*n := by simpa using Nat.mul_le_mul_right n pos
  omega

theorem Band.bounds {p : Nat} {xs ys : List (Move m p)}
    (h : Band i t m (count (Visits xs)) (count (Visits ys)) xs.length ys.length)
    (cover : ∀ d, Visits xs d ∨ Visits ys d) (thin : Light (2^(t+1)) xs ys) :
    count (Visits xs) ≤ K i (t+1) ∧ count (Visits ys) ≤ K i (t+1) ∧
    m + count (fun j => Visits xs j ∧ Visits ys j) ≤ 2*K i (t+1) := by
  have pos : 0 < 2*2^(t+1) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have l := arm_bound pos h.2.1 thin.arm.1
  have r := arm_bound pos h.2.2 thin.arm.2
  rw [← count_union cover]
  omega

theorem Band.shared (h : Band (i+1) t m a b u v) (cover : a+b=m+z) :
    2*2^(t+1)*z < K i (t+1) := by
  have eq := congrArg (fun x => 2*2^(t+1)*x) cover
  simp only [Nat.mul_add] at eq
  have high := overlap_constant i t
  unfold Band choices at h
  dsimp only at h
  rw [show i+1+1=i+2 by omega] at h
  omega

private theorem band_arm (prev : ∀ j, j ≤ t → Price i j)
    {P : Fin (i+4)} {W : Word (i+4)} (play : Plays a W) (off : Avoids P W) :
    Score (2^(t+1)) W (choices (2^(t+1)) (A i t) a W.length) 0 ∧
    2*2^(t+1)*a ≤ W.length + K i (t+1) := by
  constructor
  · apply choices_score play
    exact Support.freeOff (k := i+2) (line i t (fun j hj => prev j (by omega)))
      (by omega) (prev t (by omega)) play off
  obtain ⟨Z,act,rfl⟩ := play.shrink off
  have h := Support.play (line i (t+1) (fun j hj => prev j (by omega))) act
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  rw [List.length_map]
  exact h

def BandCases (h t : Nat) : Prop :=
  ∀ {m} (c : Board m (h+6)) (xs ys : List (Move m (h+6))) (P Q : Fin (h+6)),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ d, Visits xs d ∨ Visits ys d) → Light (2^(t+1)) xs ys →
    Band (h+2) t m (count (Visits xs)) (count (Visits ys)) xs.length ys.length →
    2 ≤ count (fun d => Visits xs d ∧ Visits ys d) →
    Obstructed t c xs ys P Q →
    Paid (2^(t+1)) (charge (h+3) t) m (word c xs) (word c ys)

theorem band_price {h : Nat} (prev : ∀ j, j ≤ t → Price (h+2) j)
    (claim : BandCases h t) : Price (h+3) t := by
  apply price_of_light
  intro m c xs ys P Q ne lx ly ox oy cover thin
  obtain ⟨l,hl⟩ := band_arm prev (active c xs lx) ox
  obtain ⟨r,hr⟩ := band_arm prev (active c ys ly) oy
  simp only [length_word] at l r hl hr
  by_cases few : count (fun d => Visits xs d ∧ Visits ys d) ≤ 1
  · exact at_most_one (i := h+1) prev ne lx ly ox oy cover few
  apply Classical.byContradiction
  intro miss
  have obs := obstructed (i := h+1) prev ne lx ly ox oy miss
  apply miss
  apply claim c xs ys P Q ne lx ly ox oy cover thin _ (by omega) obs
  refine ⟨?_,hl,hr⟩
  exact Nat.lt_of_not_ge (fun pay => miss (pair_of_scores l r (by rw [show h+2+1=h+3 by omega] at pay; omega)))

theorem band_prices (r k : Nat)
    (tests : ∀ h j, h < r → j < k → BandCases h j) :
    ∀ j, j < k → Price (r+2) j := by
  induction r with
  | zero => exact fun j _ => five j
  | succ r ih =>
    intro j hj
    have lo := ih (fun h s hh hs => tests h s (by omega) hs)
    intro m
    exact band_price (fun s hs => lo s (by omega)) (tests r j (by omega) hj)

theorem band_tower (r k e : Nat) (room : e ≤ width (r+2) (k+3))
    (tests : ∀ h j, h < r → j < k → BandCases h j) :
    distance (r+2) (start (r+2) (k+3)+e) = cost (r+2) (k+3) e := by
  obtain ⟨f,_,eq,lo⟩ := essential (r+2) k e room (band_prices r k tests)
  exact same_cell _ _ _ f room lo (by omega)

theorem band_failure (r k e : Nat) (room : e ≤ width (r+2) (k+3))
    (fail : distance (r+2) (start (r+2) (k+3)+e) ≠ cost (r+2) (k+3) e) :
    ∃ h j, h < r ∧ j < k ∧ ¬BandCases h j := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply band_tower _ _ _ room
  intro h j hp hj
  apply Classical.byContradiction
  exact fun miss => no ⟨h,j,hp,hj,miss⟩

/-- The first price can also be bypassed altogether with the external
five-peg cap. SixSecond is still a hypothesis. -/
theorem six_second_only (cap : SlotCapacity.FiveCap) (second : SixSecond)
    (e : Nat) (room : e ≤ 56) :
    EssentialLowerBound (70+e) 6 (195+8*e) ∧ distance 3 (70+e) = 769+32*e := by
  have old : Support 6 4 85 := by
    intro n c xs leg all
    have low := EssentialShadows.line_of_weight (a := 4) (K := 85)
      (EssentialShadows.fourth_weight_of_cap 1 cap) n c xs leg all
    omega
  have low : EssentialLowerBound (70+e) 6 (195+8*e) := by
    intro c xs leg all
    have p : PairPrice 6 4 194 := by
      have d : charge 3 1 = 194 := by simp [charge,K,threeDeficit,IntervalBound.tri]
      rw [← d]
      intro m
      exact second_price second
    have h := old.double (by decide) p c xs leg all
    omega
  have eq := same_cell 3 5 e (195+8*e) (by simpa [width] using room)
    (by simpa [start] using low) (by simp [cost,base]; omega)
  exact ⟨low,by simpa [start,cost,base] using eq⟩

end Hanoi.Replay.General
