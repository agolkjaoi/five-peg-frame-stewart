import HanoiReplayFinite

/-! Changing the weight of a replay by playing a subword of that replay.
The score inequalities here are on actual words, not cardinality caps. -/
namespace Hanoi.Replay
open Essential

theorem Score.descend {p μ L D A : Nat} {W : Word p}
    (high : Score (2*μ) W L D)
    (free : ∀ {n : Nat} {X : Word p}, Plays n X → Score μ X (2*μ*n) A) :
    Score μ W L (D+A) := by
  obtain ⟨n,X,x,inc,bound⟩ := high
  obtain ⟨j,Y,y,sub,cost⟩ := free x
  exact ⟨j,Y,y,sub.trans inc,by omega⟩

namespace General
variable {i t n : Nat} {W : Word (i+3)}

theorem word_free (prev : ∀ j, j ≤ t → Price i j) (active : Plays n W) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (A i t) :=
  Support.free (line i t (fun j hj => prev j (by omega))) (by omega) (prev t (by omega)) active

/-- The slope normally obtained at weight 2μ is already available at
weight μ, with an extra copy of the lower free constant. -/
theorem higher_line (prev : ∀ j, j ≤ t+1 → Price i j) (active : Plays n W) :
    Score (2^(t+1)) W (4*2^(t+1)*n) (A i (t+1)+A i t) := by
  have h := word_free prev active
  rw [show 2^(t+1+1) = 2*2^(t+1) by rw [Nat.pow_succ, Nat.mul_comm],
      ← Nat.mul_assoc 2 2,show 2*2=4 by decide] at h
  exact h.descend (fun p => word_free (fun j hj => prev j (by omega)) p)

theorem higher_four (t : Nat) {W : Word 4} (active : Plays n W) :
    Score (2^(t+1)) W (4*2^(t+1)*n) (A 1 (t+1)+A 1 t) :=
  higher_line (fun j _ => four j) active

theorem higher_five (t : Nat) {W : Word 5} (active : Plays n W) :
    Score (2^(t+1)) W (4*2^(t+1)*n) (A 2 (t+1)+A 2 t) :=
  higher_line (fun j _ => five j) active

/-- The two tests for the four-peg suffix are incompatible when too
many members of the frozen group are still live at the first cut.
Here d counts all active suffix disks, x the extra ones, b the late ones. -/
theorem late_bound {μ d r b x s T l K : Nat}
    (price : K+1+2*μ = 2*μ*l)
    (whole : μ*(T+r+2*x+b)+s < μ*d+2*K)
    (high : 2*μ*d+μ*(r+2*x)+s < 2*μ*(T+l+1)+2*K) :
    2*b+3*r+6*x+10 < 14*l := by
  apply Nat.lt_of_mul_lt_mul_left (a := μ)
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm μ 2,
    Nat.mul_left_comm μ 3, Nat.mul_left_comm μ 6, Nat.mul_left_comm μ 14,
    Nat.mul_comm μ 10] at *
  omega

/-- Cost of erasing r-h left copies, with a replacement tower of size
k+r-h. The prefix of that tower and the replay of all low disks are
both counted. Each erased left copy loses the full 2μ. -/
theorem replacement_budget {μ k r h m C E L W : Nat}
    (height : k+r = m+h) (keep : h ≤ r)
    (tower : μ*m ≤ E+C)
    (track : W+E ≤ L+μ*h) :
    2*μ*(k+(r-h))+W ≤ μ*(k+r)+L+C := by
  have eq := congrArg (fun i => μ*i) height
  have sub := Nat.mul_sub μ r h
  have bound := Nat.mul_le_mul_left μ keep
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  omega

/-- The tower size used for the price and the number of left copies
retained are independent. D is the surplus after the evacuation. -/
theorem flexible_budget {μ k g h j m C E D W : Nat}
    (height : k+g = m+h) (keep : j ≤ g)
    (tower : μ*m ≤ E+C)
    (track : W+μ*h ≤ D+2*μ*j) :
    2*μ*(k+(g-j))+W ≤ μ*(k+g)+E+D+C := by
  have eq := congrArg (fun i => μ*i) height
  have sub := Nat.mul_sub μ g j
  have bound := Nat.mul_le_mul_left μ keep
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  omega

/-- For a complete cover, choose h disks outside at the start.
Among them q end on the private peg, w others move once, and the
disks outside at the end include q additional active disks. -/
theorem interval_budget {h q w y L : Nat}
    (split : h = q+w+y) (pairs : w ≤ 4)
    (count : 2*q+w+2*y ≤ L) :
    max h (2*h-4) ≤ L := by omega

/-- Four times the permitted ratio between the loss and μ.
The finite list only records candidate tower sizes, not input paths. -/
def multiplier : Nat → Nat
  | 1 | 2 | 3 | 4 => 4
  | 5 | 6 | 7 | 8 | 9 | 10 => 6
  | 11 => 5
  | 12 => 3
  | 13 => 1
  | _ => 0

def smallCost : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | 5 => 13
  | 6 => 17
  | 7 => 25
  | _ => 0

/-- For any actual surplus, at least one integral tower size works.
R includes the three transfers for initial gathering and final parking. -/
theorem choose_stack {h R μ D M : Nat} (pos : 0 < h) (small : h ≤ 13)
    (events : max h (2*h-4)*R ≤ D+M) (fit : 4*M ≤ multiplier h * μ) :
    ∃ j, j ≤ h ∧ j ≤ 7 ∧ smallCost j * R + h * μ ≤ D + 2*j*μ := by
  have cases : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨
      h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 := by omega
  rcases cases with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> subst h
  · change 1*R ≤ D+M at events
    change 4*M ≤ 4*μ at fit
    by_cases cheap : 1*R+1*μ ≤ D+2*μ
    · exact ⟨1, by decide, by decide, cheap⟩
    omega
  · change 2*R ≤ D+M at events
    change 4*M ≤ 4*μ at fit
    by_cases cheap : 1*R+2*μ ≤ D+2*μ
    · exact ⟨1, by decide, by decide, cheap⟩
    refine ⟨2, by decide, by decide, ?_⟩
    change 3*R+2*μ ≤ D+4*μ
    omega
  · change 3*R ≤ D+M at events
    change 4*M ≤ 4*μ at fit
    by_cases cheap : 3*R+3*μ ≤ D+4*μ
    · exact ⟨2, by decide, by decide, cheap⟩
    omega
  · change 4*R ≤ D+M at events
    change 4*M ≤ 4*μ at fit
    by_cases cheap : 3*R+4*μ ≤ D+4*μ
    · exact ⟨2, by decide, by decide, cheap⟩
    refine ⟨3, by decide, by decide, ?_⟩
    change 5*R+4*μ ≤ D+6*μ
    omega
  · change 6*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 5*R+5*μ ≤ D+6*μ
    · exact ⟨3, by decide, by decide, cheap⟩
    refine ⟨4, by decide, by decide, ?_⟩
    change 9*R+5*μ ≤ D+8*μ
    omega
  · change 8*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 5*R+6*μ ≤ D+6*μ
    · exact ⟨3, by decide, by decide, cheap⟩
    refine ⟨4, by decide, by decide, ?_⟩
    change 9*R+6*μ ≤ D+8*μ
    omega
  · change 10*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 9*R+7*μ ≤ D+8*μ
    · exact ⟨4, by decide, by decide, cheap⟩
    refine ⟨5, by decide, by decide, ?_⟩
    change 13*R+7*μ ≤ D+10*μ
    omega
  · change 12*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 9*R+8*μ ≤ D+8*μ
    · exact ⟨4, by decide, by decide, cheap⟩
    refine ⟨5, by decide, by decide, ?_⟩
    change 13*R+8*μ ≤ D+10*μ
    omega
  · change 14*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 13*R+9*μ ≤ D+10*μ
    · exact ⟨5, by decide, by decide, cheap⟩
    refine ⟨6, by decide, by decide, ?_⟩
    change 17*R+9*μ ≤ D+12*μ
    omega
  · change 16*R ≤ D+M at events
    change 4*M ≤ 6*μ at fit
    by_cases cheap : 13*R+10*μ ≤ D+10*μ
    · exact ⟨5, by decide, by decide, cheap⟩
    refine ⟨6, by decide, by decide, ?_⟩
    change 17*R+10*μ ≤ D+12*μ
    omega
  · change 18*R ≤ D+M at events
    change 4*M ≤ 5*μ at fit
    by_cases cheap : 17*R+11*μ ≤ D+12*μ
    · exact ⟨6, by decide, by decide, cheap⟩
    refine ⟨7, by decide, by decide, ?_⟩
    change 25*R+11*μ ≤ D+14*μ
    omega
  · change 20*R ≤ D+M at events
    change 4*M ≤ 3*μ at fit
    by_cases cheap : 17*R+12*μ ≤ D+12*μ
    · exact ⟨6, by decide, by decide, cheap⟩
    refine ⟨7, by decide, by decide, ?_⟩
    change 25*R+12*μ ≤ D+14*μ
    omega
  · change 22*R ≤ D+M at events
    change 4*M ≤ 1*μ at fit
    by_cases cheap : 17*R+13*μ ≤ D+12*μ
    · exact ⟨6, by decide, by decide, cheap⟩
    refine ⟨7, by decide, by decide, ?_⟩
    change 25*R+13*μ ≤ D+14*μ
    omega


theorem stack_plan {n : Nat} (le : n ≤ 7) : FourSplitPlan n (smallCost n) := by
  have z := FourSplitPlan.empty
  have a : FourSplitPlan 1 1 := .split 0 z
  have b : FourSplitPlan 2 3 := .split 1 z
  have c : FourSplitPlan 3 5 := .split 1 a
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z
  · exact a
  · exact b
  · exact c
  · exact FourSplitPlan.split 2 a
  · exact FourSplitPlan.split 2 b
  · exact FourSplitPlan.split 2 c
  · exact FourSplitPlan.split 3 c

theorem choose_plan {h R μ D M : Nat} (pos : 0 < h) (small : h ≤ 13)
    (events : max h (2*h-4)*R ≤ D+M) (fit : 4*M ≤ multiplier h * μ) :
    ∃ j f, j ≤ h ∧ FourSplitPlan j f ∧ f*R + μ*h ≤ D + 2*μ*j := by
  obtain ⟨j,le,b,paid⟩ := choose_stack pos small events fit
  rw [Nat.mul_comm h μ, Nat.mul_assoc 2 j, Nat.mul_comm j μ, ← Nat.mul_assoc] at paid
  exact ⟨j,smallCost j,le,stack_plan b,paid⟩

end General
end Hanoi.Replay
