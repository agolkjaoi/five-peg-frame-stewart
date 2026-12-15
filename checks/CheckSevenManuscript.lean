import HanoiClearPairs
import HanoiReplayTailSupport

/-! Conditional audit of the seven-peg manuscript of 2026-12-15.
The manuscript's v = 2^(t+1) corresponds to General.Price 4 t.
The tower and large essential-path conclusions take the two-arm
inequalities and FiveTest as explicit hypotheses. -/
namespace Hanoi.Replay.SevenManuscript
open Essential Propagation General ClearPairs

/-- Existence of a replay reaching a signed gain. This avoids having to
construct the maximum in the manuscript's definition of J. -/
def Gain {p : Nat} (v : Nat) (T : Word p) (a : Int) : Prop :=
  ∃ j, ∃ V : Word p, Plays j V ∧ V.Sublist T ∧ a + V.length ≤ (v : Int)*j

/- An obstruction to substituting the projected replay value for J*.
The larger disk moves once, at the second letter. The smaller disk
starts at 0, first moves at step 1 and finishes at step 4. -/
namespace Example
def startBoard : Board 2 3 := fun i => if i = 0 then 0 else 2
def moves : List (Move 2 3) := [(0,1),(1,0),(0,2),(0,0)]
def original : Word 3 := [(0,1),(0,2),(1,2),(0,2)]
def projected : Word 3 := [(0,1),(1,2),(0,2)]

theorem path :
    LegalPath startBoard moves ∧ word startBoard moves = original ∧
    word startBoard (moves.filter (fun m => m.1 == 0)) = projected := by
  refine ⟨?_,rfl,rfl⟩
  unfold moves
  simp only [LegalPath,Legal,startBoard,place]
  decide

private theorem triangle : Plays 3 projected := by
  refine ⟨fun i => if i = 1 then 0 else 2, [(1,1),(0,1),(2,0)],?_,?_,rfl⟩
  · simp only [LegalPath,Legal,place]
    decide
  · intro i
    simp [Visits]
    omega

private theorem bound {W : Word 3} (short : W.length ≤ 4) {a : Int}
    {v : Nat} (hv : 1 ≤ v) (h : Gain v W a) : a ≤ 3*(v : Int)-3 := by
  obtain ⟨j,V,play,sub,pay⟩ := h
  have size := play.size
  have len := sub.length_le
  have seed3 : Support 3 2 3 := by
    intro n c xs leg all
    have h := line 0 0 (by intros; omega) c xs leg all
    rw [seed] at h
    exact h
  have small := seed3.play play
  have mult := Int.mul_le_mul_of_nonneg_left (show (j : Int) ≤ 3 by omega)
    (show 0 ≤ (v : Int)-1 by omega)
  rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.mul_comm (v : Int) 3] at mult
  omega

/-- The loss is the full one-move gain v-1 at every weight v ≥ 1. -/
theorem both_maxima (v : Nat) (hv : 1 ≤ v) :
    ∀ W : Word 3, W = original ∨ W = projected →
      Gain v W (3*(v : Int)-3) ∧ ∀ a, Gain v W a → a ≤ 3*(v : Int)-3 := by
  intro W w
  have inc : projected.Sublist W := by
    rcases w with rfl|rfl
    · exact .cons₂ _ (.cons _ (.refl _))
    · exact .refl _
  have short : W.length ≤ 4 := by rcases w with rfl|rfl <;> decide
  refine ⟨⟨3,projected,triangle,inc,?_⟩,fun _ h => bound short hv h⟩
  simp [projected,Int.mul_comm]

/-- Both replay maxima equal 9, so the correction 9 - 4 + 1 is
strictly smaller than the projected maximum. -/
theorem strict :
    Gain 4 original 9 ∧ (∀ a, Gain 4 original a → a-4+1 ≤ 6) ∧
    Gain 4 projected 9 ∧ (∀ a, Gain 4 projected a → a ≤ 9) := by
  obtain ⟨l,bl⟩ := both_maxima 4 (by decide) original (.inl rfl)
  obtain ⟨r,br⟩ := both_maxima 4 (by decide) projected (.inr rfl)
  refine ⟨l,?_,r,br⟩
  intro a h
  have := bl a h
  omega
end Example

/-- Witness form of chain10 (6). On the recorded part of the body all
g omitted and r real low disks move. Upper moves project to Y_R. The
number of low letters is at most L_R + ell_G. The cut producing such a
record is a separate obligation. -/
theorem recorded_replay {p v g r m LR ell : Nat} {T : Word p} {a : Int}
    (c : Board ((g+r)+m) p) (xs : List (Move ((g+r)+m) p))
    (leg : LegalPath c xs) (seen : GrosuCut.Covers (g+r) xs)
    (inside : (word c xs).Sublist T)
    (budget : xs.length ≤ (high (g+r) c xs).length + LR + ell)
    (upper : Gain v (high (g+r) c xs) a) :
    Gain v T ((v : Int)*g - ell + v*r - LR + a) := by
  obtain ⟨j,V,play,sub,pay⟩ := upper
  obtain ⟨W,hW,inc,len⟩ := reinsert (g+r) c xs leg seen sub play
  refine ⟨_,W,hW,inc.trans inside,?_⟩
  simp only [Int.natCast_add,Int.mul_add]
  omega

/-- chain10 (5), allowing a cut with no duplicated move. The signed
correction uses the g disks' moves in the body only. The new value M'
is bounded here by D. -/
theorem cut_account {v k g L₀ L₁ ell N len len' : Nat} {E F Y D : Int}
    (saving : len' + L₀ + L₁ + ell ≤ len + 1)
    (replay : (v : Int)*(k+g) - L₁ + Y ≤ F)
    (shorter : 2*(v : Int)*N - len' - (E - v*g + ell) - Y ≤ D) :
    2*(v : Int)*(N+k+g) - len - E - F ≤ D + v*k - L₀ + 1 := by
  simp only [Int.mul_add,← Int.mul_assoc] at replay ⊢
  simp only [Int.mul_assoc] at shorter ⊢
  omega

/-- The low-weight input already used for the 126-disk result. -/
theorem seed_four (test : FiveTest) : Support 7 4 133 := by
  intro n c xs leg all
  have := seven_line test n c xs leg all
  omega

/-- Only this one instance of the new price is needed at slope eight. -/
theorem eight (test : FiveTest) (q4 : PairPrice 7 4 370) : Support 7 8 637 := by
  intro n c xs leg all
  exact Support.double (seed_four test) (by decide) q4 c xs leg all

theorem next_cell (test : FiveTest) (q4 : PairPrice 7 4 370)
    (e : Nat) (room : e ≤ 126) :
    EssentialLowerBound (126+e) 7 (371+8*e) ∧ ChangingPath (126+e) 7 (371+8*e) ∧
      distance 4 (126+e) = 1471+32*e := by
  have lower : EssentialLowerBound (126+e) 7 (371+8*e) := by
    intro c xs leg all
    have := eight test q4 c xs leg all
    omega
  have fit : e ≤ width 4 5 := by simpa [width] using room
  obtain ⟨f,path,up⟩ := essential_frame_upper 4 3 e fit
  simp only [show 3+2=5 by rfl,show 3+3=6 by rfl,
    show start 4 5 = 126 by simp [start]] at path
  have low := path.lower_le (⟨0,by decide⟩ : Fin 7) lower
  simp [cost,base] at up
  have eq : f = 371+8*e := by omega
  have dist := same_cell 4 5 e (371+8*e) fit
    (by simpa [start] using lower) (by simp [cost,base]; omega)
  exact ⟨lower,eq ▸ path,by simpa [start,cost,base] using dist⟩

theorem through_252 (test : FiveTest) (q4 : PairPrice 7 4 370) (n : Nat) (room : n ≤ 252) :
    Plan 4 n (distance 4 n) ∧ (∀ f, Plan 4 n f → distance 4 n ≤ f) ∧
      TowerLowerBound n 7 (distance 4 n) := by
  by_cases small : n ≤ 126
  · exact seven_through_126 test n small
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 126 ≤ n by omega)
  refine ⟨?_,fun f plan => (distance_spec 4 _).2 _ plan.transfer,tower_lower 4 _⟩
  rw [(next_cell test q4 e (by omega)).2.2]
  simpa [start,cost,base] using cell_plan 4 5 e (by simp [width]; omega)

/-- The five low prices after v=4 and the remaining dyadic tail.
The price for v=16 is stated with its symbolic six-peg constant. -/
structure Higher : Prop where
  q8 : PairPrice 7 8 1378
  q16 : PairPrice 7 16 (K 3 4 + 5)
  q32 : PairPrice 7 32 15298
  q64 : PairPrice 7 64 46978
  q128 : PairPrice 7 128 138498
  tail : ∀ t, 7 ≤ t → Price 4 t

private theorem from_charge {t d : Nat} (val : charge 4 t = d)
    (p : PairPrice 7 (2^(t+1)) d) : Price 4 t := by
  subst d
  exact p

set_option maxRecDepth 8192 in
theorem Higher.price (h : Higher) (t : Nat) (lo : 2 ≤ t) : Price 4 t := by
  by_cases l : 7 ≤ t
  · exact h.tail t l
  have cases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact from_charge (d := 1378) (by simp [charge,K,threeDeficit,IntervalBound.tri]) h.q8
  · exact h.q16
  · exact from_charge (d := 15298) (by simp [charge,K,threeDeficit,IntervalBound.tri]) h.q32
  · exact from_charge (d := 46978) (by simp [charge,K,threeDeficit,IntervalBound.tri]) h.q64
  · exact from_charge (d := 138498) (by simp [charge,K,threeDeficit,IntervalBound.tri]) h.q128

theorem lines (test : FiveTest) (q4 : PairPrice 7 4 370) (higher : Higher) (t : Nat) :
    Support 7 (2^(t+1)) (K 4 t) := by
  induction t with
  | zero => exact line 4 0 (by intros; omega)
  | succ t ih =>
    by_cases early : t = 0
    · subst t
      rw [show K 4 1 = 133 by simp [K,threeDeficit,IntervalBound.tri]]
      exact seed_four test
    have p : Price 4 t := by
      by_cases one : t = 1
      · subst t
        exact from_charge (d := 370) (by simp [charge,K,threeDeficit,IntervalBound.tri]) q4
      exact higher.price t (by omega)
    rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro c xs leg all
    exact ih.double (by decide) p c xs leg all

theorem tower (test : FiveTest) (q4 : PairPrice 7 4 370) (higher : Higher) (n : Nat) :
    Plan 4 n (distance 4 n) ∧ (∀ f, Plan 4 n f → distance 4 n ≤ f) ∧
      TowerLowerBound n 7 (distance 4 n) :=
  fs_of_tail_lines (i := 3) (t₀ := 0) (fun t _ => lines test q4 higher t) n

theorem essential_exact (test : FiveTest) (q4 : PairPrice 7 4 370) (higher : Higher)
    (n : Nat) (size : 6 ≤ n) :
    ∃ f, ChangingPath n 7 f ∧ 4*f = distance 4 n + 13 ∧ EssentialLowerBound n 7 f := by
  obtain ⟨t,e,rfl,fit⟩ := cell_exists 4 n (by simpa [start] using size)
  have room := Nat.le_of_lt fit
  cases t with
  | zero =>
    obtain ⟨low,path⟩ := essential_level_two 4 e room
    have val : cost 4 2 e + 13 = 4*(start 4 2+e) := by
      simp [cost,base,start]; omega
    have eq := same_cell 4 2 e _ room low (by omega)
    exact ⟨_,path,by rw [eq]; exact val.symm,low⟩
  | succ t =>
    obtain ⟨f,path,up⟩ := essential_frame_upper 4 (t+1) e room
    have lower : EssentialLowerBound (start 4 (t+3)+e) 7 ((cost 4 (t+3) e+16)/4) := by
      intro c xs leg all
      have h := lines test q4 higher t c xs leg all
      have eq := exact_constant 4 t
      rw [Nat.mul_add] at h
      rw [scale] at eq
      rw [cost,scale]
      omega
    have := path.lower_le (⟨0,by decide⟩ : Fin 7) lower
    change 4*f+1 ≤ cost 4 (t+3) e + 14 at up
    have eq : f = (cost 4 (t+3) e + 16)/4 := by omega
    have dist := same_cell 4 (t+3) e _ room lower (by omega)
    exact ⟨f,path,by rw [dist]; omega,eq.symm ▸ lower⟩

/-- The small case of (1) uses no price hypotheses. This is the empty
evacuation construction from HanoiFreeConclusion, specialized at p=7. -/
theorem essential_small (n : Nat) (size : n < 6) :
    ChangingPath n 7 n ∧ EssentialLowerBound n 7 n := by
  suffices construct : ∀ m p : Nat, m < p → ChangingPath m p m from
    ⟨construct n 7 (by omega),Grosu.disk_count _ _⟩
  intro m
  induction m with
  | zero =>
    intro p room hole
    let c : Board 0 p := fun i => Fin.elim0 i
    exact ⟨c,c,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Reach.refl _⟩
  | succ m ih =>
    intro p room
    cases p with
    | zero => omega
    | succ p =>
      let P : Fin (p+1) := ⟨0,by omega⟩
      let Q : Fin (p+1) := ⟨1,by omega⟩
      have ev : EvacuationLength 0 P Q 0 := ⟨[],trivial,fun i => Fin.elim0 i,rfl⟩
      simpa [Nat.one_add] using changing_extend (ih p (by omega)) (by simp [P,Q]) ev

#print axioms Example.path
#print axioms Example.both_maxima
#print axioms Example.strict
#print axioms recorded_replay
#print axioms cut_account
#print axioms next_cell
#print axioms through_252
#print axioms tower
#print axioms essential_exact
#print axioms essential_small
end Hanoi.Replay.SevenManuscript
