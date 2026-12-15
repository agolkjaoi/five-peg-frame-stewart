import HanoiFourPeg

/-! Gathering the common packet in the six-peg cut.
The peg used for the small tower may initially contain large disks.
Move the small tower once between two three-peg passes. -/
namespace Hanoi.Replay.Packets

variable {u k n : Nat}

private def collect (c : Board n 4) (A T : Fin 4) : Board n 4 :=
  fun i => if c i = A then A else T

private theorem cut (c : Board (u+k) 4) :
    ∃ (a : Board u 4) (b : Board k 4), c = joinRanks a b := by
  refine ⟨fun i => c ⟨i.val,by omega⟩,fun i => c ⟨u+i.val,by omega⟩,?_⟩
  funext i
  simp only [joinRanks]
  split
  · rfl
  · congr 1; apply Fin.ext; simp only; omega

private theorem bottom (b : Board n 4) (x y : Fin 4) (xy : x ≠ y)
    (clear : ∀ i, b i ≠ x ∧ b i ≠ y) :
    Reach (joinRanks (k:=1) b (fun _ => x)) (joinRanks b (fun _ => y)) 1 := by
  have move : Legal (joinRanks (k:=1) b (fun _ => x)) (Fin.last n,y) := by
    refine ⟨by simp [joinRanks,xy],?_⟩
    intro i hi
    have lt : i.val < n := hi
    simpa only [joinRanks,Fin.val_last,lt,↓reduceDIte,Nat.lt_irrefl]
      using clear ⟨i.val,lt⟩
  refine ⟨[(Fin.last n,y)],⟨move,trivial⟩,?_,Nat.le_refl _⟩
  funext i
  by_cases h : i = Fin.last n
  · subst i; simp [run,place,joinRanks]
  · have lt : i.val < n := by
      have neq : i.val ≠ n := fun z => h (Fin.ext z)
      omega
    simp [run,place,h,joinRanks,lt]

private theorem pass (k : Nat) (A T : Fin 4) (ta : T ≠ A)
    (c : Board (u+k) 4) (small : ∀ i, i.val < u → c i = A) :
    Reach c (collect c A T) (2^k-1) := by
  induction k generalizing T with
  | zero =>
    have e : collect c A T = c := by
      funext i
      simp [collect,small i i.isLt]
    rw [e]; exact Reach.refl _
  | succ k ih =>
    obtain ⟨lo,hi,rfl⟩ := cut (u:=u+k) (k:=1) c
    let x := hi 0
    have he : hi = fun _ => x := funext (fun i => congrArg hi (Subsingleton.elim i 0))
    rw [he] at small ⊢
    have loA : ∀ i, i.val < u → lo i = A := by
      intro i lt
      simpa [joinRanks,i.isLt] using small ⟨i.val,by omega⟩ lt
    have ce : collect (joinRanks (k:=1) lo (fun _ => x)) A T =
        joinRanks (collect lo A T) (fun _ => if x = A then A else T) := by
      funext i; simp only [collect,joinRanks]; split <;> rfl
    rw [ce]
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    by_cases skip : x = A ∨ x = T
    · have e : (if x = A then A else T) = x := by
        rcases skip with h|h <;> simp [h,ta]
      rw [e]
      exact ((ih T ta lo loA).above_fixed (k:=1) (fun _ => x)).weaken (by omega)
    · have xa : x ≠ A := fun e => skip (.inl e)
      have xt : x ≠ T := fun e => skip (.inr e)
      rw [if_neg xa]
      have spare : ∃ s : Fin 4, s ≠ A ∧ s ≠ T ∧ s ≠ x := by
        apply Classical.byContradiction
        intro none
        have full (s : Fin 4) : s = A ∨ s = T ∨ s = x := by
          by_cases a : s = A
          · exact .inl a
          by_cases t : s = T
          · exact .inr (.inl t)
          exact .inr (.inr (Classical.byContradiction (fun h => none ⟨s,a,t,h⟩)))
        have h := full 0
        have i := full 1
        have j := full 2
        have m := full 3
        simp only [Fin.ext_iff] at h i j m
        omega
      obtain ⟨S,sa,st,sx⟩ := spare
      have front := (ih S sa lo loA).above_fixed (k:=1) (fun _ => x)
      have mid := bottom (collect lo A S) x T xt (by
        intro i; unfold collect; split
        · exact ⟨Ne.symm xa,Ne.symm ta⟩
        · exact ⟨sx,st⟩)
      have last := (ih T ta (collect lo A S) (by
        intro i lt; simp [collect,loA i lt])).above_fixed (k:=1) (fun _ => T)
      have same : collect (collect lo A S) A T = collect lo A T := by
        funext i; by_cases h : lo i = A <;> simp [collect,h,sa]
      rw [same] at last
      exact ((front.trans mid).trans last).weaken (by omega)

theorem gather_plan {f : Nat} (plan : FourSplitPlan n f) (c : Board n 4) (T : Fin 4) :
    Reach c (fun _ => T) (2*f) := by
  induction plan generalizing T with
  | empty =>
    have e : c = fun _ => T := funext (fun i => Fin.elim0 i)
    rw [e]; exact Reach.refl _
  | @split u f v child ih =>
    obtain ⟨A,at',_⟩ := spare_peg (by decide) T T
    obtain ⟨B,ba,bt⟩ := spare_peg (by decide) A T
    obtain ⟨lo,hi,rfl⟩ := cut (u:=u) (k:=v+1) c
    have f1 := (ih lo A).above_fixed hi
    have f2 := pass (u:=u) (v+1) A T (Ne.symm at') (joinRanks (fun _ => A) hi)
      (by intro i lt; simp [joinRanks,lt])
    have e : collect (joinRanks (j:=u) (fun _ => A) hi) A T =
        joinRanks (fun _ => A) (collect hi A T) := by
      funext i; simp only [collect,joinRanks]; split <;> simp
    rw [e] at f2
    have f3 := ((costs_of_four_plan child).transfer A B).above_fixed (collect hi A T)
    have f4 := pass (u:=u) (v+1) B T (Ne.symm bt) (joinRanks (fun _ => B) (collect hi A T))
      (by intro i lt; simp [joinRanks,lt])
    have s : collect (joinRanks (j:=u) (fun _ => B) (collect hi A T)) B T =
        joinRanks (fun _ => B) (fun _ => T) := by
      funext i; simp only [collect,joinRanks]; split
      · simp
      · split <;> simp [Ne.symm ba,Ne.symm bt]
    rw [s] at f4
    have f5 := ((costs_of_four_plan child).transfer B T).above_fixed (k:=v+1) (fun _ => T)
    have final : joinRanks (j:=u) (k:=v+1) (fun _ => T) (fun _ => T) = fun _ => T := by
      funext i; simp [joinRanks]
    rw [final] at f5
    exact ((((f1.trans f2).trans f3).trans f4).trans f5).weaken (by omega)

/-- No restriction on the initial positions, including the target. -/
theorem gather (n : Nat) (c : Board n 4) (T : Fin 4) :
    Reach c (fun _ => T) (2*frameFour n) :=
  gather_plan (frameFour_spec n).1 c T

/-- Arithmetic at the second cut. U is the high prefix on three pegs,
V the suffix on four pegs. K is the three-peg constant and A is the
four-peg free-arm constant. The terms in paid are disjoint. -/
theorem split_credit {μ K A C e s k r x w y U V b L : Nat}
    (ordinary : 2*μ*k+s+A ≤ μ*k+e+C+K)
    (pre : 2*μ*w ≤ U+K)
    (post : 2*μ*(y+x) ≤ V+A)
    (paid : μ*(k+r)+e+U+V+b ≤ L) :
    2*μ*(k+w+y)+s+μ*(r+2*x)+b ≤ L+C+2*K := by
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm μ 2] at *
  omega

/-- A failing score leaves only a linear number of disks in the
selected low group and the active high suffix, counted together. -/
theorem thin {μ K C s k m r x b L h : Nat}
    (price : K+1 = 2*μ*h)
    (certificate : 2*μ*(k+m)+s+μ*(r+2*x)+b ≤ L+C+2*K)
    (fail : L+C < 2*μ*(k+m)) :
    r+2*x < 4*h ∧ s+μ*(r+2*x)+b < 2*K := by
  have eq : μ*(4*h) = 2*(K+1) := by
    rw [price, ← Nat.mul_assoc μ 4 h, Nat.mul_comm μ 4, Nat.mul_assoc 4, Nat.mul_assoc 2 μ h]
    omega
  constructor
  · apply Nat.lt_of_not_ge
    intro large
    have := Nat.mul_le_mul_left μ large
    omega
  · omega

/-- One paid share already covers any gathering costing at most μ+a-1.
H is the minimum gathering cost at the actual target. -/
theorem size_filter {a r μ H : Nat} {c : Board a 4} {T : Fin 4}
    (opt : ∀ t, Reach c (fun _ => T) t → H ≤ t)
    (price : 1 ≤ μ) (pos : 1 ≤ r) (le : r ≤ a)
    (fail : μ*r+(a-r) < H) :
    μ+a ≤ 2*frameFour a := by
  have hi := opt _ (gather a c T)
  have one := Nat.mul_le_mul_left μ pos
  rw [Nat.mul_one] at one
  have prod := Nat.mul_le_mul_right (r-1) price
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at prod
  omega

/-- The larger ranks avoid U initially. Gather the smaller ones there,
use the other three pegs twice and restore the small tower last.
The intermediate board uses only U and Z. -/
theorem park_pair {a : Nat} (c : Board (u+k) 4) (U Z T : Fin 4)
    (zu : Z ≠ U) (tu : T ≠ U) (clear : ∀ i, u ≤ i.val → c i ≠ U)
    (gatherSmall : ∀ d : Board u 4, Reach d (fun _ => U) a)
    (moveSmall : Reach (n := u) (fun _ => U) (fun _ => T) a) :
    ∃ d, Reach c d (a+(2^k-1)) ∧ (∀ i, d i = U ∨ d i = Z) ∧
      Reach d (fun _ => T) ((2^k-1)+a) := by
  obtain ⟨lo,hi,rfl⟩ := cut (u:=u) (k:=k) c
  have free (i : Fin k) : hi i ≠ U := by
    have h := clear ⟨u+i.val,by omega⟩ (by simp)
    have e : (⟨u+i.val-u,by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
    simpa [joinRanks,show ¬u+i.val < u by omega,e] using h
  let top : Board u 4 := fun _ => U
  have step (b : Board k 4) (no : ∀ i, b i ≠ U) (A : Fin 4) (h : A ≠ U) :
      Reach (joinRanks top b) (joinRanks top (fun _ : Fin k => A)) (2^k-1) := by
    have p := pass (u:=u) k U A h (joinRanks top b)
      (by intro i lt; simp [joinRanks,lt,top])
    have e : collect (joinRanks top b) U A = joinRanks top (fun _ : Fin k => A) := by
      funext i
      unfold collect joinRanks
      split <;> simp [top,no]
    rwa [e] at p
  have first := ((gatherSmall lo).above_fixed hi).trans (step hi free Z zu)
  have last := (step (fun _ => Z) (fun _ => zu) T tu).trans
    (moveSmall.above_fixed (k:=k) (fun _ => T))
  have e : joinRanks (j:=u) (k:=k) (fun _ => T) (fun _ => T) = fun _ => T := by
    funext i; simp [joinRanks]
  rw [e] at last
  refine ⟨_,first,?_,last⟩
  intro i
  unfold joinRanks
  split <;> simp [top]

/-- With a vacant peg among the larger ranks a single pass suffices. -/
theorem gather_clear {a : Nat} (c : Board (u+k) 4) (U T : Fin 4)
    (tu : T ≠ U) (clear : ∀ i, u ≤ i.val → c i ≠ U)
    (gatherSmall : ∀ d : Board u 4, Reach d (fun _ => U) a)
    (moveSmall : Reach (n := u) (fun _ => U) (fun _ => T) a) :
    Reach c (fun _ => T) (2*a+(2^k-1)) := by
  obtain ⟨lo,hi,rfl⟩ := cut (u:=u) (k:=k) c
  have free (i : Fin k) : hi i ≠ U := by
    have h := clear ⟨u+i.val,by omega⟩ (by simp)
    have e : (⟨u+i.val-u,by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
    simpa [joinRanks,show ¬u+i.val < u by omega,e] using h
  let top : Board u 4 := fun _ => U
  have step (b : Board k 4) (no : ∀ i, b i ≠ U) (A : Fin 4) (h : A ≠ U) :
      Reach (joinRanks top b) (joinRanks top (fun _ : Fin k => A)) (2^k-1) := by
    have p := pass (u:=u) k U A h (joinRanks top b)
      (by intro i lt; simp [joinRanks,lt,top])
    have e : collect (joinRanks top b) U A = joinRanks top (fun _ : Fin k => A) := by
      funext i
      unfold collect joinRanks
      split <;> simp [top,no]
    rwa [e] at p
  have first := ((gatherSmall lo).above_fixed hi).trans (step hi free T tu)
  have last := moveSmall.above_fixed (k:=k) (fun _ => T)
  have e : joinRanks (j:=u) (k:=k) (fun _ => T) (fun _ => T) = fun _ => T := by
    funext i; simp [joinRanks]
  rw [e] at last
  exact (first.trans last).weaken (by omega)

end Hanoi.Replay.Packets
