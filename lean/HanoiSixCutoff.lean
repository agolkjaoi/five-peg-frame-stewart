import HanoiReplayFiveExact

/-! Six-peg first-failure reduction. The essential seed is unconditional.
The disk cap assumes the bottom-size bound and the price inequality
from the manuscript. The path argument for those inputs is separate. -/
namespace Hanoi.SixCutoff
set_option exponentiation.threshold 300
set_option maxRecDepth 2048
open Essential Propagation FrameLevels IntervalBound Replay

private theorem tet_three (v : Nat) : 3*tet v = v*tri (v+1) := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [tet,Nat.mul_add,ih,tri_succ (v+1),Nat.add_assoc, Nat.mul_add]
    have h := twice_tri (v+1)
    simp only [Nat.add_mul,Nat.one_mul] at h ⊢
    omega

theorem start_six (v : Nat) : 4*start 3 v = (v+3)*tet v := by
  induction v with
  | zero => simp [start,tet]
  | succ v ih =>
    rw [start,startFive,Nat.mul_add,ih,tet]
    have h := tet_three v
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at h ⊢
    omega

theorem base_six (v : Nat) : base 3 (v+1) = (tet v+v)*2^(v+1)+1 := by
  induction v with
  | zero => simp [base,tet]
  | succ v ih =>
    rw [base,ih,baseFive,tet]
    have h := costFive_succ (v+1)
    rw [Nat.pow_succ 2 (v+1)] at h ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,← Nat.mul_assoc] at h ⊢
    rw [Nat.mul_assoc 2 (tet v), Nat.mul_assoc 2 v]
    omega

/-- A seed for the quantitative block argument, with no lower-peg hypothesis. -/
theorem essential_seed (v : Nat) : EssentialLowerBound (start 3 (v+1)) 6 (2^v) := by
  induction v with
  | zero => simpa [start] using Grosu.disk_count 1 6
  | succ v ih =>
    have reduced : EssentialLowerBound (start 2 (v+2)) 5 (2^v) := by
      intro c ms path all
      have lower := qFive.lower v 0 c ms path all
      rw [cost,baseFive,Nat.mul_zero,Nat.add_zero] at lower
      have h := costFive_succ (v+1)
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.pow_succ] at h
      rw [show v+1+1=v+2 by rfl] at h
      omega
    have p : 0 < start 3 (v+1) := by
      rw [next_start]; have := width_pos 3 v; omega
    have q : 0 < start 2 (v+2) := by
      rw [next_start]; have := width_pos 2 (v+1); omega
    rw [start,Nat.pow_succ, Nat.mul_comm]
    exact Grosu.split_essential ih reduced p q

private def liftDisk {n p : Nat} (m : Move n p) : Move (n+2) p :=
  (m.1.castAdd 2,m.2)

private theorem liftPath {n p : Nat} (c : Board n p) (v : Board 2 p)
    (ms : List (Move n p)) (legal : LegalPath c ms) :
    LegalPath (stack c v) (ms.map liftDisk) ∧
      run (stack c v) (ms.map liftDisk) = stack (run c ms) v := by
  induction ms generalizing c with
  | nil => exact ⟨trivial,rfl⟩
  | cons m ms ih =>
    obtain ⟨i,b⟩ := m
    obtain ⟨leg,tail⟩ := legal
    simp only [List.map,liftDisk,LegalPath,run,legal_left,place_left]
    have h := ih (place c i b) tail
    exact ⟨⟨leg,h.1⟩,h.2⟩

/-- Extend an essential path by two moves when the two required
empty pairs differ. Orient the final pair so its first peg is new. -/
theorem changed_pair {n p G : Nat} (c : Board n p) (ms : List (Move n p))
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i)
    {A B C D : Fin p} (ab : A ≠ B) (cd : C ≠ D) (ca : C ≠ A) (cb : C ≠ B)
    (first : ∀ i, c i ≠ A ∧ c i ≠ B)
    (last : ∀ i, run c ms i ≠ C ∧ run c ms i ≠ D)
    (lower : EssentialLowerBound (n+2) p G) : G ≤ ms.length+2 := by
  let v : Board 2 p := fun i => if i = 0 then C else A
  let w := place v 1 B
  have one : Legal v (1,B) := by
    refine ⟨ab,fun i hi => ?_⟩
    have eq : i = 0 := by omega
    subst i
    exact ⟨ca,cb⟩
  have two : Legal w (0,D) := ⟨cd,fun i hi => by change i < (0 : Fin 2) at hi; omega⟩
  let m₁ : Move (n+2) p := (Fin.natAdd n 1,B)
  let m₂ : Move (n+2) p := (Fin.natAdd n 0,D)
  let xs := ms.map liftDisk
  have path : LegalPath (stack c v) (m₁ :: (xs ++ [m₂])) := by
    refine ⟨(legal_right ..).mpr ⟨one,first⟩,?_⟩
    change LegalPath (place (stack c v) (Fin.natAdd n 1) B) _
    rw [place_right,legalPath_append]
    have mid := liftPath c w ms legal
    refine ⟨mid.1,?_⟩
    change LegalPath (run (stack c w) (ms.map liftDisk)) _
    rw [mid.2]
    exact ⟨(legal_right ..).mpr ⟨two,last⟩,trivial⟩
  have active (i) : Visits (m₁ :: (xs ++ [m₂])) i := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨m,mem,eq⟩ := all i
      refine ⟨liftDisk m,List.mem_cons_of_mem _ (List.mem_append_left _ ?_),?_⟩
      · exact List.mem_map_of_mem mem
      · simp [liftDisk,eq]
    | right i =>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨m₂,by simp,rfl⟩
      · exact ⟨m₁,by simp,rfl⟩
  simpa [xs,Nat.add_assoc] using lower _ _ path active

theorem five_changed_pair {n : Nat} (c : Board n 5) (ms : List (Move n 5))
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i) (size : 2 ≤ n)
    {A B C D : Fin 5} (ab : A ≠ B) (cd : C ≠ D) (ca : C ≠ A) (cb : C ≠ B)
    (first : ∀ i, c i ≠ A ∧ c i ≠ B)
    (last : ∀ i, run c ms i ≠ C ∧ run c ms i ≠ D) :
    frameFive (n+2)+1 ≤ 4*ms.length := by
  obtain ⟨lo,_,div⟩ := five_grosu (n+2) (by omega)
  have h := changed_pair c ms legal all ab cd ca cb first last lo
  omega

private theorem five_cell (n : Nat) :
    ∃ l e, n = tet l+e ∧ e < tri (l+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e+1 = tri (l+1)
    · refine ⟨l+1,0,?_,?_⟩
      · rw [tet]; omega
      · rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩

private theorem five_plan (n : Nat) : Plan 2 n (frameFive n) := by
  obtain ⟨l,e,rfl,room⟩ := five_cell n
  have h := cell_plan 2 l e (by rw [widthFive]; omega)
  rw [cost,baseFive,startFive,← five_level l e (by omega)] at h
  exact h

private theorem five_step (n : Nat) :
    ∃ v, tet v ≤ n ∧ n < tet (v+1) ∧ frameFive (n+1) = frameFive n + 2^v := by
  obtain ⟨l,e,rfl,room⟩ := five_cell n
  refine ⟨l,by omega,by rw [tet]; omega,?_⟩
  rw [Nat.add_assoc,five_level l (e+1) (by omega),five_level l e (by omega),
    Nat.mul_succ,Nat.add_assoc]

theorem five_convex {x y : Nat} (le : x ≤ y) (d : Nat) :
    frameFive (x+d) + frameFive y ≤ frameFive (y+d) + frameFive x := by
  induction d with
  | zero => simp [Nat.add_comm]
  | succ d ih =>
    obtain ⟨i,lo,_,a⟩ := five_step (x+d)
    obtain ⟨j,_,hi,b⟩ := five_step (y+d)
    have ij : i ≤ j := by
      apply Nat.le_of_not_gt
      intro h
      have := tet_mono (show j+1 ≤ i by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ij
    rw [← Nat.add_assoc,← Nat.add_assoc y,b,a]
    omega

private theorem knot : start 3 256 = 183181376 := by
  have h := start_six 256
  rw [tet_formula] at h
  omega

private theorem six_width : 185998 ≤ width 3 256 := by
  have h := next_start 3 256
  rw [start,startFive,tet_formula] at h
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv] at h
  omega

private theorem five_knot : frameFive 2862209 = costFive 257 := by
    have h := five_level 257 0 (Nat.zero_le _)
    simp only [tet_formula,Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.mul_zero,Nat.add_zero] at h
    exact h

private theorem bottom_line (d : Nat) :
    costFive 262 + 2^262*(2862209+d) ≤ frameFive (2862209+d) + 2^262*3031864 := by
  have h := five_support 262 (2862209+d)
  rw [tet_formula] at h
  exact h

private theorem price_arithmetic (r f u v w : Nat) (small : r ≤ 183181376)
    (a : base 3 256 + 2^256*r ≤ f+2^256*183181376)
    (p : f+u < 2*cost 3 256 185998+v)
    (cv : w+v ≤ u+costFive 257)
    (bottom : costFive 262 + 2^262*(2862209+(183367374-r)) ≤ w + 2^262*3031864) :
    False := by
  have f1 := costFive_succ 256
  have f2 := costFive_succ 261
  have f3 := base_six 255
  rw [tet_formula] at f3
  rw [cost] at p
  simp only [tri, Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv] at f1 f2 f3
  have two : 2^257 = 2^256*2 := Nat.pow_succ 2 256
  have big : 2^262 = 2^256*64 := Nat.pow_add 2 256 6
  rw [two] at f1
  rw [big] at f2 bottom
  have size := Nat.mul_le_mul_left (2^256) small
  have sum := congrArg (fun k => 2^256*k)
    (Nat.sub_add_cancel (show r ≤ 183367374 by omega))
  simp only [Nat.mul_add] at sum
  rw [Nat.mul_comm (2^256) 64, Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc] at bottom
  have pos := Nat.two_pow_pos 256
  omega

/-- If r is in the remaining range, the strict price inequality (1)
against every six-peg split plan implies the numerical disk cap.
Here f can be the cost of any split plan on r disks. -/
theorem disk_cap {n r f : Nat} (small : r ≤ start 3 256) (plan : Plan 3 r f)
    (price : ∀ g, Plan 3 n g → f + frameFive (n-r) < g) : n ≤ 186229582 := by
  apply Nat.le_of_not_gt
  intro big
  have a := plan_support 3 256 plan
  have b := cell_plan 3 256 185998 six_width
  rw [knot] at small a b
  let y := n-183367374
  have large : 2862209 ≤ y := by dsimp [y]; omega
  have split := Plan.split (by omega : 0 < y) b (five_plan y)
  rw [show 183181376+185998+y=n by dsimp [y]; omega] at split
  have p := price _ split
  let d := 183367374-r
  have cv := five_convex large d
  rw [show y+d=n-r by dsimp [y,d]; omega] at cv
  have bottom := bottom_line d
  rw [five_knot] at cv
  exact price_arithmetic r f (frameFive (n-r)) (frameFive y) (frameFive (2862209+d))
    small a p cv bottom

end Hanoi.SixCutoff
