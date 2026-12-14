import HanoiParkingExtension
import HanoiSixCutoff

/-! Successive clearings on a star. The lower direction adds five
large disks. The upper direction applies at every peg count and uses
true tower distances, including any saving below the FS cost. -/
namespace Hanoi.Star
open Replay Propagation Essential SlotCapacity

/-- The next k observations clear 0 with k, k-1, ..., 1.
The first observation is at board a. Budgets are upper bounds, so
the unused budget following the last observation is harmless. -/
def Chain {n p : Nat} (a : Board n p) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, L => (∀ i, (a i).val ≠ 0 ∧ (a i).val ≠ k+1) ∧
      ∃ (b : Board n p) (s t : Nat), Reach a b s ∧ s+t ≤ L ∧ Chain b k t

/-- n is the number of original disks. -/
def Feasible (p n L : Nat) := ∃ a : Board n p, Chain a (p-1) L

/-- N counts the original disks plus one disk per observation. -/
def Aug (p N L : Nat) := ∃ n, N = n+(p-1) ∧ Feasible p n L

private def exchange {p : Nat} (x y i : Fin p) :=
  if i = x then y else if i = y then x else i

private theorem inj {p : Nat} (x y i j : Fin p)
    (h : exchange x y i = exchange x y j) : i = j := by
  have twice (z : Fin p) : exchange x y (exchange x y z) = z := by
    by_cases e : x = y
    · subst y; by_cases f : z = x <;> simp [exchange,f]
    · by_cases a : z = x <;> by_cases b : z = y <;> simp_all [exchange,Ne.symm e]
  simpa only [twice] using congrArg (exchange x y) h

private theorem rename {n p L : Nat} {a b : Board n p} (h : Reach a b L)
    (f : Fin p → Fin p) (ok : ∀ i j, f i = f j → i = j) :
    Reach (f ∘ a) (f ∘ b) L := by
  obtain ⟨ms,leg,rfl,len⟩ := h
  obtain ⟨xs,hx,ex,lx⟩ := rename_pegs f ok a ms leg
  exact ⟨xs,hx,ex,by omega⟩

private theorem gather (i j : Nat) :
    ∃ (a : Board j (i+3)) (L : Nat),
      (∀ d, (a d).val ≠ 0 ∧ (a d).val ≠ i+2) ∧
      Reach a (fun _ => Fin.last (i+2)) L ∧ 2*L+1 ≤ distance i (j+1) := by
  obtain ⟨P,Q,ms,ne,best,pay⟩ := evacuation_at_distance i j
  let T := Fin.last (i+2)
  let q := exchange P T Q
  let f := exchange q 0 ∘ exchange P T
  have e : exchange P T P = T := by simp [exchange]
  have qt : T ≠ q := fun h => ne (inj P T _ _ (e.trans h))
  have tz : T ≠ 0 := by simp [T, Fin.ext_iff]
  have fp : f P = T := by rw [show f P = exchange q 0 T from congrArg (exchange q 0) e]; simp [exchange,qt,tz]
  have fq : f Q = 0 := by change exchange q 0 q = 0; simp [exchange]
  have ok (x y) (h : f x = f y) := inj P T x y (inj q 0 _ _ h)
  let a := run (fun _ => P) ms
  have h : Reach (fun _ => P) a ms.length := ⟨ms,best.legal,rfl,Nat.le_refl _⟩
  have b := (rename h f ok).back
  change Reach (f ∘ a) (fun _ => f P) ms.length at b
  rw [fp] at b
  refine ⟨_,_,?_,b,pay⟩
  intro d
  have off : a d ≠ P ∧ a d ≠ Q := best.evacuated d
  exact ⟨fun h => off.2 (ok _ _ ((Fin.ext h : f (a d) = 0).trans fq.symm)),
    fun h => off.1 (ok _ _ ((Fin.ext h : f (a d) = T).trans fp.symm))⟩

private theorem lift_chain {p j n k L : Nat} {a : Board n p}
    (h : Chain a k L) (room : k < p) :
    Chain (stack (r := j) (fun _ => Fin.last p) (Fin.castSucc ∘ a)) k L := by
  induction k generalizing a L with
  | zero => trivial
  | succ k ih =>
    obtain ⟨off,b,s,t,path,cost,rest⟩ := h
    refine ⟨?_,_,_,_,ParkingExtension.below path Fin.castSucc
      (fun i j e => Fin.ext (congrArg (fun x : Fin (p+1) => x.val) e)) (fun _ => Fin.last p)
      (fun _ z e => ?_),cost,ih rest (by omega)⟩
    · intro d
      induction d using Fin.addCases with
      | left d => simp [stack_left]; omega
      | right d => simpa [stack_right] using off d
    · have eq := congrArg Fin.val e
      simp at eq
      omega

private theorem join_eq {p j n : Nat} (a : Board j p) (b : Board n p) :
    stack a b = joinRanks a b := by
  funext d
  induction d using Fin.addCases with
  | left d => simp [joinRanks]
  | right d =>
    simp [joinRanks,Nat.not_lt_of_ge (Nat.le_add_right j d.val)]
    congr 1
    apply Fin.ext
    simp
    omega

theorem extend {i N u L : Nat} (pos : 0 < u) (old : Aug (i+2) N L) :
    ∃ g, Aug (i+3) (u+N) g ∧ 2*g+1 ≤ distance i u + 2*L := by
  obtain ⟨n,rfl,b,old⟩ := old
  cases u with
  | zero => omega
  | succ j =>
    obtain ⟨a,s,off,path,pay⟩ := gather i j
    have leg := path.above_fixed (Fin.castSucc ∘ b)
    rw [← join_eq,← join_eq] at leg
    refine ⟨s+L,⟨j+n,by omega,_,?_,_,s,L,leg,by omega,lift_chain old (by omega)⟩,by omega⟩
    intro d
    induction d using Fin.addCases with
    | left d => simpa [stack_left] using off d
    | right d =>
      rw [stack_right]
      have hb := old.1 d
      change (b d).val ≠ 0 ∧ (b d).val ≠ i+2
      omega

private theorem pos_start (i l : Nat) : 0 < start i (l+1) := by
  induction i with
  | zero => rw [start]; omega
  | succ i ih => rw [start]; omega

private theorem split_cost (i l s t : Nat) :
    cost (i+1) (l+1) (s+t) = 2*cost (i+1) l s + cost i (l+1) t := by
  simp only [cost,base,Nat.mul_add,Nat.pow_succ]
  ac_rfl

/-- Every saving at a split child produces a genuine shorter star path.
The accounting counts the original disks plus p-1, as in Aug. -/
theorem groups_upper {l i e d : Nat} (groups : GroupOffsets (l+1) i e d) :
    ∃ L, Aug (i+3) (start i (l+2)+e) L ∧
      4*L+2*i+3+2*d ≤ cost i (l+2) e := by
  induction groups with
  | three s room =>
    have one : Aug 2 1 0 := by
      refine ⟨0,rfl,(fun x => Fin.elim0 x),fun x => Fin.elim0 x,_,0,0,Reach.refl _,by decide,?_⟩
      trivial
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend (i := 0) (u := start 0 (l+1)+s)
      (by rw [start]; omega) one
    have comp : cost 0 (l+2) s = 2*cost 0 (l+1) s+1 := by
      have pow := Nat.two_pow_pos (l+1)
      have two : 2^(l+2)*s=2*(2^(l+1)*s) := by rw [Nat.pow_succ 2 (l+1)]; ac_rfl
      simp only [cost,base]
      rw [two,Nat.pow_succ 2 (l+1)]; omega
    refine ⟨f,?_,?_⟩
    · simpa only [start,Nat.add_right_comm] using path
    · rw [comp]; unfold gap; omega
  | @more i t d older s room ih =>
    obtain ⟨a,old,paid⟩ := ih
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend (i := i+1) (u := start (i+1) (l+1)+s)
      (by have := pos_start (i+1) l; omega) old
    refine ⟨f,?_,?_⟩
    · rw [start]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path
    · rw [split_cost,show l+1+1 = l+2 from rfl]
      have saved : gap (i+1) (l+1) s+distance (i+1) (start (i+1) (l+1)+s)=cost (i+1) (l+1) s :=
        Nat.sub_add_cancel trueBound
      omega

private theorem offsets (l i e : Nat) (room : e ≤ width i (l+1)) :
    ∃ d, GroupOffsets l i e d := by
  induction i generalizing e with
  | zero => exact ⟨_,.three e (by simpa only [width] using room)⟩
  | succ i ih =>
    let s := min e (width (i+1) l)
    let t := e-s
    have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [s,t]; omega
    obtain ⟨d,old⟩ := ih t ht
    have sum : s+t=e := by dsimp [s,t]; omega
    exact ⟨_,sum ▸ GroupOffsets.more old s (Nat.min_le_right ..)⟩

/-- The conjectured upper bound, with no assumption on peg count or optimality. -/
theorem upper (i n : Nat) : ∃ f L, Plan i (n+(i+2)) f ∧ (∀ g, Plan i (n+(i+2)) g → f ≤ g) ∧
    Feasible (i+3) n L ∧ 4*L+2*i+3 ≤ f := by
  have size := (early_levels i).2.2.1
  obtain ⟨t,e,eq,room⟩ := General.cell_exists i (n+(i+2)) (by omega)
  obtain ⟨d,gr⟩ := offsets (t+1) i e (Nat.le_of_lt room)
  obtain ⟨L,⟨k,sz,path⟩,pay⟩ := groups_upper gr
  obtain ⟨plan,low⟩ := optimal_split_cost i (t+2) e (Nat.le_of_lt room)
  rw [← eq] at plan low
  rw [show k = n by omega] at path
  exact ⟨_,L,plan,low,path,by omega⟩

def BadSix (n : Nat) : Prop :=
  ∃ L, Feasible 6 n L ∧ ∀ f, Plan 3 (n+5) f → 4*L+9 < f

/-- Propagate any six-peg tower saving to the earliest compatible
size for the chosen cell, taking the other offsets to be zero. -/
theorem witness (l e : Nat) (room : e ≤ width 3 (l+1))
    (fail : distance 3 (start 3 (l+1)+e) < cost 3 (l+1) e) :
    ∃ n, n+5 = start 3 (l+1)+e + start 2 (l+2) ∧ BadSix n := by
  obtain ⟨d,gr⟩ := offsets (l+1) 2 0 (Nat.zero_le _)
  have groups := GroupOffsets.more gr e room
  have fit : e+0 ≤ width 3 (l+2) := by rw [width]; exact Nat.le_trans room (Nat.le_add_right ..)
  obtain ⟨L,⟨n,sz,path⟩,pay⟩ := groups_upper groups
  simp only [Nat.reduceAdd] at sz pay
  have step : start 3 (l+2) = start 3 (l+1) + start 2 (l+2) := by rw [start]
  refine ⟨n,by omega,L,path,?_⟩
  intro f plan
  rw [show n+5 = start 3 (l+2)+(e+0) by omega] at plan
  have minCost := (optimal_split_cost 3 _ _ fit).2 f plan
  unfold gap at pay
  omega

open FrameLevels IntervalBound

private theorem mono (i a b : Nat) (le : a ≤ b) : start i a ≤ start i b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [next_start]; omega

/-- This implication only needs a tower failure somewhere up to 186229582.
It does not assume that a failure of the star bound forces a tower failure. -/
theorem conditional_cap {m : Nat} (cap : m ≤ 186229582)
    (fail : ¬ Plan 3 m (distance 3 m)) :
    ∃ n, n ≤ 189125197 ∧ BadSix n := by
  have early : start 3 2 ≤ m := by
    apply Nat.le_of_not_gt
    intro h
    have z : m ≤ 35 := by have := (early_levels 3).2.2.1; omega
    obtain ⟨l,e,eq,fit,paid⟩ := optimal_through_cubic 3 m z
    apply fail
    rw [paid,eq]
    exact cell_plan _ _ _ fit
  obtain ⟨t,e,eq,room⟩ := General.cell_exists 3 m early
  have lp : t+2 ≤ 257 := by
    apply Nat.le_of_not_gt
    intro big
    have mono6 := mono 3 258 (t+2) big
    have knot := SixCutoff.start_six 258
    rw [tet_formula] at knot
    omega
  have p := cell_plan 3 (t+2) e (Nat.le_of_lt room)
  have short : distance 3 (start 3 (t+2)+e) < cost 3 (t+2) e := by
    have le := (distance_spec _ _).2 _ p.transfer
    apply Nat.lt_of_le_of_ne le
    intro same
    apply fail
    rw [eq,same]
    exact p
  obtain ⟨n,sz,bad⟩ := witness (t+1) e (Nat.le_of_lt room) short
  rw [show t+1+1=t+2 from rfl] at sz
  have bound := mono 2 (t+1+2) 258 (by omega)
  rw [startFive 258,tet_formula] at bound
  exact ⟨n,by omega,bad⟩


/-- Every transfer optimum is odd, by reflection of a shortest evacuation. -/
private theorem odd_distance (i j : Nat) : ∃ r, distance i (j+1) = 2*r+1 := by
  obtain ⟨P,Q,ms,ne,best,price⟩ := evacuation_at_distance i j
  have ev : EvacuationLength j P Q ms.length := ⟨ms,best.legal,best.evacuated,rfl⟩
  obtain ⟨xs,leg,last,len⟩ := tower_from_evacuation ne ev
  have lo := tower_lower i (j+1) P Q ne xs leg last
  exact ⟨ms.length,by omega⟩

private theorem width_six (l : Nat) : width 3 l = tet (l+1) := by
  have h := next_start 3 l
  rw [start,startFive] at h
  change start 3 l + tet (l+1) = start 3 l + width 3 l at h
  exact (Nat.add_left_cancel h).symm

private theorem amplified (l s : Nat) (room : s < width 3 (l+1))
    (size : start 3 (l+1)+s ≤ 186229582)
    (loss : 2 ≤ gap 3 (l+1) s) :
    ∃ u v, u ≤ 5721300 ∧ v ≤ 52650 ∧ u+v = 2862209 ∧ 2^67 ≤ gap 3 323 u := by
  have big : l+1 ≤ 257 := by
    apply Nat.le_of_not_gt
    intro bad
    have := mono 3 258 (l+1) bad
    have knot := SixCutoff.start_six 258
    rw [tet_formula] at knot
    omega
  have seed : s ≤ 2862209 := by
    by_cases last : l+1 = 257
    · rw [last] at size
      have z := SixCutoff.start_six 257
      rw [tet_formula] at z
      omega
    · rw [width_six] at room
      have h := tet_mono (show l+1+1 ≤ 257 by omega)
      rw [tet_formula 257] at h
      omega
  have bound : width 3 (l+1) ≤ 2895620 := by
    rw [width_six]
    have h := tet_mono (show l+1+1 ≤ 258 by omega)
    rw [tet_formula 258] at h
    exact h
  let b := 323-(l+1)
  let x := min 2825680 (2862209-s)
  have level : l+1+b=323 := by dsimp [b]; omega
  have plenty : s+x ≤ 2862209 ∧ 2825680 ≤ s+x := by dsimp [x]; omega
  have xmax : x ≤ 2825680 := Nat.min_le_left ..
  have p := propagate 2 l s 0 b 1 x (Nat.le_of_lt room)
    (by rw [width]; omega) (by
      rw [level]
      change 1*width 3 (l+1)+x ≤ width 3 323
      rw [width_six 323,tet_formula 324]
      omega)
  simp only [Nat.one_mul,Nat.reduceAdd,level] at p
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 66 ≤ b by omega)) loss
  refine ⟨s+x,2862209-(s+x),by omega,by omega,by omega,?_⟩
  exact Nat.le_trans h p

/-- A single (larger) star size witnesses every possible tower failure
in the stated interval. The guaranteed saving is at least 2^66 moves. -/
theorem single_test {m : Nat} (cap : m ≤ 186229582)
    (fail : ¬ Plan 3 m (distance 3 m)) :
    ∃ L, Feasible 6 470578479 L ∧ ∀ f, Plan 3 470578484 f → 4*(L+2^66)+9 ≤ f := by
  have early : start 3 2 ≤ m := by
    apply Nat.le_of_not_gt
    intro h
    have z : m ≤ 35 := by have := (early_levels 3).2.2.1; omega
    obtain ⟨l,e,eq,fit,paid⟩ := optimal_through_cubic 3 m z
    apply fail
    rw [paid,eq]
    exact cell_plan _ _ _ fit
  obtain ⟨t,e,eq,room⟩ := General.cell_exists 3 m early
  have p := cell_plan 3 (t+2) e (Nat.le_of_lt room)
  have short : distance 3 (start 3 (t+2)+e) < cost 3 (t+2) e := by
    have le := (distance_spec _ _).2 _ p.transfer
    apply Nat.lt_of_le_of_ne le
    intro same
    apply fail
    rw [eq,same]
    exact p
  have two : 2 ≤ gap 3 (t+2) e := by
    have pos := pos_start 3 (t+1)
    rw [show t+1+1=t+2 from rfl] at pos
    obtain ⟨j,sz⟩ := Nat.exists_eq_succ_of_ne_zero (show start 3 (t+2)+e ≠ 0 by omega)
    obtain ⟨r,odd⟩ := odd_distance 3 j
    change distance 3 j.succ = _ at odd
    rw [← sz] at odd
    have fee : cost 3 (t+2) e = 2*((tet (t+1)+(t+1))*2^(t+1)+2^(t+1)*e)+1 := by
      rw [cost, SixCutoff.base_six (t+1),Nat.pow_succ 2 (t+1),Nat.mul_add 2]
      rw [Nat.add_right_comm _ 1, Nat.mul_comm (2^(t+1)) 2]
      congr 2 <;> ac_rfl
    unfold gap
    omega
  obtain ⟨u,v,hu,hv,add,amp⟩ := amplified (t+1) e room (by rw [show t+1+1=t+2 from rfl,← eq]; exact cap) two
  have fit : u ≤ width 3 323 := by rw [width_six,tet_formula]; exact hu
  have five : v ≤ width 2 324 := by
    have h := next_start 2 324
    rw [startFive,startFive,tet_formula,tet_formula] at h
    omega
  obtain ⟨d,old⟩ := offsets 323 2 v five
  obtain ⟨L,⟨n,sz,path⟩,pay⟩ := groups_upper (l := 322) (GroupOffsets.more old u fit)
  rw [add] at sz pay
  change start 3 324+2862209=n+5 at sz
  have knot : start 3 324 = 467716275 := by
    have h := SixCutoff.start_six 324
    rw [tet_formula] at h
    omega
  rw [knot] at sz
  rw [show n=470578479 by omega] at path
  refine ⟨L,path,?_⟩
  intro f plan
  have room' : 2862209 ≤ width 3 324 := by rw [width_six,tet_formula]; decide
  rw [show 470578484=start 3 324+2862209 by rw [knot]] at plan
  have lo := (optimal_split_cost _ _ _ room').2 f plan
  change 4*L+2*3+3+2*(gap 3 323 u+d) ≤ cost 3 324 2862209 at pay
  omega

set_option exponentiation.threshold 512 in
/-- An explicit lower bound at one size suffices for the tower problem
up to the earlier cutoff. The lower bound in the premise is open. -/
theorem tower_from_one_size
    (lower : ∀ L, Feasible 6 470578479 L → 8531182*2^322 ≤ L+2^66+1)
    (m : Nat) (cap : m ≤ 186229582) : Plan 3 m (distance 3 m) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨L,path,price⟩ := single_test cap fail
  have room : 2862209 ≤ width 3 324 := by rw [width_six,tet_formula]; decide
  have plan := cell_plan 3 324 2862209 room
  have knot : start 3 324 = 467716275 := by
    have h := SixCutoff.start_six 324
    rw [tet_formula] at h
    omega
  rw [knot] at plan
  have pay := price _ plan
  change 4*(L+2^66)+9 ≤ base 3 (323+1)+2^324*2862209 at pay
  rw [SixCutoff.base_six 323,tet_formula] at pay
  have := lower L path
  omega

section Lower

variable {m s t u v : Nat} {a b c d e : Board m 6}

private theorem across (x : Reach a b s) (y : Reach b c t)
    (z : Reach c d u) (w : Reach d e v)
    (all : ∀ i, a i = b i → b i = c i → c i = d i → d i = e i → False)
    {g : Nat} (low : EssentialLowerBound m 6 g) : g ≤ s+t+u+v := by
  obtain ⟨xs,lx,ex,hx⟩ := x
  obtain ⟨ys,ly,ey,hy⟩ := y
  obtain ⟨zs,lz,ez,hz⟩ := z
  obtain ⟨ws,lw,ew,hw⟩ := w
  have legal : LegalPath a (xs++ys++zs++ws) := by
    rw [legalPath_append,legalPath_append,legalPath_append,run_append,run_append,run_append,ex,ey,ez]
    exact ⟨⟨⟨lx,ly⟩,lz⟩,lw⟩
  have act (i : Fin m) : Visits (xs++ys++zs++ws) i := by
    apply Classical.byContradiction
    intro no
    rw [visits_append,visits_append,visits_append] at no
    apply all i
    · rw [← ex]; exact (run_stationary _ _ _ (fun r hr h => no (.inl (.inl (.inl ⟨r,hr,h⟩))))).symm
    · rw [← ey]; exact (run_stationary _ _ _ (fun r hr h => no (.inl (.inl (.inr ⟨r,hr,h⟩))))).symm
    · rw [← ez]; exact (run_stationary _ _ _ (fun r hr h => no (.inl (.inr ⟨r,hr,h⟩)))).symm
    · rw [← ew]; exact (run_stationary _ _ _ (fun r hr h => no (.inr ⟨r,hr,h⟩))).symm
  have := low _ _ legal act
  simp only [List.length_append] at this
  omega

private theorem carry (h : Reach a b s) (f : Board 5 6) :
    Reach (stack a f) (stack b f) s := by
  rw [join_eq,join_eq]
  exact h.above_fixed f

private theorem send {q : Fin 6} (free : ∀ i, (a i).val ≠ 0 ∧ (a i).val ≠ q.val)
    (f : Board 5 6) (i : Fin 5) (src : f i = 0) (leg : Legal f (i,q)) :
    Reach (stack a f) (stack a (place f i q)) 1 := by
  refine ⟨[(Fin.natAdd m i,q)],⟨(legal_right ..).mpr ⟨leg,?_⟩,trivial⟩,?_,by simp⟩
  · rw [src]
    intro j
    exact ⟨fun h => (free j).1 (congrArg Fin.val h),fun h => (free j).2 (congrArg Fin.val h)⟩
  · simp [run,place_right]

/-- Each of the five larger disks leaves peg zero at its appointed time. -/
theorem six_bridge {n L g : Nat} (h : Feasible 6 n L)
    (low : EssentialLowerBound (n+5) 6 g) : g ≤ L+5 := by
  obtain ⟨a,a5,b,s,p,x,bx,b4,c,t,q,y,by',c3,d,u,r,z,bz,d2,e,v,j,w,bw,e1,_⟩ := h
  let f : Board 5 6 := fun _ => 0
  let g1 := place f 0 5
  let g2 := place g1 1 4
  let g3 := place g2 2 3
  let g4 := place g3 3 2
  let g5 := place g4 4 1
  have m5 := send (q := 5) a5 f 0 rfl (by unfold Legal f; decide)
  have m4 := send (q := 4) b4 g1 1 rfl (by unfold Legal g1 f; decide)
  have m3 := send (q := 3) c3 g2 2 rfl (by unfold Legal g2 g1 f; decide)
  have m2 := send (q := 2) d2 g3 3 rfl (by unfold Legal g3 g2 g1 f; decide)
  have m1 := send (q := 1) e1 g4 4 rfl (by unfold Legal g4 g3 g2 g1 f; decide)
  have active (i) : stack a f i = stack b g1 i → stack b g1 i = stack c g2 i →
      stack c g2 i = stack d g3 i → stack d g3 i = stack e g5 i → False := by
    induction i using Fin.addCases with
    | left i =>
      simp only [stack_left]
      have ha : (a i).val ≠ 0 ∧ (a i).val ≠ 5 := a5 i
      have hb : (b i).val ≠ 4 := (b4 i).2
      have hc : (c i).val ≠ 3 := (c3 i).2
      have hd : (d i).val ≠ 2 := (d2 i).2
      have he : (e i).val ≠ 1 := (e1 i).2
      omega
    | right i =>
      simp only [stack_right]
      have diff : ∀ j, f j ≠ g5 j := by unfold g5 g4 g3 g2 g1 f; decide
      exact fun h k l m => diff i (h.trans (k.trans (l.trans m)))
  have := across (m5.trans (carry x g1)) (m4.trans (carry y g2))
    (m3.trans (carry z g3)) ((m2.trans (carry w g4)).trans m1) active low
  omega

/-- Explicit finite range. The five-peg cap is a checked external premise. -/
theorem through_65 (cap : FiveCap) {n : Nat} (room : n ≤ 65) : ¬ BadSix n := by
  rintro ⟨L,h,short⟩
  by_cases lo : n ≤ 10
  · have p := cell_plan 3 2 n (by simp [width]; omega)
    have g := six_bridge h (Grosu.disk_count _ _)
    have s := short _ (by simpa [start,Nat.add_comm] using p : Plan 3 (n+5) (cost 3 2 n))
    simp [cost,base] at s
    omega
  by_cases mid : n ≤ 30
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 15 ≤ n+5 by omega)
    have fit : k ≤ width 3 3 := by simp [width]; omega
    have low := (essential_level_three 3 k fit).1
    have s := cell_plan 3 3 k fit
    rw [show start 3 3+ k = n+5 by simp [start]; omega] at s low
    have g := six_bridge h low
    have b := short _ s
    simp [cost,base] at b
    simp [start] at g
    omega
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 35 ≤ n+5 by omega)
    have low := (six_cell cap k (by omega)).1
    have s := cell_plan 3 4 k (by simp [width]; omega)
    rw [show start 3 4 + k = n+5 by simp [start]; omega] at s
    rw [← eq] at low
    have g := six_bridge h low
    have b := short _ s
    simp [cost,base] at b
    omega

end Lower

end Hanoi.Star
