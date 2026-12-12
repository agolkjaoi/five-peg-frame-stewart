import HanoiMoveCapacity

/-! Charges at the first departure of the smallest final bottom and the
restrictions imposed by a small disk with one remaining move. -/
namespace Hanoi.WaitingDisks
open EvacuationCredits

variable {n p : Nat}

private theorem fixed_membership (c : Board n p) (w : Fin n) (xs : List (Move n p))
    (legal : LegalPath c xs) (fixed : ∀ m ∈ xs, m.1 ≠ w) :
    Throughout (fun u => ∀ j, w < j → (u j=c w ↔ c j=c w)) c xs := by
  induction xs generalizing c with
  | nil => exact fun _ _ => Iff.rfl
  | cons m xs ih =>
    have diff : w ≠ m.1 := Ne.symm (fixed m List.mem_cons_self)
    have peg : place c m.1 m.2 w=c w := by simp [place,diff]
    have same (j : Fin n) (lt : w < j) : place c m.1 m.2 j=c w ↔ c j=c w := by
      by_cases eq : j=m.1
      · subst j
        have off := legal.1.2 w lt
        simp [place,Ne.symm off.1,Ne.symm off.2]
      · simp [place,eq]
    have tail := ih (place c m.1 m.2) legal.2 (fun v hv => fixed v (List.mem_cons_of_mem _ hv))
    refine ⟨fun _ _ => Iff.rfl,tail.mono ?_⟩
    intro u hu j lt
    have atPeg := hu j lt
    rw [peg] at atPeg
    exact atPeg.trans (same j lt)

/-- Before the one move of w, the larger disks on its source are
exactly those initially there. After it, the larger disks underneath
it on its destination are exactly those that finish there. -/
theorem wait_switch (c : Board n p) (w : Fin n) (v : Fin p) (pre post : List (Move n p))
    (leg : LegalPath c (pre++(w,v)::post))
    (left : ∀ m ∈ pre, m.1 ≠ w) (right : ∀ m ∈ post, m.1 ≠ w) :
    Throughout (fun u => ∀ j, w < j → (u j=c w ↔ c j=c w)) c pre ∧
    Throughout (fun u => ∀ j, w < j → (u j=v ↔ run c (pre++(w,v)::post) j=v))
      (place (run c pre) w v) post := by
  have parts := (legalPath_append ..).mp leg
  refine ⟨fixed_membership c w pre parts.1 left,?_⟩
  let start := place (run c pre) w v
  have pinned := fixed_membership start w post parts.2.2 right
  have peg : start w=v := by simp [start,place]
  have endOn : run c (pre++(w,v)::post)=run start post := by rw [run_append]; rfl
  apply pinned.mono
  intro u hu j lt
  have here := hu j lt
  have last := pinned.finish j lt
  rw [peg] at here last
  rw [endOn]
  exact here.trans last.symm

private abbrev active {s : Nat} (f : Fin s → Fin n) (c : Board n p) (dst U : Fin p) :=
  U=dst ∨ ∃ j, U=c (f j)

/-- A projected move never uses both endpoints, including its landing
peg as well as the pegs occupied immediately beforehand. -/
def Exclusive {s : Nat} (f : Fin s → Fin n) (U V : Fin p) : Board n p → List (Move n p) → Prop
  | _, [] => True
  | c, m::ms => ((∃ i, m.1=f i) → active f c m.2 U → ¬active f c m.2 V) ∧
      Exclusive f U V (place c m.1 m.2) ms

private theorem exclusive_append {s : Nat} {f : Fin s → Fin n} {U V : Fin p}
    {c : Board n p} {xs ys : List (Move n p)} (l : Exclusive f U V c xs)
    (r : Exclusive f U V (run c xs) ys) : Exclusive f U V c (xs++ys) := by
  induction xs generalizing c with
  | nil => exact r
  | cons m xs ih => exact ⟨l.1,ih l.2 r⟩

private theorem exclusive_off {s : Nat} {f : Fin s → Fin n} {U V Z : Fin p}
    {c : Board n p} {xs : List (Move n p)} (which : Z=U ∨ Z=V)
    (off : Throughout (fun b => ∀ i, b (f i) ≠ Z) c xs) : Exclusive f U V c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons m xs ih =>
    refine ⟨?_,ih off.2⟩
    intro ⟨i,hi⟩ hu hv
    have after : ∀ i, place c m.1 m.2 (f i) ≠ Z := by
      cases xs with | nil => exact off.2 | cons _ _ => exact off.2.1
    have hz : active f c m.2 Z := which.elim (fun z => z ▸ hu) (fun z => z ▸ hv)
    rcases hz with eq | ⟨j,eq⟩
    · exact (after i) (by simp [hi,place,eq])
    · exact off.1 j eq.symm

/-- A disk waiting on U before its sole move to V makes U and V
exclusive for a group of larger disks ending either all on V or all
off V. All retained disks start off U. -/
theorem one_wait_exclusion {s : Nat} (f : Fin s → Fin n) (c : Board n p) (w : Fin n) (V : Fin p)
    (pre post : List (Move n p)) (leg : LegalPath c (pre++(w,V)::post))
    (left : ∀ m ∈ pre, m.1 ≠ w) (right : ∀ m ∈ post, m.1 ≠ w)
    (big : ∀ i, w < f i) (away : ∀ i, c (f i) ≠ c w)
    (ends : (∀ i, run c (pre++(w,V)::post) (f i)=V) ∨
      (∀ i, run c (pre++(w,V)::post) (f i) ≠ V)) : Exclusive f (c w) V c (pre++(w,V)::post) := by
  obtain ⟨before,after⟩ := wait_switch c w V pre post leg left right
  have uv : c w ≠ V := by
    have := ((legalPath_append ..).mp leg).2.1.1
    simpa [run_stationary c w pre left] using this
  apply exclusive_append (exclusive_off (Or.inl rfl) (before.mono
    (fun _ h i eq => away i ((h _ (big i)).mp eq))))
  refine ⟨fun ⟨i,eq⟩ => False.elim (Fin.ne_of_lt (big i) eq),?_⟩
  rcases ends with onV | offV
  · apply exclusive_off (Or.inl rfl)
    exact after.mono (fun _ h i eq => uv (eq.symm.trans ((h _ (big i)).mpr (onV i))))
  · apply exclusive_off (Or.inr rfl)
    exact after.mono (fun _ h i eq => offV i ((h _ (big i)).mp eq))

/-- Identify any collection of exclusive peg pairs simultaneously.
Projection preserves every retained move and its disk rank. -/
theorem replay_pairs {s q : Nat} (f : Fin s → Fin n) (order : ∀ i j, i < j → f i < f j)
    (σ : Fin p → Fin q) (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (pairs : ∀ U V, U ≠ V → σ U=σ V → Exclusive f U V c xs) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path=σ ∘ run c xs ∘ f ∧
      path.length ≤ xs.length ∧ ∀ i, movesOf [i] path=movesOf [f i] xs := by
  apply Essential.replay_separated_counts f order σ c xs leg
  clear leg
  induction xs generalizing c with
  | nil => trivial
  | cons m xs ih =>
    refine ⟨?_,ih _ (fun U V ne eq => (pairs U V ne eq).2)⟩
    intro hit U V hu hv eq
    exact Classical.byContradiction (fun ne => (pairs U V ne eq).1 hit hu hv)

/-- The contribution of the smallest bottom and all smaller disks.
The displayed cost counts only smaller-disk moves and the bottom's
first move, even if it moves more than once. -/
theorem six_at_cut {k : Nat} (A X : Fin (k+3)) (b : Fin n) (pre post : List (Move n (k+3)))
    (fixed : ∀ m ∈ pre, m.1 ≠ b) (legal : LegalPath (fun _ => A) (pre++(b,X)::post))
    (cover : ∀ d, ∃ j, b ≤ j ∧ finish A (pre++(b,X)::post) j=finish A (pre++(b,X)::post) d) :
    let ds := (List.finRange b.val).map (belowIndex b)
    let singles := (ds.filter (fun d => decide (movesOf [d] post=1))).length
    6*(b.val+1) ≤ (belowMoves b pre).length+1+movesOf ds post+(k+3)*(k+3)+1+singles := by
  let ds := (List.finRange b.val).map (belowIndex b)
  have parts := (legalPath_append ..).mp legal
  have src := run_stationary (fun _ => A) b pre fixed
  obtain ⟨lp,ep⟩ := project_below b (fun _ => A) pre parts.1
  have front := evacuation_two_empty A X (by simpa [src] using parts.2.1.1) (belowMoves b pre) lp (by
    change Evacuated _ (run (belowBoard b (fun _ => A)) (belowMoves b pre))
    rw [ep]
    intro j
    simpa [belowBoard,src] using parts.2.1.2 (belowIndex b j) j.isLt)
  have more := all_smaller_move_after_first_departure A X b pre post fixed legal cover
  have nd : ds.Nodup := List.pairwise_map.mpr ((Grosu.ranks_sorted _).imp
    (fun {i j} lt => Fin.ne_of_lt (show belowIndex b i < belowIndex b j from lt)))
  have back := Grosu.twice_minus_singles post ds nd (fun d hd => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    exact more _ j.isLt)
  have size : ds.length=b.val := by simp [ds]
  rw [size] at back
  dsimp only
  change 6*(b.val+1) ≤ (belowMoves b pre).length+1+movesOf ds post+(k+3)*(k+3)+1+
    (ds.filter (fun d => decide (movesOf [d] post=1))).length
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at front ⊢
  omega

def DisjointPegs {m : Nat} (e t : Fin m × Fin m) :=
  e.1 ≠ t.1 ∧ e.1 ≠ t.2 ∧ e.2 ≠ t.1 ∧ e.2 ≠ t.2

private def edgeColor {m : Nat} (x : Fin m × Fin m) :=
  if x.1.val+x.2.val < m then x.1.val+x.2.val else x.1.val+x.2.val-m

private theorem separate_color {m : Nat} {x y : Fin m × Fin m} (xo : x.1 < x.2)
    (yo : y.1 < y.2) (xy : x ≠ y) (same : edgeColor x=edgeColor y) : DisjointPegs x y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  have neq : a.val ≠ c.val ∨ b.val ≠ d.val := by
    by_cases ac : a.val=c.val
    · exact Or.inr (fun bd => xy (Prod.ext (Fin.ext ac) (Fin.ext bd)))
    · exact Or.inl ac
  change a.val < b.val at xo
  change c.val < d.val at yo
  change a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  simp only [Fin.ext_iff,ne_eq]
  simp only [edgeColor] at same
  split at same <;> split at same <;> omega

private theorem largest_list {α : Type} (ls : List (List α)) :
    ∃ ys, (ys=[] ∨ ys ∈ ls) ∧ ∀ z ∈ ls, z.length ≤ ys.length := by
  induction ls with
  | nil => exact ⟨[],Or.inl rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,hys,upper⟩ := ih
    by_cases le : x.length ≤ ys.length
    · exact ⟨ys,hys.imp_right (List.mem_cons_of_mem _),fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e ▸ le) (upper _)⟩
    · exact ⟨x,Or.inr List.mem_cons_self,fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e ▸ Nat.le_refl _) (fun h => Nat.le_trans (upper _ h) (by omega))⟩

/-- A simple graph on m pegs contains a matching of size h with at
least as many slots m*h as the original number of edges. -/
theorem large_matching {m : Nat} (es : List (Fin m × Fin m)) (nd : es.Nodup)
    (oriented : ∀ e ∈ es, e.1 < e.2) :
    ∃ ms : List (Fin m × Fin m), ms.Sublist es ∧ ms.Pairwise DisjointPegs ∧
      es.length ≤ m*ms.length ∧ 2*ms.length ≤ m := by
  let group (i : Nat) := es.filter (fun e => edgeColor e == i)
  obtain ⟨ms,mem,upper⟩ := largest_list ((List.range m).map group)
  have grouped (i) : (group i).Pairwise DisjointPegs := by
    apply List.Pairwise.imp_of_mem _ (nd.filter _)
    intro x y hx hy ne
    obtain ⟨ix,cx⟩ := List.mem_filter.mp hx
    obtain ⟨iy,cy⟩ := List.mem_filter.mp hy
    exact separate_color (oriented _ ix) (oriented _ iy) ne
      ((beq_iff_eq.mp cx).trans (beq_iff_eq.mp cy).symm)
  have good : ms.Sublist es ∧ ms.Pairwise DisjointPegs := by
    rcases mem with rfl | h
    · exact ⟨List.nil_sublist _,List.Pairwise.nil⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨List.filter_sublist,grouped _⟩
  have enough := Grosu.distinct_count es ((List.range m).flatMap group) nd (fun e he => by
    have col : edgeColor e < m := by
      unfold edgeColor; split <;> omega
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr col,List.mem_filter.mpr ⟨he,beq_self_eq_true _⟩⟩)
  have bound := MoveCapacity.flat_bound group (List.range m) ms.length
    (fun i hi => upper _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
  rw [List.length_range] at bound
  refine ⟨ms,good.1,good.2,Nat.le_trans enough bound,?_⟩
  let ends (e : Fin m × Fin m) := [e.1,e.2]
  have unique (ts : List (Fin m × Fin m)) (apart : ts.Pairwise DisjointPegs)
      (ord : ∀ e ∈ ts, e.1 < e.2) : (ts.flatMap ends).Nodup := by
    induction ts with
    | nil => simp
    | cons e ts ih =>
      have skip (v) (part : v=e.1 ∨ v=e.2) : v ∉ ts.flatMap ends := by
        intro used
        obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp used
        have no := (List.pairwise_cons.mp apart).1 t ht
        have choice : v=t.1 ∨ v=t.2 := by simpa [ends] using hv
        rcases part with rfl | rfl <;> rcases choice with h | h
        · exact no.1 h
        · exact no.2.1 h
        · exact no.2.2.1 h
        · exact no.2.2.2 h
      have one := skip _ (Or.inl rfl)
      have two := skip _ (Or.inr rfl)
      have diff := Fin.ne_of_lt (ord e List.mem_cons_self)
      have tail := ih (List.pairwise_cons.mp apart).2 (fun u hu => ord u (List.mem_cons_of_mem _ hu))
      simpa [List.flatMap_cons,ends,List.nodup_cons,diff] using And.intro one (And.intro two tail)
  have size (ts : List (Fin m × Fin m)) : (ts.flatMap ends).length=2*ts.length := by
    induction ts with
    | nil => rfl
    | cons e ts ih => simp [ends,Nat.mul_succ] at ih ⊢; omega
  have cnt := Grosu.distinct_count (ms.flatMap ends) (List.finRange m)
    (unique ms good.2 (fun e he => oriented e (good.1.subset he))) (fun d _ => fin_mem d)
  simpa only [size,List.length_finRange] using cnt

/-- Sum over the consecutive peg counts a+1 through a+h. -/
def band (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => band f a h+f (a+h+1)

/-- The h additional peg counts pay for h towers on a pegs and at
least one credit for every edge of a graph with at most h(a+h) edges. -/
theorem matching_allowance (f : Nat → Nat) (a h : Nat) (two : 2 ≤ a)
    (rise : ∀ u, a ≤ u → f u+(u+1) ≤ f (u+1)) :
    h*f a+h*(a+h) ≤ band f a h := by
  have gain (j : Nat) : f a+j*(a+1) ≤ f (a+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have up := rise (a+j) (Nat.le_add_right _ _)
      rw [Nat.succ_mul,←Nat.add_assoc a j 1]
      omega
  induction h with
  | zero => simp [band]
  | succ h ih =>
    have up := gain (h+1)
    rw [←Nat.add_assoc a h 1] at up
    have spare : h ≤ h*a := by
      simpa using Nat.mul_le_mul_left h (show 1 ≤ a by omega)
    simp only [band,Nat.succ_mul,Nat.mul_add,Nat.mul_one] at up ⊢
    simp only [Nat.mul_add] at ih
    omega

def towerCharge (a : Nat) := a*a+a-1
def towerCapacityFive (a : Nat) := IntervalBound.tri a-2

/-- For a full transfer the single-move suffix disks have distinct
sources outside the two pegs of the largest disk's first move. -/
theorem tower_six (k n : Nat) : TowerLowerBound n (k+3) (6*n-towerCharge (k+3)) := by
  cases n with
  | zero => intro; intros; simp
  | succ n =>
    intro A D ad xs leg endOn
    let b := Fin.last n
    have pos := positive_changes (c := fun _ => A) (ks := xs) b (by rw [endOn]; exact ad)
    obtain ⟨m,mem,moved⟩ := List.countP_pos_iff.mp pos
    obtain ⟨pre,X,post,rfl,idle⟩ := first_disk_move b xs ⟨m,mem,by simpa using moved⟩
    have parts := (legalPath_append ..).mp leg
    have src := run_stationary (fun _ => A) b pre idle
    have ax : A ≠ X := by simpa [src] using parts.2.1.1
    let ds := (List.finRange b.val).map (belowIndex b)
    let ws := ds.filter (fun d => decide (movesOf [d] post=1))
    let board := place (finish A pre) b X
    have last : run board post=fun _ => D := by simpa [board,finish,run_append,run] using endOn
    have nd : ws.Nodup := (List.pairwise_map.mpr ((Grosu.ranks_sorted _).imp
      (fun {i j} lt => Fin.ne_of_lt (show belowIndex b i < belowIndex b j from lt)))).filter _
    have distinct : (ws.map board).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro d e hd he ne eq
      exact ne (Grosu.one_move_unique parts.2.2 eq (by rw [last])
        (of_decide_eq_true (List.mem_filter.mp hd).2) (of_decide_eq_true (List.mem_filter.mp he).2))
    obtain ⟨qs,sz,_,_,spec⟩ := MoveCapacity.other_pegs A X ax
    have count := Grosu.distinct_count _ qs distinct (fun u hu => by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
      have small : belowIndex b j < b := j.isLt
      exact (spec _).mpr (by simpa [board,place,Fin.ne_of_lt small,src] using parts.2.1.2 _ small))
    rw [List.length_map,sz] at count
    have h := six_at_cut A X b pre post idle leg (fun d => ⟨b,Nat.le_refl _,by simp [finish,endOn]⟩)
    change 6*(n+1) ≤ (belowMoves b pre).length+1+movesOf ds post+(k+3)*(k+3)+1+ws.length at h
    have l := belowMoves_length_le b pre
    have r : movesOf ds post ≤ post.length := List.countP_le_length
    simp only [List.length_append,List.length_cons,towerCharge,Nat.add_mul,Nat.mul_add,Nat.mul_one,
      Nat.one_mul] at h ⊢
    omega

theorem six_matching_allowance (a h : Nat) (two : 2 ≤ a) :
    h*towerCharge a+h*(a+h) ≤ band towerCharge a h := by
  apply matching_allowance _ _ _ two
  intro u hu
  simp only [towerCharge,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

theorem five_matching_allowance (a h : Nat) (two : 2 ≤ a) :
    h*towerCapacityFive a+h*(a+h) ≤ band towerCapacityFive a h := by
  apply matching_allowance _ _ _ two
  intro u hu
  have positive : 2 ≤ IntervalBound.tri u := by
    cases u with
    | zero => omega
    | succ u => rw [IntervalBound.tri_succ]; omega
  rw [towerCapacityFive,towerCapacityFive,IntervalBound.tri_succ]
  omega

private theorem change_one {q : Nat} (a b : Board 1 q) : Reach a b 1 := by
  by_cases same : a 0=b 0
  · have eq : a=b := funext (fun i => (Subsingleton.elim i 0) ▸ same)
    exact eq ▸ (Reach.refl a).weaken (by decide)
  · refine ⟨[(0,b 0)],⟨⟨same,fun i lt => False.elim (Nat.not_lt_zero _ lt)⟩,trivial⟩,?_,Nat.le_refl 1⟩
    funext i
    have eq : i=0 := Subsingleton.elim _ _
    simp [eq,run,place]

/-- Track x, then z while x visits the forbidden peg, then x again.
The two switching moves of x are omitted from the three segments.
If x moves at most once outside the visit and z at most once during
it, the new smallest disk costs at most five moves including setup. -/
theorem track_one_visit {k : Nat} (P : Fin (k+2)) (startPeg : Fin (k+1)) (x z : Fin n)
    (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (xb : ∀ d ∈ big, x < d) (zb : ∀ d ∈ big, z < d)
    (c₀ c₁ c₂ : Board n (k+2)) (pre mid post : List (Move n (k+2)))
    (lp : LegalPath c₀ pre) (lm : LegalPath c₁ mid) (ls : LegalPath c₂ post)
    (op : Throughout (OffPeg P ([x]++big)) c₀ pre)
    (om : Throughout (OffPeg P ([z]++big)) c₁ mid)
    (os : Throughout (OffPeg P ([x]++big)) c₂ post)
    (join₁ : onRemaining P big (run c₀ pre)=onRemaining P big c₁)
    (join₂ : onRemaining P big (run c₁ mid)=onRemaining P big c₂)
    (outer : movesOf [x] pre+movesOf [x] post ≤ 1) (inner : movesOf [z] mid ≤ 1) :
    Reach (joinRanks (j := 1) (fun _ => startPeg) (onRemaining P big c₀))
      (joinRanks (onRemaining P [x] (run c₂ post)) (onRemaining P big (run c₂ post)))
      (movesOf big pre+movesOf big mid+movesOf big post+5) := by
  have cross {d : Fin n} (small : ∀ e ∈ big, d < e) : ∀ a ∈ [d], ∀ e ∈ big, a < e := by
    intro a ha; exact (List.mem_singleton.mp ha) ▸ small
  have left := replay_middle P [x] big (by simp) sorted (cross xb) c₀ pre lp op
  have middle := replay_middle P [z] big (by simp) sorted (cross zb) c₁ mid lm om
  have right := replay_middle P [x] big (by simp) sorted (cross xb) c₂ post ls os
  rw [join₁] at left
  rw [join₂] at middle
  have setup := (change_one (fun _ => startPeg) (onRemaining P [x] c₀)).above_fixed (onRemaining P big c₀)
  have enter := (change_one (onRemaining P [x] (run c₀ pre)) (onRemaining P [z] c₁)).above_fixed (onRemaining P big c₁)
  have leave := (change_one (onRemaining P [z] (run c₁ mid)) (onRemaining P [x] c₂)).above_fixed (onRemaining P big c₂)
  exact (((((setup.trans left).trans enter).trans middle).trans leave).trans right).weaken (by omega)

end Hanoi.WaitingDisks
