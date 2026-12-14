import HanoiReplayVirtual

/-! Removing a shared disk from one arm and using its saved letter
to put the disk on a chosen peg in the preparation of the other arm. -/
namespace Hanoi.Replay.General.Virtual
open Essential Propagation

variable {p n r i t : Nat} {S T : List (Fin p)} {P Q A : Fin p}
  {a b : Arm p} {U V W : Word p} {c : Board n p}
  {xs ys : List (Move n p)} {X : Fin n → Prop}

/-- The preparation uses just S. The replay keeps a subsequence of W. -/
structure Prep (S : List (Fin p)) (a : Arm p) (W U V : Word p) : Prop where
  trace : a.w = U ++ V
  inside : Inside S U
  sub : V.Sublist W

theorem Prep.add {x : Arm p} {Z : Word p} (l : Prep S a W U V) (e : Extends S a x Z)
    (ne : P ≠ Q) (out : P ∉ S) (other : Q ∉ S) (off : Avoids P W) :
    Prepares x.size (Z.length+U.length) (Z++U) V W := by
  have eq : x.w = Z++U++V := by rw [e.trace,l.trace,List.append_assoc]
  have avoid : ∀ R, R ∉ S → Avoids R (Z++U) :=
    fun _ h => (e.inside _ h).append (l.inside _ h)
  exact ⟨l.sub,⟨_,_,x.legal,x.live,eq⟩,
    ⟨P,Q,ne,(avoid P out).append (off.sub l.sub),avoid Q other⟩,List.length_append⟩

theorem budget_price {credit : Nat} {S : List (Fin (i+5))} {P Q : Fin (i+5)} {a b : Arm (i+5)}
    {W Z U V L R : Word (i+5)}
    (prev : ∀ j, j ≤ t → Price (i+1) j)
    (ne : P ≠ Q) (out : P ∉ S) (other : Q ∉ S) (size : S.length = i+3)
    (off : Avoids P W) (away : Avoids Q Z)
    (l : Prep S a W U L) (r : Prep S b Z V R) (f : Budget S t a b credit)
    (budget : 2*2^(t+1)*n + U.length + V.length + credit ≤
      2*2^(t+1)*(a.size+b.size) + (W.length-L.length) + (Z.length-R.length)) :
    Paid (2^(t+1)) (charge (i+2) t) n W Z := by
  obtain ⟨x,y,B,C,hx,hy,cost⟩ := f
  rw [size,need] at cost
  exact prepared_pair_upto prev (l.add hx ne out other off)
    (r.add hy ne.symm other out away) (by omega)

/-- Keep all disks of X at their actual ranks relative to one another. -/
structure Retain (c : Board n p) (xs : List (Move n p)) (X : Fin n → Prop) (a : Arm p) : Prop where
  size : a.size = count X
  letters : a.w.Sublist (word c xs)
  len : a.w.length = work X xs
  slot : ∀ S A r, (∀ d, X d → d.val < r → c d ∉ S) →
    Avoids A (high r c xs) → Slot S A a.c a.xs

/-- In the absence of a slot each peg has to be reached by a disk
at least as large as some retained disk starting in the set. -/
def Sweeps (c : Board n p) (xs : List (Move n p)) (X : Fin n → Prop) (S : List (Fin p)) : Prop :=
  ∀ A ∈ S, ∃ d k, X d ∧ c d ∈ S ∧ X k ∧ d ≤ k ∧ AtPeg c xs k A

private theorem high_never (c : Board n p) (xs : List (Move n p))
    (never : ∀ j, r ≤ j.val → ¬AtPeg c xs j A) : Avoids A (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,high]
  | cons a xs ih =>
    have rest := ih (place c a.1 a.2) (fun i ge h => never i ge (atPeg_cons.mpr (.inr h)))
    simp only [high]
    split
    · exact rest
    next ge =>
      have miss := never a.1 (Nat.le_of_not_gt ge)
      have src : c a.1 ≠ A := fun h => miss (atPeg_cons.mpr (.inl h))
      have dst : a.2 ≠ A := fun h =>
        miss (atPeg_cons.mpr (.inr ⟨[],xs,rfl,by simp [run,place,h]⟩))
      exact (Avoids.single src dst).append rest

private theorem sweep_of_blocked {k : Nat} {f : Fin k → Fin n}
    {zs : List (Move k p)} (proj : Focus X f c xs zs)
    (mem : ∀ i, X (f i)) (ord : ∀ i j, i < j → f i < f j)
    (blocked : ∀ A ∈ T, ¬Slot T A (c ∘ f) zs) : Sweeps c xs X T := by
  intro A inT
  apply Classical.byContradiction
  intro no
  apply blocked A inT
  by_cases any : ∃ j, c (f j) ∈ T
  · obtain ⟨j,hit⟩ := any
    obtain ⟨_,⟨d,rfl,init⟩,least⟩ := least_witness
      (A := fun r => ∃ i, (i : Fin k).val = r ∧ c (f i) ∈ T) ⟨_,j,rfl,hit⟩
    refine ⟨d.val,Nat.le_of_lt d.isLt,
      fun i lt h => Nat.not_le_of_lt lt (least _ ⟨i,rfl,h⟩),high_never _ _ ?_⟩
    intro j ge touch
    have le : f d ≤ f j := by
      by_cases eq : d = j
      · subst j; exact Fin.le_refl _
      exact Fin.le_of_lt (ord d j (by omega))
    exact no ⟨_,_,mem d,init,mem j,le,(proj.obs j A).mpr touch⟩
  · exact ⟨k,Nat.le_refl _,fun j _ h => any ⟨j,h⟩,high_never _ _ (by intro i hi; omega)⟩

theorem retain_with (leg : LegalPath c xs) (hit : ∀ d, X d → Visits xs d) :
    ∃ a : Arm p, Retain c xs X a ∧
      ∀ T, (∀ A ∈ T, ¬Slot T A a.c a.xs) → Sweeps c xs X T := by
  obtain ⟨zs,f⟩ := focusRanks X leg
  have live (i) := f.hit i (hit _ (mem_ranks.mp (List.get_mem ..)))
  refine ⟨⟨_,_,zs,f.legal,live⟩,⟨rfl,f.letters,?_,?_⟩,fun _ =>
    sweep_of_blocked f (fun _ => mem_ranks.mp (List.get_mem ..))
      (order_get _ (ranks_sorted X))⟩
  · simpa only [Arm.w,length_word] using f.len
  intro S A r low guard
  by_cases any : ∃ i : Fin n, X i ∧ r ≤ i.val
  · obtain ⟨s,lt,h⟩ := rankCut X r any
    refine ⟨s,Nat.le_of_lt lt,?_,guard.sub (f.upper r s (fun i ge => (h i).mp ge))⟩
    intro i hi
    exact low _ (mem_ranks.mp (List.get_mem (ranks X) i))
      (Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt hi ((h i).mpr ge))
  · refine ⟨(ranks X).length,Nat.le_refl _,?_,
       guard.sub (f.upper _ _ (fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi)))⟩
    intro i _
    have inX := mem_ranks.mp (List.get_mem (ranks X) i)
    exact low _ inX (Nat.lt_of_not_ge fun ge => any ⟨_,inX,ge⟩)

theorem retain (leg : LegalPath c xs) (hit : ∀ d, X d → Visits xs d) :
    ∃ a : Arm p, Retain c xs X a := by
  obtain ⟨a,h,_⟩ := retain_with leg hit
  exact ⟨a,h⟩

theorem Retain.vacant (h : Retain c xs X a) (empty : ∀ d, X d → c d ∉ T) :
    Slot T A a.c a.xs := by
  apply h.slot T A n (fun d x _ => empty d x)
  rw [high_idle _ _ _ (by intro i ge; omega)]
  simp [Avoids]

theorem Retain.fixed (h : Retain c xs X a) (leg : LegalPath c xs)
    {d : Fin n} (idle : ¬Visits xs d) (low : ∀ j, X j → j < d → c j ∉ T) :
    Slot T (c d) a.c a.xs :=
  h.slot T _ d.val low (locked d (Nat.le_refl _) c xs leg idle)

private theorem some_peg (T : List (Fin p)) (room : 2 ≤ T.length) : ∃ A, A ∈ T := by
  cases T with
  | nil => simp at room
  | cons a as => exact ⟨a,List.mem_cons_self⟩

private theorem first {F : Fin n → Prop} (any : ∃ d, F d) :
    ∃ d, F d ∧ ∀ j, j < d → ¬F j := by
  obtain ⟨i,hi⟩ := any
  have ex : ∃ r, ∃ d : Fin n, d.val = r ∧ F d := ⟨_,i,rfl,hi⟩
  obtain ⟨_,⟨d,rfl,fd⟩,least⟩ := least_witness ex
  exact ⟨d,fd,fun j lt h => Nat.not_le_of_lt lt (least _ ⟨j,rfl,h⟩)⟩

theorem disjoint_ready (S : List (Fin p)) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (left : Retain c xs (Visits xs) a) (right : Retain c ys (Visits ys) b)
    (apart : ∀ d, Visits xs d → ¬Visits ys d) : Ready S a b := by
  intro T _ room
  by_cases any : ∃ d, c d ∈ T
  · obtain ⟨d,mem,low⟩ := first any
    refine ⟨c d,mem,?_⟩
    by_cases v : Visits xs d
    · exact .inr (right.fixed ly (apart d v) (fun j _ => low j))
    · exact .inl (left.fixed lx v (fun j _ => low j))
  obtain ⟨A,mem⟩ := some_peg T room
  exact ⟨A,mem,.inl (left.vacant (fun d _ z => any ⟨d,z⟩))⟩

theorem retain_all (leg : LegalPath c xs) :
    ∃ a : Arm p, Retain c xs (Visits xs) a ∧ a.w = word c xs := by
  obtain ⟨a,h⟩ := retain (X := Visits xs) leg (fun _ v => v)
  have total : work (Visits xs) xs = xs.length := by
    have split := work_split (xs := xs) (B := fun _ => False)
      (A := Visits xs) (fun _ _ h => h) (fun _ v => .inl v)
    simpa [work] using split
  exact ⟨a,h,h.letters.eq_of_length (by rw [h.len,total,length_word])⟩

/-- Common-peg preparations and disjoint projections. -/
def Assigned (S : List (Fin p)) (n : Nat) (W Z : Word p) : Prop :=
  ∃ (a b : Arm p) (U V L R : Word p), Prep S a W U L ∧ Prep S b Z V R ∧
    a.size+b.size = n ∧ U.length+V.length ≤ (W.length-L.length)+(Z.length-R.length) ∧
    Ready S a b

theorem Assigned.swap {Z : Word p} (h : Assigned S n W Z) : Assigned S n Z W := by
  obtain ⟨a,b,U,V,L,R,l,r,sz,len,ready⟩ := h
  refine ⟨b,a,V,U,R,L,r,l,by omega,by omega,?_⟩
  intro T sub room
  obtain ⟨A,mem,h⟩ := ready T sub room
  exact ⟨A,mem,h.symm⟩

theorem Assigned.paid {S : List (Fin (i+5))} {P Q : Fin (i+5)} {W Z : Word (i+5)}
    (h : Assigned S n W Z) (prev : ∀ j, j ≤ t → Price (i+1) j)
    (ne : P ≠ Q) (out : P ∉ S) (other : Q ∉ S) (size : S.length = i+3) (nd : S.Nodup)
    (off : Avoids P W) (away : Avoids Q Z) :
    Paid (2^(t+1)) (charge (i+2) t) n W Z := by
  obtain ⟨a,b,U,V,L,R,l,r,sz,len,ready⟩ := h
  exact budget_price (credit := 0) prev ne out other size off away l r (ready.fund nd t)
    (by rw [sz]; omega)

theorem disjoint (S : List (Fin p)) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (cover : ∀ d, Visits xs d ∨ Visits ys d) (apart : ∀ d, Visits xs d → ¬Visits ys d) :
    Assigned S n (word c xs) (word c ys) := by
  obtain ⟨a,l,x⟩ := retain_all lx
  obtain ⟨b,r,y⟩ := retain_all ly
  have eq := count_union cover
  rw [count_zero (A := fun j => Visits xs j ∧ Visits ys j) (fun i h => apart i h.1 h.2)] at eq
  exact ⟨a,b,[],[],_,_,⟨x,fun _ _ => by simp [Avoids],.refl _⟩,
    ⟨y,fun _ _ => by simp [Avoids],.refl _⟩,by rw [l.size,r.size,eq]; omega,
    by simp,disjoint_ready S lx ly l r apart⟩

/-- Peg carrying no disk strictly smaller than the distinguished one. -/
def Free (c : Board n p) (s : Fin n) (A : Fin p) : Prop :=
  ∀ j, j < s → c j ≠ A

variable {d : Fin n}

theorem free_shared (lx : LegalPath c xs) (ly : LegalPath c ys)
    (x : Visits xs d) (y : Visits ys d) (only : ∀ j, Visits xs j → Visits ys j → j = d) :
    Free c d (c d) := by
  intro j lt eq
  have moved (ms : List (Move n p)) (leg : LegalPath c ms) (v : Visits ms d) :
      Visits ms j := by
    apply Classical.byContradiction
    exact fun idle => (barrier j d lt c ms leg idle).1 eq.symm v
  exact Fin.ne_of_lt lt (only _ (moved _ lx x) (moved _ ly y))

/-- Move the shared disk in backward time onto A. -/
private theorem park (d : Fin n) (mem : A ∈ S) (origin : c d ∈ S)
    (free : Free c d A) (start : Free c d (c d)) :
    ∃ ms : List (Move n p), LegalPath (place c d A) ms ∧ run (place c d A) ms = c ∧
      Inside S (word (place c d A) ms) ∧ ms.length ≤ 1 ∧ ∀ j, Visits ms j → j = d := by
  by_cases same : c d = A
  · have eq : place c d A = c := by funext j; by_cases h : j=d <;> simp [place,h,same]
    exact ⟨[],trivial,eq,fun _ _ => by simp [word,Avoids],by simp,fun _ h => by simp [Visits] at h⟩
  have mv : Legal c (d,A) := ⟨same,fun j lt => ⟨start _ lt,free _ lt⟩⟩
  have ⟨back,last⟩ := undo _ _ mv
  refine ⟨[(d,c d)],⟨back,trivial⟩,last,?_,by simp,fun _ h => by simpa [Visits,eq_comm] using h⟩
  intro P out
  have a : A ≠ P := fun eq => out (eq ▸ mem)
  have b : c d ≠ P := fun eq => out (eq ▸ origin)
  simp [word,place,Avoids,edge]
  split <;> simp_all

/-- For the opposite arm choose a guard that precedes every ordinary
disk on a free common peg. The shared disk will be erased there. -/
def Anchor (c : Board n p) (S : List (Fin p)) (d : Fin n)
    (ys : List (Move n p)) : Prop :=
  ∃ A ∈ S, Free c d A ∧ ∃ r, Avoids A (high r c ys) ∧
    ∀ j, j ≠ d → c j ∈ S → Free c d (c j) → r ≤ j.val

theorem anchor (lx : LegalPath c xs) (ly : LegalPath c ys)
    (origin : c d ∈ S) (start : Free c d (c d))
    (only : ∀ j, Visits xs j → Visits ys j → j = d) :
    Anchor c S d ys ∨ Anchor c S d xs := by
  by_cases any : ∃ j, j ≠ d ∧ c j ∈ S ∧ Free c d (c j)
  · obtain ⟨j,⟨ne,mem,free⟩,least⟩ := first any
    have bound (k) (kd : k ≠ d) (ks : c k ∈ S) (kf : Free c d (c k)) : j.val ≤ k.val :=
      Nat.le_of_not_gt fun lt => least k lt ⟨kd,ks,kf⟩
    by_cases v : Visits xs j
    · have idle : ¬Visits ys j := fun w => ne (only j v w)
      exact .inl ⟨_,mem,free,_,locked j (Nat.le_refl _) _ _ ly idle,bound⟩
    · exact .inr ⟨_,mem,free,_,locked j (Nat.le_refl _) _ _ lx v,bound⟩
  refine .inl ⟨_,origin,start,n,?_,fun j ne mem free => False.elim (any ⟨j,ne,mem,free⟩)⟩
  rw [high_idle _ _ _ (by intro i ge; omega)]
  simp [Avoids]

private theorem parked_ready (ly : LegalPath c ys) (x : Visits xs d)
    {us : List (Move n p)} (vis : ∀ j, Visits us j → j = d)
    (leg : LegalPath (place c d A) (us++xs))
    (left : Retain (place c d A) (us++xs) (Visits (us++xs)) a)
    (right : Retain c ys (fun i => ¬ Visits xs i) b)
    (guard : Avoids A (high r c ys))
    (bound : ∀ j, j ≠ d → c j ∈ S → Free c d (c j) → r ≤ j.val)
    (only : ∀ j, Visits xs j → Visits ys j → j = d) :
    Ready S a b := by
  intro T sub room
  by_cases any : ∃ j, place c d A j ∈ T
  · obtain ⟨j,mem,least⟩ := first any
    by_cases jd : j = d
    · subst j
      refine ⟨A,by simpa [place] using mem,.inr (right.slot T A r ?_ guard)⟩
      intro i no lt atT
      have free : Free c d (c i) := by
        intro k kd eq
        exact least k kd (by simpa [place,Fin.ne_of_lt kd,eq] using atT)
      exact Nat.not_le_of_lt lt (bound i (fun e => no (e.symm ▸ x)) (sub atT) free)
    have same : place c d A j = c j := by simp [place,jd]
    refine ⟨place c d A j,mem,?_⟩
    by_cases v : Visits xs j
    · rw [same]
      refine .inr (right.fixed ly (fun w => jd (only _ v w)) ?_)
      intro k no lt h
      have kd : k ≠ d := fun e => no (e.symm ▸ x)
      exact least k lt (by simpa [place,kd] using h)
    · have idle : ¬ Visits (us++xs) j :=
        fun h => jd (vis j (((visits_append ..).mp h).resolve_right v))
      exact .inl (left.fixed leg idle (fun k _ => least k))
  obtain ⟨B,mem⟩ := some_peg T room
  exact ⟨B,mem,.inl (left.vacant (fun j _ h => any ⟨j,h⟩))⟩

theorem assigned_of_anchor (lx : LegalPath c xs) (ly : LegalPath c ys)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) (x : Visits xs d) (y : Visits ys d)
    (origin : c d ∈ S) (start : Free c d (c d)) (target : Anchor c S d ys)
    (only : ∀ j, Visits xs j → Visits ys j → j = d) :
    Assigned S n (word c xs) (word c ys) := by
  obtain ⟨A,mem,free,r,guard,bound⟩ := target
  obtain ⟨us,path,last,inside,len,vis⟩ := park d mem origin free start
  have leg : LegalPath (place c d A) (us++xs) :=
    (legalPath_append ..).mpr ⟨path,by rwa [last]⟩
  obtain ⟨a,l,eq⟩ := retain_all leg
  rw [word_append,last] at eq
  obtain ⟨b,h⟩ := retain (X := fun j => ¬ Visits xs j) ly
    (fun j no => (cover j).resolve_left no)
  refine ⟨a,b,word (place c d A) us,[],word c xs,b.w,⟨eq,inside,.refl _⟩,
    ⟨rfl,fun _ _ => by simp [Avoids],h.letters⟩,?_,?_,
    parked_ready ly x vis leg l h guard bound only⟩
  · have e : count (Visits (us++xs)) = count (Visits xs) := by
      apply count_congr
      intro i
      rw [visits_append]
      exact ⟨fun v => v.elim (fun w => (vis i w).symm ▸ x) id,Or.inr⟩
    rw [l.size,h.size,e,count_compl]
  · have split := work_split (A := Visits xs) (B := fun j => ¬Visits xs j)
      (xs := ys) (fun _ a b => b a) (fun i _ => Classical.em _)
    have paid : 0 < work (Visits xs) ys := by
      classical
      obtain ⟨m,hm,e⟩ := y
      exact List.countP_pos_iff.mpr ⟨m,hm,by simp [e,x]⟩
    rw [h.len,length_word,length_word c ys,List.length_nil]
    omega

theorem one_shared (lx : LegalPath c xs) (ly : LegalPath c ys)
    (cover : ∀ j, Visits xs j ∨ Visits ys j) (x : Visits xs d) (y : Visits ys d)
    (origin : c d ∈ S) (only : ∀ j, Visits xs j → Visits ys j → j = d) :
    Assigned S n (word c xs) (word c ys) := by
  have start := free_shared lx ly x y only
  rcases anchor lx ly origin start only with right | left
  · exact assigned_of_anchor lx ly cover x y origin start right only
  · exact (assigned_of_anchor ly lx (fun j => (cover j).symm) y x origin start left
      (fun j a b => only j b a)).swap

end Hanoi.Replay.General.Virtual

namespace Hanoi.Replay.General
open Essential Virtual

/-- At most one shared disk suffices at every peg count from five on.
The only input is the price up to this slope on one fewer peg. -/
theorem at_most_one {i n t : Nat} {c : Board n (i+5)} {xs ys : List (Move n (i+5))}
    {P Q : Fin (i+5)} (prev : ∀ j, j ≤ t → Price (i+1) j)
    (ne : P ≠ Q) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (ox : Avoids P (word c xs)) (oy : Avoids Q (word c ys))
    (cover : ∀ d, Visits xs d ∨ Visits ys d)
    (few : count (fun d => Visits xs d ∧ Visits ys d) ≤ 1) :
    Paid (2^(t+1)) (charge (i+2) t) n (word c xs) (word c ys) := by
  obtain ⟨S,sz,nd,out,spec⟩ := MoveCapacity.other_pegs (p := i+3) P Q ne
  have other : Q ∉ S := fun h => ((spec Q).mp h).2 rfl
  suffices done : Assigned S n (word c xs) (word c ys) from
    done.paid prev ne out other sz nd ox oy
  by_cases any : ∃ d, Visits xs d ∧ Visits ys d
  · obtain ⟨d,x,y⟩ := any
    refine one_shared lx ly cover x y ((spec _).mpr ⟨ox.start x,oy.start y⟩) ?_
    intro j a b
    apply Classical.byContradiction
    intro diff
    have two := count_at_least_two (A := fun h => Visits xs h ∧ Visits ys h)
      ⟨a,b⟩ ⟨x,y⟩ diff
    omega
  exact disjoint S lx ly cover (fun j a b => any ⟨j,a,b⟩)

end Hanoi.Replay.General
