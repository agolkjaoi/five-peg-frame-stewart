import HanoiReplayFinite

/-! Simultaneous virtual towers on a set of common pegs.
Insert the new ranks between the low and high groups, leave them
stationary during the real arm, and activate them only in the prefix. -/
namespace Hanoi.Replay.General.Virtual
open Essential Propagation

variable {p r m n k s t : Nat} {A : Fin p} {S T : List (Fin p)}

def Inside (S : List (Fin p)) (w : Word p) : Prop :=
  ∀ P, P ∉ S → Avoids P w

def Clear (c : Board n p) (S : List (Fin p)) (r : Nat) : Prop :=
  ∀ i, (i : Fin n).val < r → c i ∉ S

def Slot (S : List (Fin p)) (A : Fin p) (c : Board n p) (xs : List (Move n p)) : Prop :=
  ∃ r, r ≤ n ∧ Clear c S r ∧ Avoids A (high r c xs)

private theorem high_sub_high {r s : Nat} (rs : r ≤ s) (c : Board n p) (xs : List (Move n p)) :
    (high s c xs).Sublist (high r c xs) := by
  induction xs generalizing c with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [high]
    split <;> split
    · exact ih _
    · exact .cons _ (ih _)
    · omega
    · exact .cons₂ _ (ih _)

private theorem first_rank (c : Board n p) (S : List (Fin p)) :
    ∃ r, r ≤ n ∧ Clear c S r ∧ ∀ u, u ≤ n → Clear c S u → u ≤ r := by
  by_cases any : ∃ j, c j ∈ S
  · obtain ⟨j,hj⟩ := any
    have ex : ∃ u, ∃ i : Fin n, i.val = u ∧ c i ∈ S := ⟨_,j,rfl,hj⟩
    obtain ⟨_,⟨i,rfl,hi⟩,least⟩ := least_witness ex
    exact ⟨_,Nat.le_of_lt i.isLt,fun b lt hb => Nat.not_lt_of_ge (least _ ⟨b,rfl,hb⟩) lt,
      fun u _ clear => Nat.le_of_not_gt fun h => clear i h hi⟩
  exact ⟨n,Nat.le_refl _,fun i _ h => any ⟨i,h⟩,fun _ le _ => le⟩

/-- The insertion only increases ranks at and above the cut. All
earlier high-word projections are literally preserved. -/
private theorem embed (lo : Board r p) (hi : Board m p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack lo hi) xs)
    (off : Avoids A (high r (stack lo hi) xs)) (k : Nat) :
    ∃ ys : List (Move (r+(k+m)) p),
      LegalPath (stack lo (stack (fun _ : Fin k => A) hi)) ys ∧
      word (stack lo (stack (fun _ : Fin k => A) hi)) ys = word (stack lo hi) xs ∧
      (∀ s, s ≤ r → high s (stack lo (stack (fun _ : Fin k => A) hi)) ys =
        high s (stack lo hi) xs) ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) → Visits ys (i.castAdd (k+m))) ∧
      (∀ i : Fin m, Visits xs (Fin.natAdd r i) → Visits ys (Fin.natAdd r (Fin.natAdd k i))) := by
  induction xs generalizing lo hi with
  | nil => exact ⟨[],trivial,rfl,fun _ _ => rfl,fun _ h => by simp [Visits] at h,
      fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left,legal_left] at leg
      simp [high,place_left] at off
      obtain ⟨ys,ly,w,h,l,u⟩ := ih _ _ leg.2 off
      refine ⟨(i.castAdd (k+m),b)::ys,?_,?_,?_,?_,?_⟩
      · simpa only [LegalPath,legal_left,place_left] using And.intro leg.1 ly
      · simp only [word,stack_left,place_left,w]
      · intro s le
        simp only [high,Fin.coe_castAdd,place_left,stack_left,h s le]
      · intro j hit
        rw [visits_cons] at hit ⊢
        exact hit.imp (by simp [Fin.ext_iff]) (l j)
      · intro j hit
        rw [visits_cons] at hit ⊢
        exact .inr (u j (hit.resolve_left (by simp [Fin.ext_iff]; omega)))
    | right i =>
      rw [place_right,legal_right] at leg
      have no : ¬ (Fin.natAdd r i).val < r := by simp
      simp only [high,no,if_false,place_right,stack_right] at off
      obtain ⟨ys,ly,w,h,l,u⟩ := ih _ _ leg.2 off.step.2
      refine ⟨(Fin.natAdd r (Fin.natAdd k i),b)::ys,?_,?_,?_,?_,?_⟩
      · simp only [LegalPath,legal_right,stack_right,place_right]
        exact ⟨⟨⟨leg.1.1,fun _ => ⟨off.step.1.1.symm,off.step.1.2.symm⟩⟩,leg.1.2⟩,ly⟩
      · simp only [word,stack_right,place_right,w]
      · intro s le
        have a : ¬ (Fin.natAdd r i).val < s := by omega
        have b' : ¬ (Fin.natAdd r (Fin.natAdd k i)).val < s := by simp; omega
        simp only [high,a,b',if_false,place_right,stack_right,h s le]
      · intro j hit
        rw [visits_cons] at hit ⊢
        exact .inr (l j (hit.resolve_left (by simp [Fin.ext_iff]; omega)))
      · intro j hit
        rw [visits_cons] at hit ⊢
        exact hit.imp (by simp [Fin.ext_iff]) (u j)

private theorem lift_prefix (lo : Board r p) (v : Board k p) (hi : Board m p)
    (xs : List (Move k p)) (leg : LegalPath v xs)
    (clear : Clear lo S r) (inside : Inside S (word v xs)) :
    ∃ ys, LegalPath (stack lo (stack v hi)) ys ∧
      run (stack lo (stack v hi)) ys = stack lo (stack (run v xs) hi) ∧
      word (stack lo (stack v hi)) ys = word v xs ∧
      ∀ i : Fin k, Visits xs i → Visits ys (Fin.natAdd r (i.castAdd m)) := by
  induction xs generalizing v with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,B⟩ := a
    obtain ⟨ys,ly,last,w,hit⟩ := ih _ leg.2 (fun P miss => (inside P miss).step.2)
    refine ⟨(Fin.natAdd r (i.castAdd m),B)::ys,?_,?_,?_,?_⟩
    · simp only [LegalPath,legal_right,legal_left,stack_left,place_right,place_left]
      refine ⟨⟨leg.1,fun j => ?_⟩,ly⟩
      have h := (inside (lo j) (clear _ j.isLt)).step.1
      exact ⟨h.1.symm,h.2.symm⟩
    · simp only [run,place_right,place_left,last]
    · simp only [word,stack_right,stack_left,place_right,place_left,w]
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp (fun e => congrArg (fun a : Fin k => Fin.natAdd r (a.castAdd m)) e) (hit j)

structure Arm (p : Nat) where
  size : Nat
  c : Board size p
  xs : List (Move size p)
  legal : LegalPath c xs
  live : ∀ i, Visits xs i

abbrev Arm.w (a : Arm p) := word a.c a.xs

structure Extends (S : List (Fin p)) (a b : Arm p) (U : Word p) : Prop where
  trace : b.w = U ++ a.w
  inside : Inside S U
  slots : ∀ T : List (Fin p), S ⊆ T → ∀ P, P ∉ S → Slot T P a.c a.xs → Slot T P b.c b.xs

variable {a b d : Arm p} {U V : Word p}

theorem Extends.refl (a : Arm p) (S : List (Fin p)) : Extends S a a [] :=
  ⟨rfl,fun _ _ => by simp [Avoids],fun _ _ _ _ h => h⟩

theorem Extends.mono (e : Extends S a b U) (sub : S ⊆ T) : Extends T a b U :=
  ⟨e.trace,fun P out => e.inside P (fun h => out (sub h)),
    fun Z tz P out => e.slots Z (fun _ h => tz (sub h)) P (fun h => out (sub h))⟩

theorem Extends.trans (e : Extends S a b U) (f : Extends S b d V) : Extends S a d (V++U) :=
  ⟨by rw [f.trace,e.trace,List.append_assoc],fun P out =>
     (f.inside P out).append (e.inside P out),
   fun T sub P out h => f.slots T sub P out (e.slots T sub P out h)⟩

private theorem insert_at (lo : Board r p) (hi : Board m p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack lo hi) xs)
    (live : ∀ i, Visits xs i) (clear : Clear (stack lo hi) S r)
    (maximal : ∀ u, u ≤ r+m → Clear (stack lo hi) S u → u ≤ r)
    (off : Avoids A (high r (stack lo hi) xs)) (v : Board k p) (ms : List (Move k p))
    (path : LegalPath v ms) (last : run v ms = fun _ => A) (all : ∀ i, Visits ms i)
    (inside : Inside S (word v ms)) :
    ∃ b : Arm p, Extends S ⟨_,_,xs,leg,live⟩ b (word v ms) ∧ b.size = r+m+k := by
  have small : Clear lo S r := fun i lt => by simpa using clear (i.castAdd m) lt
  obtain ⟨us,lu,finish,letters,visit⟩ := lift_prefix lo v hi ms path small inside
  rw [last] at finish
  obtain ⟨ys,ly,w,h,l,u⟩ := embed lo hi xs leg off k
  let c := stack lo (stack v hi)
  have legal : LegalPath c (us++ys) :=
    (legalPath_append ..).mpr ⟨lu,by rw [show run c us = _ from finish]; exact ly⟩
  have hits (i : Fin (r+(k+m))) : Visits (us++ys) i := by
    rw [visits_append]
    induction i using Fin.addCases with
    | left i => exact .inr (l i (live _))
    | right i =>
      induction i using Fin.addCases with
      | left i => exact .inl (visit i (all _))
      | right i => exact .inr (u i (live _))
  refine ⟨⟨_,c,us++ys,legal,hits⟩,⟨?_,inside,?_⟩,by dsimp; omega⟩
  · change word (stack lo (stack v hi)) (us++ys) = _
    rw [word_append,letters,finish,w]
  · intro T sub P out slot
    obtain ⟨s,sm,sc,guard⟩ := slot
    have le := maximal s sm (fun i lt z => sc i lt (sub z))
    refine ⟨s,by dsimp; omega,?_,?_⟩
    · intro i lt
      change Fin (r+(k+m)) at i
      induction i using Fin.addCases with
      | left i =>
        change stack lo (stack v hi) (i.castAdd (k+m)) ∉ T
        simpa using sc (i.castAdd m) lt
      | right i => simp at lt; omega
    · change Avoids P (high s (stack lo (stack v hi)) (us++ys))
      rw [high_append,finish,h s le]
      exact ((inside P out).sub (by rw [← letters]; exact high_sub ..)).append guard

theorem insert (a : Arm p) (slot : Slot S A a.c a.xs)
    (v : Board k p) (ms : List (Move k p)) (path : LegalPath v ms)
    (last : run v ms = fun _ => A) (all : ∀ i, Visits ms i) (inside : Inside S (word v ms)) :
    ∃ b : Arm p, Extends S a b (word v ms) ∧ b.size = a.size+k := by
  obtain ⟨n,c,xs,leg,live⟩ := a
  change Slot S A c xs at slot
  obtain ⟨u,un,cu,guard⟩ := slot
  obtain ⟨r,rn,clear,maximal⟩ := first_rank c S
  have off := guard.sub (high_sub_high (maximal u un cu) c xs)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le rn
  obtain ⟨lo,hi,rfl⟩ : ∃ (lo : Board r p) (hi : Board m p), c = stack lo hi :=
    ⟨lower c,upper c,(stack_lower_upper c).symm⟩
  exact insert_at lo hi xs leg live clear maximal off v ms path last all inside

/-- Deficit on the remaining common pegs, including the two-peg endpoint. -/
def need (t : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2*2^(t+1)-1
  | i+3 => K i (t+1)

private theorem height_pos (i t : Nat) : 0 < start i (t+1) := by
  induction i with
  | zero => rw [start]; omega
  | succ i ih => rw [start]; omega

private theorem gain (i t l : Nat) (cost : 2*l ≤ base i (t+3)+1) :
    need t (i+3) + l ≤ 2*2^(t+1)*start i (t+3) + need t (i+2) := by
  have step' : need t (i+3) = 2*K i t + i + 2 + need t (i+2) := by
    rw [need,step]
    cases i with
    | zero =>
      rw [charge,need]
      have := Nat.two_pow_pos (t+1)
      omega
    | succ j =>
      rw [charge,show j+1+2=j+3 by omega,need]
      omega
  have eq := exact_constant i t
  rw [scale] at eq
  rw [step',Nat.mul_assoc 2]
  omega

private theorem activate (i t : Nat) :
    ∃ (P : Fin (i+3)) (ms : List (Move (start i (t+3)) (i+3))),
      LegalPath (fun _ => P) ms ∧ (∀ j, Visits ms j) ∧
      2*ms.length ≤ base i (t+3)+1 := by
  have pos := height_pos i (t+2)
  have price : distance i (start i (t+3)) ≤ base i (t+3) := by
    have plan := cell_plan i (t+3) 0 (Nat.zero_le _)
    simpa [cost] using (distance_spec _ _).2 _ plan.transfer
  generalize start i (t+3) = h at price pos ⊢
  cases h with
  | zero => omega
  | succ k =>
    obtain ⟨P,Q,xs,ne,ev,len⟩ := evacuation_at_distance i k
    obtain ⟨ys,ly,last,sz⟩ := lift_over_base _ P xs ev.legal
    have tower : withBase (n := k) (fun _ => P) P = fun _ => P := by
      funext d; exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase]) d
    rw [tower] at ly last
    let b := Fin.last k
    have mv : Legal (run (fun _ => P) ys) (b,Q) := by
      rw [last]
      refine ⟨by simpa [b,withBase] using ne,?_⟩
      intro d lt
      let j : Fin k := ⟨d.val,lt⟩
      have eq : d = j.castSucc := rfl
      rw [eq]
      simpa [b,withBase] using ev.evacuated j
    refine ⟨P,ys++[(b,Q)],(legalPath_append ..).mpr ⟨ly,mv,trivial⟩,?_,by simp; omega⟩
    intro j
    rw [visits_append]
    by_cases e : j = b
    · exact .inr ⟨_,List.mem_cons_self,e.symm⟩
    left
    apply Classical.byContradiction
    intro miss
    have fixed := run_stationary (fun _ => P) j ys (fun a ha he => miss ⟨_,ha,he⟩)
    have lt : j < b := by simp [b,Fin.lt_def,Fin.ext_iff] at *; omega
    apply (mv.2 j lt).1
    rw [fixed,last]
    simp [b,withBase]

private theorem small_tower (h t : Nat) (room : 2 ≤ h) :
    ∃ (k : Nat) (P : Fin h) (ms : List (Move k h)),
      LegalPath (fun _ => P) ms ∧ (∀ j, Visits ms j) ∧
      need t h + ms.length ≤ 2*2^(t+1)*k + need t (h-1) := by
  match h with
  | 2 =>
    refine ⟨1,0,[(0,1)],?_,fun j => ⟨_,List.mem_cons_self,by simp; omega⟩,?_⟩
    · simp [LegalPath,Legal]
    · have := Nat.two_pow_pos (t+1)
      simp [need]; omega
  | i+3 =>
    obtain ⟨P,ms,legal,live,cost⟩ := activate i t
    exact ⟨_,P,ms,legal,live,gain i t _ cost⟩
  | 0 | 1 => omega

private theorem place_source (nd : S.Nodup) (mem : A ∈ S) (P : Fin S.length) :
    ∃ f : Fin S.length → Fin p, (∀ i j, f i = f j → i=j) ∧ f P = A ∧ ∀ i, f i ∈ S := by
  obtain ⟨s,rfl⟩ := List.mem_iff_get.mp mem
  let g := fun i => if i = P then s else if i = s then P else i
  have inv (i) : g (g i) = i := by
    by_cases h : P = s
    · subst s; by_cases e : i=P <;> simp [g,e]
    · by_cases e : i=P <;> by_cases k : i=s <;> simp_all [g,Ne.symm h]
  have ord (i j : Fin S.length) (lt : i < j) : S.get i ≠ S.get j :=
    List.pairwise_iff_getElem.mp (show S.Pairwise (· ≠ ·) from nd) _ _ i.isLt j.isLt lt
  refine ⟨S.get ∘ g,?_,by simp [g],fun _ => List.get_mem ..⟩
  intro i j eq
  have same : g i = g j := by
    by_cases h : g i < g j
    · exact False.elim (ord _ _ h eq)
    by_cases k : g j < g i
    · exact False.elim (ord _ _ k eq.symm)
    omega
  simpa only [inv] using congrArg g same

theorem plant (a : Arm p) (t : Nat) (nd : S.Nodup) (mem : A ∈ S) (room : 2 ≤ S.length)
    (slot : Slot S A a.c a.xs) :
    ∃ (b : Arm p) (U : Word p) (k : Nat), Extends S a b U ∧ b.size = a.size+k ∧
      need t S.length + U.length ≤ 2*2^(t+1)*k + need t (S.length-1) := by
  obtain ⟨k,P,ms,path,all,cost⟩ := small_tower S.length t room
  obtain ⟨back,leg,last,w,v⟩ := backwards _ _ path
  obtain ⟨f,inj,first,into⟩ := place_source nd mem P
  obtain ⟨us,lu,last',letters,vis⟩ := relabel f (fun _ => True)
    (fun i j _ _ => inj i j) _ _ leg (fun _ => trivial) (fun _ _ => trivial)
  rw [last] at last'
  have terminal : f ∘ (fun _ : Fin k => P) = fun _ => A := by funext _; exact first
  rw [terminal] at last'
  have inside : Inside S (word (f ∘ run (fun _ => P) ms) us) := by
    rw [letters]
    intro Q out e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    have l : f x.1 ≠ Q := fun h => out (h ▸ into _)
    have r : f x.2 ≠ Q := fun h => out (h ▸ into _)
    unfold renameEdge edge
    split <;> simp only <;> exact (by first | exact ⟨l,r⟩ | exact ⟨r,l⟩)
  obtain ⟨b,ext,sz⟩ := insert a slot _ _ lu last' (fun i => vis i ((v i).mpr (all _))) inside
  exact ⟨b,_,_,ext,sz,by rwa [letters,List.length_map,w,List.length_reverse,length_word]⟩

/-- At least one arm admits the next virtual tower on every remaining
set of common pegs. The two arms may have different rank assignments. -/
def Ready (S : List (Fin p)) (a b : Arm p) : Prop :=
  ∀ T : List (Fin p), T ⊆ S → 2 ≤ T.length →
    ∃ A ∈ T, Slot T A a.c a.xs ∨ Slot T A b.c b.xs

def Budget (S : List (Fin p)) (t : Nat) (a b : Arm p) (credit : Nat) : Prop :=
  ∃ (x y : Arm p) (U V : Word p), Extends S a x U ∧ Extends S b y V ∧
    2*2^(t+1)*(a.size+b.size)+need t S.length+U.length+V.length ≤
      2*2^(t+1)*(x.size+y.size)+credit

abbrev Funded (S : List (Fin p)) (t : Nat) (a b : Arm p) := Budget S t a b 0

variable {credit : Nat}

theorem Budget.swap (h : Budget S t a b credit) : Budget S t b a credit := by
  obtain ⟨x,y,U,V,l,r,cost⟩ := h
  exact ⟨y,x,V,U,r,l,by rw [Nat.add_comm b.size,Nat.add_comm y.size]; omega⟩

theorem Budget.more (nd : S.Nodup) (room : 2 ≤ S.length) (mem : A ∈ S)
    (slot : Slot S A a.c a.xs) (h : Budget (S.erase A) t a b credit) :
    Budget S t a b credit := by
  obtain ⟨x,y,U,V,l,r,cost⟩ := h
  have next := l.slots S List.erase_subset A nd.not_mem_erase slot
  obtain ⟨z,W,k,e,sz,price⟩ := plant x t nd mem room next
  refine ⟨z,y,W++U,V,(l.mono List.erase_subset).trans e,r.mono List.erase_subset,?_⟩
  rw [List.length_erase_of_mem mem] at cost
  rw [List.length_append,sz]
  simp only [Nat.mul_add] at cost ⊢
  omega

/-- A residual set of pegs on which neither arm can take the next tower.
The unused budget is insufficient even after all preceding gains. -/
def Residue (S : List (Fin p)) (t : Nat) (a b : Arm p) (credit : Nat) : Prop :=
  ∃ T : List (Fin p), T ⊆ S ∧ T.Nodup ∧ 2 ≤ T.length ∧ credit < need t T.length ∧
    ∀ A ∈ T, ¬Slot T A a.c a.xs ∧ ¬Slot T A b.c b.xs

theorem residue_of_failure {S : List (Fin p)} (nd : S.Nodup)
    (fail : ¬Budget S t a b credit) : Residue S t a b credit := by
  have short : credit < need t S.length := by
    apply Nat.lt_of_not_ge
    intro enough
    exact fail ⟨a,b,[],[],Extends.refl ..,Extends.refl ..,by simp; omega⟩
  have room : 2 ≤ S.length := by
    by_cases hi : 2 ≤ S.length
    · exact hi
    rcases (show S.length = 0 ∨ S.length = 1 by omega) with e | e <;> simp [e,need] at short
  by_cases slot : ∃ A ∈ S, Slot S A a.c a.xs ∨ Slot S A b.c b.xs
  · obtain ⟨A,mem,which⟩ := slot
    have rest : ¬Budget (S.erase A) t a b credit := by
      intro h
      rcases which with l | r
      · exact fail (h.more nd room mem l)
      · exact fail (h.swap.more nd room mem r).swap
    obtain ⟨T,sub,tail⟩ := residue_of_failure (nd.erase A) rest
    exact ⟨T,fun _ x => List.erase_subset (sub x),tail⟩
  · exact ⟨S,fun _ h => h,nd,room,short,fun A mem =>
      ⟨fun l => slot ⟨A,mem,.inl l⟩,fun r => slot ⟨A,mem,.inr r⟩⟩⟩
termination_by S.length
decreasing_by rw [List.length_erase_of_mem mem]; omega

theorem Ready.fund (h : Ready S a b) (nd : S.Nodup) (t : Nat) : Funded S t a b := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨T,sub,_,room,_,miss⟩ := residue_of_failure nd fail
  obtain ⟨A,mem,l|r⟩ := h T sub room
  · exact (miss A mem).1 l
  · exact (miss A mem).2 r

end Hanoi.Replay.General.Virtual
