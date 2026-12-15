import HanoiReplaySwitch
import HanoiReplayGates

/-!
Copying a prefix across a switch, with a chosen subset of low disks.
Deleted ranks are first parked on an unused peg to keep the original
indices. They will be projected out before the asymmetric estimate.
-/
namespace Hanoi.Replay.Switch
open Essential

variable {n p r : Nat} {c d : Board n p} {P Q B : Fin p}
    {xs ys pre mid post : List (Move n p)} {S J : Fin n → Prop}

noncomputable def park (S : Fin n → Prop) (P : Fin p) (c : Board n p) : Board n p := by
  classical
  exact fun i => if S i then c i else P

noncomputable def pick (S : Fin n → Prop) (xs : List (Move n p)) := by
  classical
  exact xs.filter (fun a => decide (S a.1))

theorem picked (S : Fin n → Prop) (xs : List (Move n p)) (i : Fin n) :
    Visits (pick S xs) i ↔ S i ∧ Visits xs i := by
  classical
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,h⟩ := List.mem_filter.mp ha
    exact ⟨of_decide_eq_true h,_,m,rfl⟩
  · rintro ⟨h,a,ha,rfl⟩
    exact ⟨_,List.mem_filter.mpr ⟨ha,decide_eq_true h⟩,rfl⟩

theorem pick_length (S : Fin n → Prop) (xs : List (Move n p)) :
    (pick S xs).length = work S xs := by
  simp [pick,work,List.countP_eq_length_filter]

/-- The actual edge word of a projection. Sources are read before deletion. -/
noncomputable def letters (S : Fin n → Prop) (c : Board n p) :
    List (Move n p) → Word p
  | [] => []
  | a::as => by
    classical
    exact if S a.1 then edge (c a.1) a.2 :: letters S (place c a.1 a.2) as
      else letters S (place c a.1 a.2) as

theorem letters_sub (S : Fin n → Prop) (c : Board n p) (xs : List (Move n p)) :
    (letters S c xs).Sublist (word c xs) := by
  induction xs generalizing c with
  | nil => exact .slnil
  | cons a xs ih =>
    rw [letters,word]
    split
    · exact .cons₂ _ (ih _)
    · exact .cons _ (ih _)

theorem letters_high (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    letters (fun i => r ≤ i.val) c xs = high r c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : r ≤ a.1.val
    · simp [letters,high,h,Nat.not_lt_of_le h,ih]
    · simp [letters,high,h,Nat.lt_of_not_ge h,ih]

theorem letters_off (upper : Avoids P (high r c xs))
    (low : ∀ i, S i → i.val < r → Visits xs i → ¬AtPeg c xs i P) :
    Avoids P (letters S c xs) := by
  induction xs generalizing c with
  | nil => simp [letters,Avoids]
  | cons a xs ih =>
    have tail : Avoids P (high r (place c a.1 a.2) xs) := by
      rw [high] at upper
      split at upper
      · exact upper
      · exact upper.step.2
    have rest := ih tail (fun i si lt v touch =>
      low i si lt ((visits_cons ..).mpr (.inr v)) (atPeg_cons.mpr (.inr touch)))
    rw [letters]
    split
    · next sa =>
        by_cases lt : a.1.val < r
        · have no := low a.1 sa lt ⟨_,List.mem_cons_self,rfl⟩
          have l : c a.1 ≠ P := fun e => no (atPeg_cons.mpr (.inl e))
          have z : a.2 ≠ P := fun e => no (atPeg_cons.mpr
            (.inr ⟨[],xs,rfl,by simp [run,place,e]⟩))
          exact (Avoids.single l z).append rest
        · rw [high,if_neg lt] at upper
          exact (Avoids.single upper.step.1.1 upper.step.1.2).append rest
    · exact rest

/-- Parking need only avoid the *retained* letters. In particular a
deleted disk may have visited the parking peg in the original path. -/
theorem project_kept (leg : LegalPath c xs)
    (agree : ∀ i, S i → d i = c i)
    (clear : ∀ i, ¬S i → Avoids (d i) (letters S c xs)) :
    LegalPath d (pick S xs) ∧ word d (pick S xs) = letters S c xs ∧
      ∀ i, S i → run d (pick S xs) i = run c xs i := by
  classical
  induction xs generalizing c d with
  | nil => exact ⟨trivial,rfl,agree⟩
  | cons a xs ih =>
    rw [letters] at clear ⊢
    by_cases sa : S a.1
    · simp only [if_pos sa] at clear ⊢
      have src := agree a.1 sa
      have ok : Legal d a := by
        refine ⟨by rw [src]; exact leg.1.1,?_⟩
        intro i lt
        rw [src]
        by_cases si : S i
        · rw [agree i si]; exact leg.1.2 i lt
        exact ⟨(clear i si).step.1.1.symm,(clear i si).step.1.2.symm⟩
      have next (i) (si : S i) :
          place d a.1 a.2 i = place c a.1 a.2 i := by simp [place,agree i si]
      obtain ⟨l,e,h⟩ := ih leg.2 next (fun i no => by
        have ne : i ≠ a.1 := fun e => no (e ▸ sa)
        simpa only [place,if_neg ne] using (clear i no).step.2)
      rw [show pick S (a::xs) = a :: pick S xs by simp [pick,sa],word,src,e]
      exact ⟨⟨ok,l⟩,rfl,h⟩
    · simp only [if_neg sa] at clear ⊢
      rw [show pick S (a::xs) = pick S xs by simp [pick,sa]]
      exact ih leg.2 (fun i si => by
        have ne : i ≠ a.1 := fun e => sa (e ▸ si)
        simp [place,ne,agree i si]) clear

theorem parked (leg : LegalPath c xs) (off : Avoids P (letters S c xs)) :
    LegalPath (park S P c) (pick S xs) ∧ word (park S P c) (pick S xs) = letters S c xs ∧
      run (park S P c) (pick S xs) = park S P (run c xs) := by
  obtain ⟨ok,e,h⟩ := project_kept (d := park S P c) (S := S) leg
    (fun i si => by simp [park,si]) (fun i no => by simpa [park,no] using off)
  refine ⟨ok,e,funext fun i => ?_⟩
  by_cases si : S i
  · simpa [park,si] using h i si
  have no : ¬Visits (pick S xs) i := fun v => si ((picked ..).mp v).1
  rw [run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)]
  simp [park,si]

/-- Retain all ranks except the low right-active disks not chosen for
the left. In particular a disk active only on the left is never dropped. -/
def Keep (xs : List (Move n p)) (r : Nat) (J : Fin n → Prop) (i : Fin n) :=
  ¬Low xs r i ∨ J i

theorem high_kept (xs : List (Move n p)) (J : Fin n → Prop) {i : Fin n} (hi : r ≤ i.val) :
    Keep xs r J i := .inl (fun h => Nat.not_lt_of_le hi h.1)

theorem split_cost (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    work (fun i => i.val < r) xs + (high r c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (place c a.1 a.2)
    by_cases lt : a.1.val < r <;> simp [work,List.countP_cons,high,lt] at h ⊢ <;> omega

theorem copy_cost (inside : ∀ i, J i → Low xs r i)
    (sub : ∀ i, Visits pre i → Visits xs i) (c : Board n p) :
    work (Keep xs r J) pre = (high r c pre).length + work J pre := by
  classical
  induction pre generalizing c with
  | nil => rfl
  | cons a pre ih =>
    have h := ih (fun i v => sub i ((visits_cons ..).mpr (.inr v))) (place c a.1 a.2)
    have hit := sub a.1 ⟨_,List.mem_cons_self,rfl⟩
    by_cases lt : a.1.val < r
    · by_cases j : J a.1 <;>
        simp [work,List.countP_cons,high,Keep,Low,lt,hit,j] at h ⊢ <;> omega
    · have no : ¬J a.1 := fun j => lt (inside _ j).1
      simp [work,List.countP_cons,high,Keep,Low,lt,no] at h ⊢
      omega

open Gates

def requests (w : Word p) : Request p := w.map fun e => ends e.1 e.2

theorem requests_step (a b : Fin p) (w : Word p) :
    requests (edge a b :: w) = ends a b :: requests w := by
  have h : ends b a = ends a b := funext fun _ => propext Or.comm
  unfold edge
  split <;> simp [requests,h]

/-- Agreement with two independent trajectories on the original ranks.
The unselected low ranks occupy only the two private pegs. -/
structure Fit {k : Nat} (f : Fin k → Fin n) (r : Nat) (P Q : Fin p)
    (d : Board n p) (u : Board k p) (c : Board n p) : Prop where
  low : ∀ i, d (f i) = u i
  top : ∀ i, r ≤ i.val → d i = c i
  idle : ∀ i, i.val < r → (∀ a, f a ≠ i) → d i = P ∨ d i = Q

variable {k : Nat} {f : Fin k → Fin n} {u : Board k p} {zs : List (Move k p)}
  {U R : Request p}

/-- Interleave any solution of the clearance requests on the chosen
ranks with the fixed upper moves. The two words need not have the same
length. Moves of upper disks are preserved even if a disk returns. -/
theorem weave (ord : ∀ i j, i < j → f i < f j) (small : ∀ i, (f i).val < r)
    (read : Reads u zs R U) (eq : R = requests (word c xs))
    (leg : LegalPath c xs) (big : ∀ a ∈ xs, r ≤ a.1.val)
    (fit : Fit f r P Q d u c)
    (lp : Avoids P (word u zs)) (lq : Avoids Q (word u zs))
    (hp : Avoids P (word c xs)) (hq : Avoids Q (word c xs)) :
    ∃ ys, LegalPath d ys ∧ Avoids P (word d ys) ∧ Avoids Q (word d ys) ∧
      ys.length = xs.length + zs.length ∧
      Fit f r P Q (run d ys) (run u zs) (run c xs) ∧
      (∀ i : Fin n, r ≤ i.val → (Visits ys i ↔ Visits xs i)) ∧
      (∀ i : Fin n, i.val < r → (∀ a, f a ≠ i) → ¬Visits ys i) := by
  induction read generalizing c d xs with
  | done =>
    cases xs with
    | nil => exact ⟨[],trivial,hp,hq,rfl,fit,fun _ _ => Iff.rfl,by simp [Visits]⟩
    | cons => simp [word,requests] at eq
  | @move u zs W U i b step tail ih =>
    rw [word] at lp lq
    have src := fit.low i
    have lo := small i
    have move : Legal d (f i,b) := by
      refine ⟨by rw [src]; exact step.1,?_⟩
      intro j lt
      change j < f i at lt
      rw [src]
      by_cases hit : ∃ a, f a = j
      · obtain ⟨a,rfl⟩ := hit
        have ai : a < i := by
          by_cases e : a = i
          · subst a; omega
          by_cases hi : i < a
          · have := ord _ _ hi; omega
          omega
        rw [fit.low]
        exact step.2 a ai
      rcases fit.idle j (by omega) (fun a e => hit ⟨a,e⟩) with onP | onQ
      · rw [onP]; exact ⟨lp.step.1.1.symm,lp.step.1.2.symm⟩
      · rw [onQ]; exact ⟨lq.step.1.1.symm,lq.step.1.2.symm⟩
    have next : Fit f r P Q (place d (f i) b) (place u i b) c := by
      constructor
      · intro j
        have same : f j = f i ↔ j = i := by
          constructor
          · intro e
            by_cases h : j < i
            · have := ord _ _ h; omega
            by_cases h : i < j
            · have := ord _ _ h; omega
            omega
          · exact congrArg f
        simp [place,same,fit.low]
      · intro j hj
        simp [place,show j ≠ f i by omega,fit.top _ hj]
      · intro j hj out
        simpa [place,(out i).symm] using fit.idle j hj out
    obtain ⟨ys,ok,x,y,len,last,v,fix⟩ := ih eq leg big next lp.step.2 lq.step.2 hp hq
    refine ⟨(f i,b)::ys,⟨move,ok⟩,?_,?_,by simp [len,Nat.add_assoc],last,?_,?_⟩
    · rw [word,src]; exact (Avoids.single lp.step.1.1 lp.step.1.2).append x
    · rw [word,src]; exact (Avoids.single lq.step.1.1 lq.step.1.2).append y
    · intro j hj
      rw [visits_cons,v _ hj,or_iff_right (show ¬(f i,b).1 = j by simp; omega)]
    · intro j hj out
      rw [visits_cons]
      exact fun hit => fix j hj out (hit.resolve_left (out i))
  | @see u zs W U A free tail ih =>
    cases xs with
    | nil => simp [word,requests] at eq
    | cons a xs =>
      rw [word,requests_step,List.cons.injEq] at eq
      rw [word] at hp hq
      have ge := big _ List.mem_cons_self
      have src := fit.top _ ge
      have move : Legal d a := by
        refine ⟨by rw [src]; exact leg.1.1,?_⟩
        intro j lt
        rw [src]
        by_cases hj : r ≤ j.val
        · rw [fit.top _ hj]; exact leg.1.2 j lt
        by_cases hit : ∃ i, f i = j
        · obtain ⟨i,rfl⟩ := hit
          rw [fit.low]
          have e := free i
          rw [eq.1,ends] at e
          exact ⟨fun h => e (.inl h),fun h => e (.inr h)⟩
        rcases fit.idle j (by omega) (fun i e => hit ⟨i,e⟩) with onP | onQ
        · rw [onP]; exact ⟨hp.step.1.1.symm,hp.step.1.2.symm⟩
        · rw [onQ]; exact ⟨hq.step.1.1.symm,hq.step.1.2.symm⟩
      have next : Fit f r P Q (place d a.1 a.2) u (place c a.1 a.2) := by
        constructor
        · intro i
          have := small i
          simp [place,show f i ≠ a.1 by omega,fit.low]
        · intro i hi; simp [place,fit.top _ hi]
        · intro i hi out
          simpa [place,show i ≠ a.1 by omega] using fit.idle i hi out
      obtain ⟨ys,ok,x,y,len,last,v,fix⟩ := ih eq.2 leg.2
        (fun m hm => big m (List.mem_cons_of_mem _ hm)) next lp lq hp.step.2 hq.step.2
      refine ⟨a::ys,⟨move,ok⟩,?_,?_,by simp [len,Nat.succ_add],last,?_,?_⟩
      · rw [word,src]; exact (Avoids.single hp.step.1.1 hp.step.1.2).append x
      · rw [word,src]; exact (Avoids.single hq.step.1.1 hq.step.1.2).append y
      · intro j hj; rw [visits_cons,visits_cons,v _ hj]
      · intro j hj out; rw [visits_cons]; exact fun hit =>
          fix j hj out (hit.resolve_left (by omega))

/-- A schedule on just the selected low disks. The only input from the
upper disks is their sequence of pairs to be cleared. -/
def Clearance (J : Fin n → Prop) (P Q B : Fin p) (c : Board n p) (w : Word p)
    (cost : Nat) : Prop :=
  let u := c ∘ (ranks J).get
  ∃ zs U, Reads u zs (requests w) U ∧ Avoids P (word u zs) ∧
    Avoids Q (word u zs) ∧ (∀ i, run u zs i = B) ∧ zs.length = cost

theorem no_disks (P Q B : Fin p) (c : Board n p) (w : Word p) :
    Clearance (fun _ => False) P Q B c w 0 := by
  let J : Fin n → Prop := fun _ => False
  let u := c ∘ (ranks J).get
  have none (i : Fin (ranks J).length) : False := (members J _).mpr ⟨i,rfl⟩
  have empty (W : Request p) : Reads u [] W W := by
    induction W with
    | nil => exact .done _
    | cons a as ih => exact .see (fun i => False.elim (none i)) ih
  exact ⟨[],_,empty _,by simp [word,Avoids],by simp [word,Avoids],
    fun i => False.elim (none i),rfl⟩

/-- A backwards left preparation, described in the forward direction of
the right arm. Only the low cost W is additional to the upper copy. -/
structure Copy (c : Board n p) (xs pre : List (Move n p)) (r : Nat)
    (J : Fin n → Prop) (P Q B : Fin p) (W : Nat) (ys : List (Move n p)) : Prop where
  legal : LegalPath (park (Keep xs r J) P c) ys
  offP : Avoids P (word (park (Keep xs r J) P c) ys)
  offQ : Avoids Q (word (park (Keep xs r J) P c) ys)
  length : ys.length = (high r c pre).length + W
  top : ∀ i, r ≤ i.val → run (park (Keep xs r J) P c) ys i = run c pre i
  finish : ∀ i, J i → run (park (Keep xs r J) P c) ys i = B
  active : ∀ i, r ≤ i.val → (Visits ys i ↔ Visits pre i)
  idle : ∀ i, i.val < r → ¬J i → ¬Visits ys i

/-- Copy the upper disks throughout [0,v), and the selected low disks
until β. Replace their remaining motion by any solution of the requests
from β to v. Neither β nor v must be a move of a particular rank. -/
theorem Cut.copy {a : Nat} (h : Cut c xs P Q r (pre ++ mid) post B)
    (below : ∀ i, i.val < r → ¬Visits xs i → c i = Q)
    (inside : ∀ i, J i → Low xs r i)
    (free : ∀ i, J i → ¬AtPeg c pre i P)
    (plan : Clearance J P Q B (run c pre) (high r (run c pre) mid) a) :
    ∃ ys, Copy c xs (pre ++ mid) r J P Q B (work J pre + a) ys := by
  let S := Keep xs r J
  let F := (ranks J).get
  let T : Fin n → Prop := fun i => r ≤ i.val
  have mem i : J (F i) := (members J _).mpr ⟨i,rfl⟩
  have sub (i) (hi : Visits pre i) : Visits xs i := by
    rw [h.split,visits_append,visits_append]; exact .inl (.inl hi)
  obtain ⟨lp,lm⟩ := (legalPath_append ..).mp h.parts.1
  have both := h.before
  rw [high_append] at both
  have common := h.avoids.1
  rw [word_append] at common
  have early : Avoids P (letters S c pre) := by
    apply letters_off both.parts.1
    intro i si lo hit
    exact free i (si.resolve_left (fun no => no ⟨lo,sub i hit⟩))
  have earlyQ := common.parts.1.sub (letters_sub S c pre)
  obtain ⟨ok,e,last⟩ := parked lp early
  have upper : Avoids P (letters T (run c pre) mid) := by
    unfold T
    rw [letters_high]
    exact both.parts.2
  obtain ⟨top,et,lt⟩ := parked lm upper
  have big (a) (ha : a ∈ pick T mid) : r ≤ a.1.val :=
    ((picked ..).mp ⟨_,ha,rfl⟩).1
  have eqTop : word (park T P (run c pre)) (pick T mid) = high r (run c pre) mid :=
    et.trans (letters_high ..)
  have fit : Fit F r P Q (park S P (run c pre)) (run c pre ∘ F)
      (park T P (run c pre)) := by
    constructor
    · intro i
      have si : S (F i) := .inr (mem i)
      simp [park,si]
    · intro i hi
      have si : S i := high_kept _ _ hi
      simp [park,si,T,hi]
    · intro i lo no
      by_cases si : S i
      · have idle : ¬Visits xs i := fun v => by
          obtain ⟨j,hj⟩ := (members J i).mp (si.resolve_left (fun m => m ⟨lo,v⟩))
          exact no j hj
        right
        simp [park,si,run_stationary c i pre (fun a ha ea => idle (sub i ⟨a,ha,ea⟩)),
          below i lo idle]
      · left; simp [park,si]
  obtain ⟨zs,U,read,ap,aq,finish,rfl⟩ := plan
  obtain ⟨ys,ly,yp,yq,len,endAt,seen,still⟩ := weave (order_get _ (ranks_sorted J))
    (fun i => (inside _ (mem i)).1) read (congrArg requests eqTop.symm) top big fit ap aq
    (eqTop.symm ▸ both.parts.2) (eqTop.symm ▸ common.parts.2.sub (high_sub ..))
  refine ⟨pick S pre ++ ys,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (legalPath_append ..).mpr ⟨ok,by rw [last]; exact ly⟩
  · rw [word_append,e,last]; exact early.append yp
  · rw [word_append,e,last]; exact earlyQ.append yq
  · have hiLen := congrArg List.length eqTop
    rw [length_word] at hiLen
    rw [List.length_append,pick_length,copy_cost inside sub c,len,hiLen,high_append,
      List.length_append]
    omega
  · intro i hi
    rw [run_append,last,endAt.top _ hi,lt,run_append]
    simp [park,T,hi]
  · intro i ji
    obtain ⟨a,rfl⟩ := (members J _).mp ji
    rw [run_append,last]
    exact (endAt.low a).trans (finish a)
  · intro i hi
    have si : S i := high_kept _ _ hi
    rw [visits_append,visits_append,picked,seen i hi,picked]
    simp [si,T,hi]
  · intro i lo no
    rw [visits_append,picked]
    rintro (⟨si,hit⟩|hit)
    · exact no (si.resolve_left (fun m => m ⟨lo,sub i hit⟩))
    · exact still i lo (fun a e => no ((members J i).mpr ⟨a,e⟩)) hit

end Hanoi.Replay.Switch
