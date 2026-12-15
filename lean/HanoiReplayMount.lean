import HanoiReplayCornerReduction

/-! Inserting a packet of new ranks below an arbitrary sparse set of
real disks. A backward preparation may move both kinds of disks. -/
namespace Hanoi.Replay.Switch
open Essential General.Virtual

variable {n p z k r m : Nat} {S : List (Fin p)}

theorem count_sum (A : Fin (r+m) → Prop) :
    count A = count (fun i : Fin r => A (i.castAdd m)) +
      count (fun j : Fin m => A (Fin.natAdd r j)) := by
  classical
  have split : List.finRange (r+m) =
      (List.finRange r).map (fun i => i.castAdd m) ++
      (List.finRange m).map (Fin.natAdd r) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    by_cases l : i < r
    · rw [List.getElem_append_left (by simpa using l)]
      simp [Fin.ext_iff]
    rw [List.getElem_append_right (by simp; omega)]
    simp [Fin.ext_iff]
    omega
  unfold count ranks
  rw [split,List.filter_append,List.filter_map,List.filter_map,
    List.length_append,List.length_map,List.length_map]
  rfl

theorem count_incl {A D : Fin n → Prop} (sub : ∀ i, A i → D i) :
    count A ≤ count D := by
  rw [← count_focus sub]
  exact count_le _

/-- Lift a smaller path onto prescribed ranks. Unused lower ranks
are stationary on pegs outside the preparation. -/
theorem mount_path_traced {d : Board n p} {u : Board k p} {us : List (Move k p)}
    (F : Fin k → Fin n) (ord : ∀ i j, i < j → F i < F j)
    (start : ∀ i, d (F i) = u i)
    (clear : ∀ i j, j < F i → d j ∈ S → ∃ a, F a = j)
    (legal : LegalPath u us) (inside : Inside S (word u us)) :
    ∃ vs, LegalPath d vs ∧ word d vs = word u us ∧
      (∀ i, Visits us i → Visits vs (F i)) ∧ (∀ i, run d vs (F i) = run u us i) ∧
      (∀ j, (∀ i, F i ≠ j) → run d vs j = d j) ∧
      ∀ a ∈ vs, ∃ i, F i = a.1 ∧ (i,a.2) ∈ us := by
  induction us generalizing d u with
  | nil => exact ⟨[],trivial,rfl,(fun i v => False.elim (by simp [Visits] at v)),start,
      fun _ _ => rfl,fun _ v => False.elim (by simp at v)⟩
  | cons a us ih =>
    obtain ⟨i,b⟩ := a
    have inj {j l} (e : F j = F l) : j = l := by
      by_cases jl : j < l
      · have := ord _ _ jl; omega
      by_cases lj : l < j
      · have := ord _ _ lj; omega
      omega
    have step : Legal d (F i,b) := by
      refine ⟨by simpa only [start] using legal.1.1,?_⟩
      intro j lt
      change j < F i at lt
      change d j ≠ d (F i) ∧ d j ≠ b
      rw [start]
      by_cases mem : d j ∈ S
      · obtain ⟨l,rfl⟩ := clear _ _ lt mem
        have li : l < i := by
          by_cases il : i < l
          · have := ord _ _ il; omega
          have ne : l ≠ i := fun e => by subst l; exact (Nat.lt_irrefl _) lt
          omega
        rw [start]; exact legal.1.2 l li
      have h := (inside _ mem).step.1
      exact ⟨h.1.symm,h.2.symm⟩
    have tail : ∀ j, place d (F i) b (F j) = place u i b j := by
      intro j
      by_cases ji : j = i
      · simp [ji,place]
      simp [place,ji,show F j ≠ F i from fun e => ji (inj e),start]
    obtain ⟨vs,lv,w,v,last,still,moved⟩ := ih tail (by
      intro l j lt mem
      by_cases eq : j = F i
      · exact ⟨_,eq.symm⟩
      exact clear l j lt (by simpa [place,eq] using mem))
      legal.2 (fun _ h => (inside _ h).step.2)
    refine ⟨(F i,b)::vs,⟨step,lv⟩,by simp only [word,start,w],?_,last,?_,?_⟩
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp (congrArg F) (v j)
    · intro j no
      exact (still j no).trans (by simp [place,(no i).symm])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ⟨_,rfl,List.mem_cons_self⟩
    obtain ⟨j,e,m⟩ := moved _ mem
    exact ⟨j,e,List.mem_cons_of_mem _ m⟩

theorem mount_path {d : Board n p} {u : Board k p} {us : List (Move k p)}
    (F : Fin k → Fin n) (ord : ∀ i j, i < j → F i < F j)
    (start : ∀ i, d (F i) = u i)
    (clear : ∀ i j, j < F i → d j ∈ S → ∃ a, F a = j)
    (legal : LegalPath u us) (inside : Inside S (word u us)) :
    ∃ vs, LegalPath d vs ∧ word d vs = word u us ∧
      (∀ i, Visits us i → Visits vs (F i)) ∧ (∀ i, run d vs (F i) = run u us i) ∧
      (∀ j, (∀ i, F i ≠ j) → run d vs j = d j) ∧
      ∀ j, Visits vs j → ∃ i, F i = j := by
  obtain ⟨vs,l,w,v,e,stay,trace⟩ := mount_path_traced F ord start clear legal inside
  refine ⟨vs,l,w,v,e,stay,?_⟩
  rintro j ⟨m,hm,rfl⟩
  obtain ⟨i,eq,_⟩ := trace _ hm
  exact ⟨i,eq⟩

private theorem active_with_insert {xs : List (Move (r+m) p)}
    {vs : List (Move (r+(k+m)) p)}
    (lo : ∀ i : Fin r, Visits xs (i.castAdd m) → Visits vs (i.castAdd (k+m)))
    (hi : ∀ i : Fin m, Visits xs (Fin.natAdd r i) → Visits vs (Fin.natAdd r (Fin.natAdd k i)))
    (mid : ∀ i : Fin k, Visits vs (Fin.natAdd r (i.castAdd m))) :
    count (Visits xs)+k ≤ count (Visits vs) := by
  rw [count_sum (Visits xs),count_sum (Visits vs),
    count_sum (fun j : Fin (k+m) => Visits vs (Fin.natAdd r j))]
  have total : count (fun i : Fin k => Visits vs (Fin.natAdd r (i.castAdd m))) = k := by
    have h := count_compl (fun i : Fin k => Visits vs (Fin.natAdd r (i.castAdd m)))
    rw [count_zero (A := fun i : Fin k => ¬Visits vs (Fin.natAdd r (i.castAdd m)))
      (fun i v => v (mid i)),Nat.add_zero] at h
    exact h
  have l := count_incl (A := fun i : Fin r => Visits xs (i.castAdd m))
    (D := fun i => Visits vs (i.castAdd (k+m))) lo
  have u := count_incl (A := fun i : Fin m => Visits xs (Fin.natAdd r i))
    (D := fun i => Visits vs (Fin.natAdd r (Fin.natAdd k i))) hi
  omega

private theorem mount_at (lo : Board r p) (hi : Board m p) (A : Fin p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack lo hi) xs)
    (off : Avoids A (high r (stack lo hi) xs))
    (f : Fin z → Fin r) (ord : ∀ i j, i < j → f i < f j)
    (free : ∀ i, lo i ∈ S → ∃ j, f j = i)
    (us : List (Move (z+k) p))
    (plan : LegalPath (stack (lo ∘ f) (fun _ : Fin k => A)) us)
    (live : ∀ i : Fin k, Visits us (Fin.natAdd z i))
    (inside : Inside S (word (stack (lo ∘ f) (fun _ : Fin k => A)) us)) :
    ∃ a, count (Visits xs) + k ≤ a ∧
      Plays a ((word (stack (lo ∘ f) (fun _ : Fin k => A)) us).reverse ++
        word (stack lo hi) xs) := by
  let F : Fin (z+k) → Fin (r+(k+m)) :=
    Fin.addCases (fun i => (f i).castAdd (k+m)) (fun i => Fin.natAdd r (i.castAdd m))
  have l (i : Fin z) : F (i.castAdd k) = (f i).castAdd (k+m) := by simp [F]
  have u (i : Fin k) : F (Fin.natAdd z i) = Fin.natAdd r (i.castAdd m) := by simp [F]
  have order (i j) (lt : i < j) : F i < F j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [l,l]; simpa using ord _ _ (by simpa using lt)
    · rw [l,u]; simp [Fin.lt_def]; omega
    · simp [Fin.lt_def] at lt; omega
    · rw [u,u]; simpa [Fin.lt_def] using lt
  let d := stack lo (stack (fun _ : Fin k => A) hi)
  have start (i : Fin (z+k)) : d (F i) = stack (lo ∘ f) (fun _ : Fin k => A) i := by
    induction i using Fin.addCases <;> simp [d,l,u]
  have clear (i j) (lt : j < F i) (mem : d j ∈ S) : ∃ a, F a = j := by
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨a,eq⟩ := free j (by simpa [d] using mem)
      exact ⟨a.castAdd k,by rw [l,eq]⟩
    | right j =>
      induction j using Fin.addCases with
      | left j => exact ⟨Fin.natAdd z j,u j⟩
      | right j =>
        induction i using Fin.addCases <;> simp [Fin.lt_def,l,u] at lt <;> omega
  obtain ⟨vs,lv,letters,seen,_,_⟩ := mount_path F order start clear plan inside
  obtain ⟨bs,lb,last,w,vis⟩ := backwards d vs lv
  obtain ⟨ys,ly,trace,_,low,high⟩ := General.Virtual.embed lo hi xs leg off k
  have path : LegalPath (run d vs) (bs++ys) :=
    (legalPath_append ..).mpr ⟨lb,by rw [last]; exact ly⟩
  have play := active _ _ path
  rw [word_append,last,w,letters] at play
  have rest : word d ys = _ := trace
  rw [rest] at play
  refine ⟨_,?_,play⟩
  apply active_with_insert
  · exact fun i x => (visits_append ..).mpr (.inr (low i x))
  · exact fun i x => (visits_append ..).mpr (.inr (high i x))
  intro i
  apply (visits_append ..).mpr
  left
  rw [vis,← u]
  exact seen _ (live i)

/-- Insert k virtual disks at the rank of an immobile guard. A packet
of z smaller real disks can be interleaved arbitrarily with private ranks.
The prefix may use the packet as the top of the new tower. -/
theorem mount {c : Board n p} {xs : List (Move n p)} {g : Fin n}
    (leg : LegalPath c xs) (fixed : ¬Visits xs g)
    (f : Fin z → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (below : ∀ i, f i < g) (free : ∀ i, i < g → c i ∈ S → ∃ j, f j = i)
    (us : List (Move (z+k) p))
    (plan : LegalPath (stack (c ∘ f) (fun _ : Fin k => c g)) us)
    (live : ∀ i : Fin k, Visits us (Fin.natAdd z i))
    (inside : Inside S (word (stack (c ∘ f) (fun _ : Fin k => c g)) us)) :
    ∃ a, count (Visits xs) + k ≤ a ∧
      Plays a ((word (stack (c ∘ f) (fun _ : Fin k => c g)) us).reverse ++ word c xs) := by
  suffices result : ∀ r, g.val = r → ∃ a, count (Visits xs) + k ≤ a ∧
      Plays a ((word (stack (c ∘ f) (fun _ : Fin k => c g)) us).reverse ++ word c xs) from
    result _ rfl
  intro r eq
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  let F := fun i => (⟨(f i).val,show (f i).val < r by have := below i; omega⟩ : Fin r)
  have order (i j) (lt : i < j) : F i < F j := ord _ _ lt
  have clear (i : Fin r) (mem : lower c i ∈ S) : ∃ j, F j = i := by
    obtain ⟨j,h⟩ := free (i.castAdd m) (by simp [Fin.lt_def,eq]) mem
    exact ⟨j,Fin.ext (congrArg (@Fin.val (r+m)) h)⟩
  have d : lower c ∘ F = c ∘ f := by
    funext i
    exact congrArg c (Fin.ext rfl)
  have off := locked g (show g.val ≤ r by omega) c xs leg fixed
  have result := mount_at (lower c) (upper c) (c g) xs
    (by rwa [stack_lower_upper]) (by rwa [stack_lower_upper]) F order clear us
    (by rwa [d]) live (by rwa [d])
  rwa [stack_lower_upper,d] at result

variable {A X Y : Fin p} {c : Board n p} {xs : List (Move n p)}

structure Land (S : List (Fin p)) (c : Board n p) (X : Fin p)
    (xs : List (Move n p)) : Prop where
  legal : LegalPath c xs
  last : run c xs = fun _ => X
  inside : Inside S (word c xs)

theorem spare (nd : S.Nodup) (size : S.length = 3) (a : A ∈ S) (x : X ∈ S) (ne : A ≠ X) :
    ∃ Y ∈ S, A ≠ Y ∧ X ≠ Y := by
  have xm : X ∈ S.erase A := nd.mem_erase_iff.mpr ⟨ne.symm,x⟩
  have len : ((S.erase A).erase X).length = 1 := by
    rw [List.length_erase_of_mem xm,List.length_erase_of_mem a,size]
  obtain ⟨y,eq⟩ := List.length_eq_one_iff.mp len
  have mem : y ∈ (S.erase A).erase X := by rw [eq]; simp
  obtain ⟨yx,ym⟩ := (nd.erase _).mem_erase_iff.mp mem
  obtain ⟨ya,ys⟩ := nd.mem_erase_iff.mp ym
  exact ⟨_,ys,ya.symm,yx.symm⟩

def bottom (xs : List (Move n p)) (Y : Fin p) :=
  liftMoves xs ++ [(Fin.last n,Y)]

theorem Land.bottom_step (h : Land S c X xs) (a : A ∈ S) (y : Y ∈ S)
    (ax : A ≠ X) (ay : A ≠ Y) (xy : X ≠ Y) :
    LegalPath (withBase c A) (bottom xs Y) ∧
    run (withBase c A) (bottom xs Y) = withBase (fun _ : Fin n => X) Y ∧
    Inside S (word (withBase c A) (bottom xs Y)) := by
  obtain ⟨leg,w,_⟩ := appendBase h.legal ay (fun i => by rw [h.last]; exact ⟨ax.symm,xy⟩)
  refine ⟨leg,?_,?_⟩
  · rw [bottom,run_append,(liftPath A h.legal).2.1,h.last]
    funext i
    induction i using Fin.lastCases with
    | last => simp [run,place,withBase]
    | cast j => simp [run,place,withBase,Fin.ne_of_lt (Fin.castSucc_lt_last j)]
  rw [bottom,w]
  intro P no
  exact (h.inside P no).append (Avoids.single (fun e => no (e ▸ a)) (fun e => no (e ▸ y)))

theorem base_same (n : Nat) (A : Fin p) :
    withBase (fun _ : Fin n => A) A = fun _ => A := by
  funext i
  induction i using Fin.lastCases <;> simp [withBase]

theorem Land.extend {ys : List (Move n p)}
    (h : Land S c X xs) (a : A ∈ S) (y : Y ∈ S)
    (ax : A ≠ X) (ay : A ≠ Y) (xy : X ≠ Y)
    (tr : Land S (fun _ : Fin n => X) Y ys) :
    Land S (withBase c A) Y (bottom xs Y ++ liftMoves ys) := by
  obtain ⟨leg,e,o⟩ := h.bottom_step a y ax ay xy
  obtain ⟨leg',e',w,_⟩ := liftPath Y tr.legal
  refine ⟨(legalPath_append ..).mpr ⟨leg,by rwa [e]⟩,?_,?_⟩
  · rw [run_append,e,e',tr.last,base_same]
  rw [word_append,e,w]
  exact fun _ no => (o _ no).append (tr.inside _ no)

theorem full_three (nd : S.Nodup) (size : S.length = 3) (a : A ∈ S) (y : Y ∈ S)
    (ay : A ≠ Y) (n : Nat) :
    ∃ xs, Land S (fun _ : Fin n => A) Y xs ∧ xs.length + 1 = 2^n := by
  induction n generalizing A Y with
  | zero => exact ⟨[],⟨trivial,by funext i; exact Fin.elim0 i,
      fun _ _ => by simp [word,Avoids]⟩,rfl⟩
  | succ n ih =>
    obtain ⟨X,x,ax,yx⟩ := spare nd size a y ay
    obtain ⟨us,u,h⟩ := ih a x ax
    obtain ⟨vs,v,j⟩ := ih x y yx.symm
    have step := u.extend a y ax ay yx.symm v
    rw [base_same] at step
    refine ⟨_,step,?_⟩
    simp only [bottom,List.length_append,liftMoves,List.length_map,List.length_cons,
      List.length_nil,Nat.pow_succ]
    omega

theorem stack_base (c : Board z p) (A : Fin p) (k : Nat) :
    stack c (fun _ : Fin (k+1) => A) = withBase (stack c (fun _ : Fin k => A)) A := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    change stack c (fun _ : Fin (k+1) => A) (Fin.natAdd z (Fin.last k)) = _
    rw [stack_right]; simp [withBase]
  | cast i =>
    simp only [withBase,Fin.lastCases_castSucc]
    induction i using Fin.addCases with
    | left j =>
      rw [show (j.castAdd k).castSucc = j.castAdd (k+1) from Fin.ext rfl,stack_left,stack_left]
    | right j =>
      rw [show (Fin.natAdd z j).castSucc = Fin.natAdd z j.castSucc from Fin.ext rfl,
        stack_right,stack_right]

theorem bottom_visit (k : Nat) {us : List (Move (z+k) p)}
    (live : ∀ i : Fin k, Visits us (Fin.natAdd z i)) (Y : Fin p)
    (i : Fin (k+1)) : Visits (bottom us Y) (Fin.natAdd z i) := by
  rw [bottom,visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,Fin.ext rfl⟩
  | cast j =>
    obtain ⟨d,mem,e⟩ := live j
    exact .inl ⟨_,List.mem_map.mpr ⟨d,mem,rfl⟩,by
      change d.1.castSucc = Fin.natAdd z j.castSucc
      rw [e]; exact Fin.ext rfl⟩

/-- A three-peg transfer starting with a prescribed gathering of the real
packet. Choose the final destination to match the parity of k. -/
theorem Land.with_virtual {d : Board z p} {ms : List (Move z p)}
    (h : Land S d X ms) (nd : S.Nodup) (size : S.length = 3)
    (a : A ∈ S) (x : X ∈ S) (ax : A ≠ X) (k : Nat) :
    ∃ Y ∈ S, A ≠ Y ∧ ∃ us,
      Land S (stack d (fun _ : Fin k => A)) Y us ∧
      (∀ i : Fin k, Visits us (Fin.natAdd z i)) ∧
      us.length + 2^z = 2^(z+k) + ms.length := by
  induction k with
  | zero =>
    have e : stack d (fun _ : Fin 0 => A) = d := by
      funext i
      exact stack_left d (fun _ : Fin 0 => A) i
    rw [e]
    exact ⟨_,x,ax,ms,h,fun i => Fin.elim0 i,Nat.add_comm ..⟩
  | succ k ih =>
    obtain ⟨B,b,ab,us,l,live,cost⟩ := ih
    obtain ⟨Y,y,ay,by'⟩ := spare nd size a b ab
    obtain ⟨vs,tr,len⟩ := full_three nd size b y by' (z+k)
    rw [stack_base]
    refine ⟨_,y,ay,_,l.extend a y ab ay by' tr,?_,?_⟩
    · exact fun i => (visits_append ..).mpr (.inl (bottom_visit k live Y i))
    simp only [bottom,List.length_append,liftMoves,List.length_map,List.length_cons,
      List.length_nil,← Nat.add_assoc z k 1,Nat.pow_succ 2 (z+k)]
    omega

/-- Stop at the first move of the new bottom disk. For z+k=t+2 the
prefix has length 2^(t+2) − 2^z + ms.length. -/
theorem Land.activate {d : Board z p} {ms : List (Move z p)}
    (h : Land S d X ms) (nd : S.Nodup) (size : S.length = 3)
    (a : A ∈ S) (x : X ∈ S) (ax : A ≠ X) (k : Nat) :
    ∃ us, LegalPath (stack d (fun _ : Fin (k+1) => A)) us ∧
      Inside S (word (stack d (fun _ : Fin (k+1) => A)) us) ∧
      (∀ i : Fin (k+1), Visits us (Fin.natAdd z i)) ∧
      us.length + 2^z = 2^(z+k) + ms.length + 1 := by
  obtain ⟨B,b,ab,us,l,live,cost⟩ := h.with_virtual nd size a x ax k
  obtain ⟨Y,y,ay,by'⟩ := spare nd size a b ab
  obtain ⟨leg,_,clean⟩ := l.bottom_step a y ab ay by'
  rw [stack_base]
  refine ⟨_,leg,clean,bottom_visit k live Y,?_⟩
  simp only [bottom,List.length_append,liftMoves,List.length_map,List.length_cons,List.length_nil]
  omega

end Hanoi.Replay.Switch
