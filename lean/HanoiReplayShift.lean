import HanoiReplayCopy

/-!
Switching arms. The prepended path is never eligible for the final
replay. Its length is debited even if some of its disks are later erased.
-/
namespace Hanoi.Replay.Switch
open Essential General

variable {n p r W : Nat} {c d : Board n p} {P Q B : Fin p}
    {xs ys pre post left : List (Move n p)} {S J : Fin n → Prop}

/-- The retained pair has an actual common board. The extra prefix U
may be used for activations but not for replay. -/
structure Staged (m : Nat) (P Q B : Fin p) (U L V : Word p) : Prop where
  private_ne : P ≠ Q
  thirdP : B ≠ P
  thirdQ : B ≠ Q
  offL : Avoids P (U ++ L)
  costOff : Avoids Q U
  offR : Avoids Q V
  barrier : Avoids B V
  common : ∃ (d : Board m p) (as bs rs : List (Move m p)),
    LegalPath d (as ++ bs) ∧ LegalPath d rs ∧
    word d as = U ∧ word (run d as) bs = L ∧ word d rs = V ∧
    ∀ i, Visits (as ++ bs) i ∨ Visits rs i

/-- Compressing away idle ranks preserves the entire word. -/
private theorem compress_idle_word (leg : LegalPath c xs) (all : ∀ i, Visits xs i → S i) :
    ∃ zs, LegalPath (c ∘ (ranks S).get) zs ∧
      run (c ∘ (ranks S).get) zs = run c xs ∘ (ranks S).get ∧
      word (c ∘ (ranks S).get) zs = word c xs ∧
      ∀ i, Visits xs ((ranks S).get i) → Visits zs i := by
  obtain ⟨zs,ok,last,sub,hit,size,_⟩ :=
    select _ (order_get _ (ranks_sorted S)) c xs leg
  exact ⟨zs,ok,last,sub.eq_of_length (by
    rw [length_word,length_word]; exact size (fun i h => (members S i).mp (all i h))),hit⟩

/-- Remove all parked disks simultaneously from the two arms. Their
temporary parking pegs need not agree. -/
private theorem common_board {as bs rs : List (Move n p)}
    (same : ∀ i, S i → c i = d i)
    (l : LegalPath c (as ++ bs)) (q : LegalPath d rs)
    (keep : ∀ i, S i ↔ Visits (as ++ bs) i ∨ Visits rs i) :
    ∃ (e : Board (count S) p) (us vs ws : List (Move (count S) p)),
      LegalPath e (us ++ vs) ∧ LegalPath e ws ∧
      word e us = word c as ∧ word (run e us) vs = word (run c as) bs ∧
      word e ws = word d rs ∧ ∀ i, Visits (us ++ vs) i ∨ Visits ws i := by
  obtain ⟨la,lb⟩ := (legalPath_append ..).mp l
  have left (i) (hi : Visits (as++bs) i) : S i := (keep i).mpr (.inl hi)
  obtain ⟨us,lu,endU,eu,vu⟩ := compress_idle_word la
    (fun i h => left i ((visits_append ..).mpr (.inl h)))
  obtain ⟨vs,lv,_,ev,vv⟩ := compress_idle_word lb
    (fun i h => left i ((visits_append ..).mpr (.inr h)))
  obtain ⟨ws,lw,_,ew,vw⟩ := compress_idle_word q (fun i h => (keep i).mpr (.inr h))
  have eq : c ∘ (ranks S).get = d ∘ (ranks S).get :=
    funext fun i => same _ ((members S _).mpr ⟨i,rfl⟩)
  rw [← eq] at lw ew
  refine ⟨_,us,vs,ws,(legalPath_append ..).mpr ⟨lu,by rw [endU]; exact lv⟩,
    lw,eu,by rw [endU]; exact ev,ew,?_⟩
  intro i
  have cover := (keep _).mp ((members S _).mpr ⟨i,rfl⟩)
  rw [visits_append] at cover ⊢
  exact cover.imp (fun h => h.imp (vu i) (vv i)) (vw i)

/-- Move the preparation backwards to the left. Each upper disk moved
by the copied prefix is now active on the left. The upper suffix on the
right sees the same board, including the chosen low disks parked at B. -/
theorem Cut.shift (h : Cut c xs P Q r pre post B) (ne : P ≠ Q)
    (leg : LegalPath c left) (off : Avoids P (word c left))
    (seen : ∀ i, Visits left i ∨ Visits xs i)
    (below : ∀ i, i.val < r → ¬Visits xs i → c i = Q)
    (shared : ∀ i, J i → Visits left i)
    (cp : Copy c xs pre r J P Q B W ys) :
    ∃ U, U.length = (high r c pre).length + W ∧
      Staged (count (Keep xs r J)) P Q B U (letters (Keep xs r J) c left)
        (high r (run c pre) post) := by
  let S := Keep xs r J
  let T : Fin n → Prop := fun i => r ≤ i.val
  let a := park S P c
  let b := run a ys
  let d := park S Q b
  obtain ⟨as,la,ea,wa,va⟩ := backwards a ys cp.legal
  have wp : Avoids P (word b as) := by rw [wa]; exact cp.offP.reverse
  have wq : Avoids Q (word b as) := by rw [wa]; exact cp.offQ.reverse
  have ol := off.sub (letters_sub S c left)
  obtain ⟨lb,wb,_⟩ := parked leg ol
  have ll : LegalPath b (as ++ pick S left) :=
    (legalPath_append ..).mpr ⟨la,by rw [ea]; exact lb⟩
  have init (i) (hi : T i) : d i = run c pre i := by
    have si : S i := high_kept _ _ hi
    simpa only [d,park,if_pos si,b,a] using cp.top i hi
  have rightQ := h.avoids.2.sub (high_sub r _ _)
  have safe (i) (lo : ¬T i) : Avoids (d i) (letters T (run c pre) post) := by
    unfold T
    rw [letters_high]
    by_cases si : S i
    · have low : i.val < r := Nat.lt_of_not_ge lo
      have pos : d i = b i := by simp [d,park,si]
      rw [pos]
      by_cases ji : J i
      · rw [show b i = B from cp.finish i ji]; exact h.after
      have fixed : ¬Visits xs i := fun v => ji (si.resolve_left (fun m => m ⟨low,v⟩))
      have stop := cp.idle i low ji
      have start : b i = Q := by
        unfold b
        rw [run_stationary _ _ _ (fun m hm e => stop ⟨m,hm,e⟩)]
        simp [a,park,si,below i low fixed]
      rw [start]; exact rightQ
    · rw [show d i = Q by simp [d,park,si]]; exact rightQ
  obtain ⟨lr,wr,_⟩ := project_kept h.parts.2 init safe
  have full : word d (pick T post) = high r (run c pre) post := wr.trans (letters_high ..)
  have keep (i) : S i ↔ Visits (as ++ pick S left) i ∨ Visits (pick T post) i := by
    rw [visits_append,va,picked,picked]
    constructor
    · intro si
      rcases seen i with v | v
      · exact .inl (.inr ⟨si,v⟩)
      by_cases lo : i.val < r
      · exact .inl (.inr ⟨si,shared _ (si.resolve_left (fun m => m ⟨lo,v⟩))⟩)
      have ge := Nat.le_of_not_gt lo
      rw [h.split,visits_append] at v
      exact v.elim (fun e => .inl (.inl ((cp.active i ge).mpr e))) (fun e => .inr ⟨ge,e⟩)
    · rintro ((v|⟨si,_⟩)|⟨ge,_⟩)
      · by_cases ge : r ≤ i.val
        · exact high_kept _ _ ge
        exact .inr (Classical.byContradiction (fun no => cp.idle i (by omega) no v))
      · exact si
      · exact high_kept _ _ ge
  have same (i) (hi : S i) : b i = d i := by simp [d,park,hi]
  have co := common_board same ll lr keep
  have replay : word (run b as) (pick S left) = letters S c left := by
    rw [ea]; exact wb
  rw [replay,full] at co
  refine ⟨word b as,?_,ne,h.away,h.other,wp.append ol,wq,rightQ,h.after,co⟩
  rw [wa,List.length_reverse,length_word,cp.length]

/-- Compare counts below the same rank in two boards, even when they
have different total sizes. -/
private theorem initial_count {m : Nat} {A : Fin n → Prop} {D : Fin m → Prop}
    (r : Nat) (hn : r ≤ n) (hm : r ≤ m)
    (sub : ∀ i j, i.val = j.val → i.val < r → A i → D j) :
    count (fun i => i.val < r ∧ A i) ≤ count (fun j => j.val < r ∧ D j) := by
  induction r with
  | zero => simp only [Nat.not_lt_zero,false_and,count_none]; omega
  | succ r ih =>
    have low := ih (by omega) (by omega) (fun i j e lt => sub i j e (by omega))
    have step {k : Nat} (F : Fin k → Prop) (h : r < k) :
        count (fun i => i.val < r+1 ∧ F i) = count (fun i => i.val < r ∧ F i) +
          count (fun i => i = (⟨r,h⟩ : Fin k) ∧ F i) := by
      apply count_union_disjoint
      · intro i; simp only [Fin.ext_iff]; by_cases hi : F i <;> simp [hi] <;> omega
      · rintro i ⟨lt,_⟩ ⟨rfl,_⟩; exact Nat.lt_irrefl r lt
    rw [step A hn,step D hm]
    refine Nat.add_le_add low ?_
    by_cases hi : A ⟨r,hn⟩
    · have dj := sub ⟨r,hn⟩ ⟨r,hm⟩ rfl (by simp) hi
      rw [count_single (i := ⟨r,hn⟩) ⟨rfl,hi⟩ (fun _ h => h.1),
        count_single (i := ⟨r,hm⟩) ⟨rfl,dj⟩ (fun _ h => h.1)]
      exact Nat.le_refl _
    · rw [count_zero (A := fun i => i = (⟨r,hn⟩ : Fin n) ∧ A i) (fun _ h => hi (h.1 ▸ h.2))]
      exact Nat.zero_le _

/-- The low ranks may contain arbitrary holes, e.g. disks active only
on the opposite arm. Reinsert the actual low moves into a new upper play. -/
theorem restore_low {j : Nat} {V : Word p}
    (leg : LegalPath c post) (bound : r ≤ n) (live : Live xs r post)
    (sub : V.Sublist (high r c post)) (play : Plays j V) :
    ∃ a Z, Plays a Z ∧ Z.Sublist (word c post) ∧ count (Low xs r) + j ≤ a ∧
      Z.length + (high r c post).length = post.length + V.length := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le bound
  subst n
  obtain ⟨v,ys,ly,all,rfl⟩ := play
  obtain ⟨zs,lz,inc,len,lo,hi⟩ := substitute (lower c) (upper c) post v ys
    (by rwa [stack_lower_upper]) ly (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at inc len
  refine ⟨_,_,active _ _ lz,inc,?_,by simpa only [length_word]⟩
  have low : count (Low xs r) ≤ count (fun i => i.val < r ∧ Visits zs i) := by
    apply initial_count r bound (Nat.le_add_right ..)
    intro i k e lt hit
    have eq : (⟨i.val,lt⟩ : Fin r).castAdd j = k := Fin.ext e
    rw [← eq]
    exact lo _ (live i ⟨lt,hit⟩)
  have sizes := count_upper (n := r+j) (Nat.le_add_right r j)
  have total : count (Visits zs) = count (fun i => i.val < r ∧ Visits zs i) +
      count (fun i : Fin (r+j) => r ≤ i.val) := by
    apply count_union_disjoint
    · intro i
      by_cases g : r ≤ i.val
      · let a : Fin j := ⟨i.val-r,by omega⟩
        have eq : Fin.natAdd r a = i := by apply Fin.ext; simp [a]; omega
        have seen : Visits zs i := eq ▸ hi a (all a)
        exact ⟨fun _ => .inr g,fun _ => seen⟩
      · simp [g,Nat.lt_of_not_ge g]
    · rintro i ⟨lt,_⟩ ge; omega
  omega

theorem keep_count (inside : ∀ i, J i → Low xs r i) :
    count (Keep xs r J) + count (Low xs r) = n + count J := by
  have eq := count_add (A := fun i => ¬Low xs r i) (B := J) (fun i no j => no (inside i j))
  change count (Keep xs r J) = _ at eq
  have := count_compl (Low xs r)
  omega

theorem erased_count (inside : ∀ i, J i → Low xs r i) :
    count (Low xs r) - count J + count (Keep xs r J) = n := by
  have := keep_count inside
  have := count_le (Keep xs r J)
  omega

/-- Debit the entire preparation. Here D is the charge for the original
pair, D' that of the staged pair. The difference accounts for changing
the right arm from five usable pegs to four in the six-peg instance. -/
theorem Cut.pay {μ D D' : Nat} {U : Word p} (h : Cut c xs P Q r pre post B)
    (leg : LegalPath c left) (off : Avoids P (word c left))
    (inside : ∀ i, J i → Low xs r i)
    (cost : U.length = (high r c pre).length + W)
    (smaller : General.Paid μ (D' + U.length) (count (Keep xs r J)) (letters (Keep xs r J) c left)
      (high r (run c pre) post))
    (budget : 2*μ*(count (Low xs r) - count J) + W + D' ≤
      μ*count (Low xs r) + work (fun i => i.val < r) pre +
        work (fun i => ¬Keep xs r J i) left + D) :
    General.Paid μ D n (word c left) (word c xs) := by
  let S := Keep xs r J
  obtain ⟨i,j,X,Y,x,sx,y,sy,pay⟩ := smaller
  obtain ⟨a,Z,z,sz,szA,len⟩ := restore_low h.parts.2 h.bound h.live sy y
  have incl : (word (run c pre) post).Sublist (word c xs) := by
    rw [h.split,word_append]; exact List.sublist_append_right ..
  refine ⟨i,a,X,Z,x,sx.trans (letters_sub ..),z,sz.trans incl,?_⟩
  have nval := congrArg (fun a => 2*μ*a) (erased_count inside)
  have extra := Nat.mul_le_mul_left μ szA
  have unused := work_split (A := S) (B := fun i => ¬S i) (xs := left)
    (fun _ h no => no h) (fun i _ => Classical.em (S i))
  have leftLen : (letters S c left).length = work S left := by
    obtain ⟨_,eq,_⟩ := parked leg (off.sub (letters_sub S c left))
    rw [← eq,length_word,pick_length]
  have preLen := split_cost r c pre
  have full := congrArg List.length h.split
  rw [List.length_append] at full
  simp only [length_word,Nat.mul_add] at pay extra nval ⊢
  unfold S at leftLen unused
  omega

end Hanoi.Replay.Switch
