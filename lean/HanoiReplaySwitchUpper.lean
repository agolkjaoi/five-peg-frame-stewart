import HanoiReplaySwitchEntries

/-! Price the right-exclusive disks above the actual switch rank.
Only the suffix may supply replay letters. Using the switch itself
lets the whole low prefix contribute to the size inequality. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n p r t : Nat} {P Q B I : Fin 6} {c : Board n 6}
    {xs ys pre post left : List (Move n 6)} {f : Fin n}

/-- The fold acts on every rank projection, even when some ranks are idle. -/
theorem fold_high (ob : Avoids B (word c xs))
    (oq : Avoids Q (word c xs)) (r : Nat) :
    high r (foldPeg B Q ∘ c) (sendMoves (omitPeg B) xs) =
      (high r c xs).map (renameEdge (omitPeg B)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [word] at ob oq
    obtain ⟨⟨sb,db⟩,tb⟩ := ob.step
    have dst : foldPeg B Q a.2 = omitPeg B a.2 := if_neg db
    have src : (foldPeg B Q ∘ c) a.1 = omitPeg B (c a.1) := if_neg sb
    have tail := ih tb oq.step.2
    rw [fold_place,dst] at tail
    change high _ _ ((a.1,omitPeg B a.2)::sendMoves (omitPeg B) xs) = _
    by_cases lt : a.1.val < r <;> simp only [high,lt,tail,src,if_true,if_false,List.map_cons,rename_edge]

/-- On the suffix the right exclusives below the stationary owner
are still on P. Higher disks avoid the owner's peg I. -/
theorem mixed_upper (t : Nat) (bp : B ≠ P) (bq : B ≠ Q) (ne : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q) (ib : I ≠ B)
    (leg : LegalPath c xs) (all : ∀ i, Visits xs i)
    (ob : Avoids B (word c xs)) (oq : Avoids Q (word c xs))
    (lockedI : Avoids I (high r c xs)) (low : ∀ i, i.val < r → c i = P) :
    Score (2^(t+1)) (word c xs) (2*2^(t+1)*n+1)
      (towerChargeAt 1 t + 2*2^(t+1)) := by
  obtain ⟨l,w⟩ := fold_path bq leg ob oq
  let d := foldPeg B Q ∘ c
  let zs := sendMoves (omitPeg B) xs
  have hit : ∀ i, Visits zs i := fun i => (visits_send ..).mpr (all i)
  have away : Avoids (omitPeg B Q) (word d zs) := by
    rw [show word d zs = _ from w]
    exact ob.mapOmit oq bq
  have start : ∀ i, i.val < r → d i = omitPeg B P := by
    intro i lt
    simp [d,low i lt,foldPeg,bp.symm]
  have payment : Repay t n 0 (word d zs) := by
    by_cases big : r < n
    · have lock : Avoids (omitPeg B I) (high r d zs) := by
        rw [show high r d zs = _ from fold_high ob oq r]
        exact (ob.sub (high_sub ..)).mapOmit lockedI ib.symm
      have mixed : Mixed d zs r (fun _ => False) (omitPeg B P) (omitPeg B Q) (omitPeg B I) :=
        ⟨fun e => ne (omit_inj bp.symm bq.symm e),
          ⟨fun e => ip (omit_inj ib bp.symm e),fun e => iq (omit_inj ib bq.symm e)⟩,
          l,hit,away,lock,fun i lt _ => start i lt,fun _ h => h.elim,fun _ h => h.elim,
          first_empty big hit⟩
      simpa [count_none,credit] using mixed_price mixed t
    · have eq : d = (fun _ => omitPeg B P) := funext (fun i => start i (by omega))
      have tw : Tower n (omitPeg B P) (word d zs) :=
        ⟨zs,by rw [← eq]; exact l,hit,by rw [eq]; exact .refl _⟩
      exact (towerFourOff t tw away).repay (Nat.two_pow_pos _)
  unfold Repay at payment
  have pull := payment.map (liftPeg B) (fun _ _ => lift_inj _)
  rw [show word d zs = _ from w,ob.restore,Nat.add_zero (2*2^(t+1)*n),← tower_charge] at pull
  exact pull

theorem prefix_three (t : Nat) {W : Word 6} (play : Plays n W)
    (ne : P ≠ Q) (ip : I ≠ P) (iq : I ≠ Q)
    (op : Avoids P W) (oq : Avoids Q W) (oi : Avoids I W) :
    2*2^(t+1)*n ≤ W.length + General.K 0 (t+1) := by
  have u := op.mapOmit oq ne
  have v := op.mapOmit oi ip.symm
  have w := u.mapOmit v (fun e => iq (omit_inj ip ne.symm e.symm))
  have h := Support.play (threeLine (t+1)) (((play.omit op).omit u).omit w)
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  simpa only [List.length_map,General.K] using h

/-- Move a size boundary through a projection, allowing an empty upper part. -/
theorem rank_boundary (S : Fin n → Prop) (r : Nat) :
    ∃ s, ∀ i : Fin (ranks S).length, s ≤ i.val ↔ r ≤ ((ranks S).get i).val := by
  by_cases ex : ∃ i : Fin n, S i ∧ r ≤ i.val
  · obtain ⟨s,_,h⟩ := rankCut S r ex
    exact ⟨s,h⟩
  refine ⟨(ranks S).length,fun i => ⟨fun h => False.elim (by omega),fun h => ?_⟩⟩
  exact False.elim (ex ⟨_,(members S _).mpr ⟨i,rfl⟩,h⟩)

theorem mixed_active (t : Nat) (bp : B ≠ P) (bq : B ≠ Q) (ne : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q) (ib : I ≠ B)
    (leg : LegalPath c xs) (ob : Avoids B (word c xs)) (oq : Avoids Q (word c xs))
    (lockedI : Avoids I (high r c xs)) (low : ∀ i, i.val < r → c i = P) :
    Score (2^(t+1)) (word c xs) (2*2^(t+1)*count (Visits xs)+1)
      (towerChargeAt 1 t + 2*2^(t+1)) := by
  obtain ⟨ys,h⟩ := focusRanks (Visits xs) leg
  obtain ⟨s,e⟩ := rank_boundary (Visits xs) r
  have all j := h.hit j ((members (Visits xs) _).mpr ⟨j,rfl⟩)
  apply Score.mono _ h.letters
  exact mixed_upper t bp bq ne ip iq ib h.legal all (ob.sub h.letters) (oq.sub h.letters)
    (lockedI.sub (h.upper r s (fun j a => (e j).mp a)))
    (fun j lt => low _ (Nat.lt_of_not_ge (fun le => (Nat.not_le_of_lt lt) ((e j).mpr le))))

/-- The full four-peg prefix price suffices when the barrier is I.
Otherwise the prefix is charged on three pegs and the suffix is mixed.
The latter estimate also pays for any disk active on both pieces. -/
theorem upper_pair (t : Nat) (bp : B ≠ P) (bq : B ≠ Q) (ne : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q)
    (leg : LegalPath c (pre++post)) (hit : ∀ i, Visits (pre++post) i)
    (op : Avoids P (word c pre)) (oi : Avoids I (word c pre))
    (oq : Avoids Q (word c (pre++post))) (ob : Avoids B (word (run c pre) post))
    (lock : Avoids I (high r (run c pre) post))
    (low : ∀ i, i.val < r → run c pre i = P) :
    Score (2^(t+1)) (word (run c pre) post) (2*2^(t+1)*n+1)
      (towerChargeAt 1 t + General.K 0 (t+1) + 2*2^(t+1) + pre.length) := by
  rw [word_append] at oq
  by_cases ib : I = B
  · subst B
    obtain ⟨S,m⟩ := common_pegs ne ip iq
    have inside : Inside S (word c pre) := by
      intro X out
      by_cases p : X = P
      · exact p.symm ▸ op
      by_cases q : X = Q
      · exact q.symm ▸ oq.parts.1
      have e : X = I := Classical.byContradiction (fun i => out ((m.mem X).mpr ⟨p,q,i⟩))
      exact e.symm ▸ oi
    have play : Plays n (word c pre ++ word (run c pre) post) :=
      ⟨c,pre++post,leg,hit,word_append ..⟩
    have price := short_prepared m play inside (.refl _) oq.parts.2 ob t
    apply price.weaken
    rw [free_charge 0 t,show 0+1=1 by decide,length_word]
    have := Nat.two_pow_pos (t+1)
    omega
  obtain ⟨l,v⟩ := (legalPath_append ..).mp leg
  have h := prefix_three t (active _ _ l) ne ip iq op oq.parts.1 oi
  rw [length_word] at h
  have total := congrArg (fun a => 2*2^(t+1)*a)
    (count_union (A := Visits pre) (B := Visits post) (fun i => (visits_append ..).mp (hit i)))
  simp only [Nat.mul_add] at total
  apply (mixed_active t bp bq ne ip iq ib v ob oq.parts.2 lock low).weaken
  omega

def ExclusiveAbove (left : List (Move n p)) (r : Nat) (i : Fin n) :=
  r ≤ i.val ∧ ¬Visits left i

/-- Right moves above the cut on disks also active on the left. -/
def Discard (left : List (Move n p)) (r : Nat) (i : Fin n) :=
  r ≤ i.val ∧ Visits left i

theorem split_above (left : List (Move n p)) (r : Nat) (d : Board n p)
    (zs : List (Move n p)) :
    work (ExclusiveAbove left r) zs + work (Discard left r) zs = (high r d zs).length := by
  have part : work (fun i => r ≤ i.val) zs =
      work (ExclusiveAbove left r) zs + work (Discard left r) zs := by
    apply work_partition
    · intro i _
      by_cases v : Visits left i <;> simp [v,ExclusiveAbove,Discard]
    exact fun _ a b => a.2 b.2
  have sum := work_split (A := fun i => i.val < r) (B := fun i => r ≤ i.val) (xs := zs)
    (fun i a b => Nat.not_le_of_lt a b) (fun i _ => Nat.lt_or_ge _ _)
  have len := split_cost r d zs
  omega

/-- The estimate after projection onto the actual upper exclusives.
There can be inactive ranks between any two selected ranks. -/
theorem Cut.upper_score (h : Cut c xs P Q r pre post B)
    (o : Oriented c left xs P Q f) (t : Nat) :
    Score (2^(t+1)) (high r (run c pre) post)
      (2*2^(t+1)*count (ExclusiveAbove left r)+1 + work (Discard left r) xs)
      (towerChargeAt 1 t + General.K 0 (t+1) + 2*2^(t+1) + (high r c pre).length) := by
  let S := ExclusiveAbove left r
  let F := (ranks S).get
  have mem (i) : S (F i) := (members S _).mpr ⟨i,rfl⟩
  obtain ⟨u,a⟩ := focusRanks S h.parts.1
  obtain ⟨v,b⟩ := focusRanks S h.parts.2
  obtain ⟨s,e⟩ := rank_boundary S f.val
  have au := a.upper r 0 (fun i _ => (mem i).1)
  have bv := b.upper r 0 (fun i _ => (mem i).1)
  rw [high_zero] at au bv
  have hi := locked f (Nat.le_refl _) c xs o.q o.fixed
  rw [h.split,high_append] at hi
  have down (i) (lt : i.val < s) : c (F i) = P ∧ ¬Visits u i := by
    have sm : F i < f := Nat.lt_of_not_ge (fun ge => (Nat.not_le_of_lt lt) ((e i).mpr ge))
    have seen := (o.cover _).resolve_left (mem i).2
    have src : c (F i) = P := Classical.byContradiction (fun no =>
      (mem i).2 (o.first _ sm no (o.offQ.start seen)).1)
    exact ⟨src,fun hit => (h.before.sub au).start hit src⟩
  have first : Avoids (c f) (word (c ∘ F) u) := by
    rw [← high_zero]
    exact avoids_band (hi.parts.1.sub (a.upper _ s (fun i le => (e i).mp le)))
      (fun i _ lt hit => False.elim ((down i lt).2 hit))
  have both := a.append b
  have all (i) : Visits (u++v) i := by
    apply both.hit
    rw [← h.split]
    exact (o.cover _).resolve_left (mem i).2
  have lock := hi.parts.2.sub (b.upper _ s (fun i le => (e i).mp le))
  have avoid := o.offQ
  rw [h.split] at avoid
  have paid := upper_pair t h.away h.other o.ne o.fp o.fq both.legal all
    (h.before.sub au) first (avoid.sub both.letters) (by rw [a.last]; exact h.after.sub bv)
    (r := s) (by rw [a.last]; exact lock)
    (fun i lt => (run_stationary _ i _ (fun m hm eq => (down i lt).2 ⟨m,hm,eq⟩)).trans
      (down i lt).1)
  rw [a.last] at paid
  apply paid.sub bv
  rw [h.split,work_append,length_word,b.len,a.len]
  have l := split_above left r c pre
  have z := split_above left r (run c pre) post
  change 2*2^(t+1)*(ranks S).length + 1 + _ + _ + _ ≤ _
  unfold S
  omega

variable {b : Fin n} {mid : List (Move n 6)}

theorem Located.exclusive_count (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) :
    count (fun i => ¬Visits left i) = count (Ordinary c xs P b) +
      count (ExclusiveAbove left r) := by
  apply count_union_disjoint
  · intro i
    constructor
    · intro no
      by_cases ge : r ≤ i.val
      · exact .inr ⟨ge,no⟩
      have a := (o.cover _).resolve_left no
      have lt := Nat.lt_of_not_ge ge
      exact .inl ⟨Nat.lt_of_lt_of_le lt loc.bound,a,Classical.byContradiction
        (fun op => no (o.shared (Nat.le_trans loc.bound loc.upper) i ⟨lt,a⟩ op))⟩
    · rintro (ord|top)
      · exact fun hit => o.offP.start hit ord.2.2
      exact top.2
  · exact fun i ord top => Nat.not_le_of_lt (loc.ordinary i ord) top.1

/-- Both low-prefix work and the activation of every low disk are
credited. The replay of the upper disks starts at v, with no loss at
the join, since all low disks are live there. -/
theorem Located.right_with_discard (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs) :
    work (fun i => i.val < r) (pre++mid) + 2^(t+1)*count (Shares c xs P r) +
        towerChargeAt 2 t + work (Discard left r) xs + 2 <
      2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + 2*2^(t+1)*(t+4) := by
  apply Nat.lt_of_not_ge
  intro enough
  apply short
  obtain ⟨j,V,play,sub,pay⟩ := loc.cut.upper_score o t
  obtain ⟨a,Z,z,inc,size,len⟩ :=
    restore_low loc.cut.parts.2 loc.cut.bound loc.cut.live sub play
  have incl : (word (run c (pre++mid)) post).Sublist (word c xs) := by
    rw [loc.cut.split,word_append]
    exact List.sublist_append_right ..
  refine ⟨a,Z,z,inc.trans incl,?_⟩
  have split := split_cost r c (pre++mid)
  have full := congrArg List.length loc.cut.split
  rw [List.length_append] at full
  have low := Nat.mul_le_mul_left (2^(t+1)) size
  rw [loc.group_size,Nat.mul_add,Nat.mul_add] at low
  have k : General.K 0 (t+1)+1+2*2^(t+1) = 2*2^(t+1)*(t+4) := by
    rw [General.K,three_exact,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,
      show t+4=t+1+2+1 by omega,Nat.mul_succ _ (t+1+2)]
  rw [loc.exclusive_count o,Nat.mul_add,Nat.mul_assoc 2 _ (count (Ordinary c xs P b)),
    length_word,show 0+2=2 by decide]
  omega

theorem Located.right_budget (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs) :
    work (fun i => i.val < r) (pre++mid) + 2^(t+1)*count (Shares c xs P r) +
        towerChargeAt 2 t + 2 <
      2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + 2*2^(t+1)*(t+4) := by
  have h := loc.right_with_discard o short
  omega

/-- There are at most 2l-1 low shares, where l=t+4. -/
theorem Located.share_limit (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs) (pos : 1 ≤ t) :
    count (Shares c xs P r) + 1 ≤ 2*(t+4) := by
  have budget := loc.right_budget o short
  have line := loc.ordinary_line (i := 1) pos (fun j _ => five j)
  rw [show 1+1=2 by decide] at line
  have le := work_mono (A := Ordinary c xs P b) (C := fun i => i.val < r)
    loc.ordinary pre
  rw [work_append] at budget
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul_left (2^(t+1)) bad
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at h
  omega

end Hanoi.Replay.Switch
