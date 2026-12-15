import HanoiReplaySwitchRange

/-! A request on the stationary owner's peg has to come from a
shared disk. A greedy scan can use such a request at most twice. -/
namespace Hanoi.Replay.Switch
open Essential General Gates

variable {n t r k : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)} {S : Fin n → Prop}

private theorem initial_work (xs : List (Move n 6)) (S : Fin n → Prop) :
    work S (xs.take 1) ≤ work S xs := by
  have eq := work_append S (xs.take 1) (xs.drop 1)
  rw [List.take_append_drop] at eq
  omega

/-- When the witness to each completion may itself be the shared
boundary letter, keep its multiplicity at the start of the suffix. -/
theorem Scan.overlap (h : Scan P Q r c xs k) (pay : IntervalCost P Q r S c xs 1) :
    k + work S (xs.take 1) ≤ 2*work S xs := by
  induction h with
  | @stop c zs _ => have := initial_work zs S; omega
  | @step c us x vs k big _ full _ ih =>
    have first := pay [] (us++[x]) vs (by simp) full
    have last := ih pay.suffix
    have nonempty : us ≠ [] := by
      rintro rfl
      simp only [List.nil_append,high,if_neg (Nat.not_lt_of_le big)] at full
      have := complete_many full
      omega
    have eq : (us++x::vs).take 1 = us.take 1 := by
      cases us with
      | nil => contradiction
      | cons => rfl
    have init := initial_work us S
    rw [work_append] at first
    rw [show (x::vs).take 1 = [x] by rfl] at last
    rw [eq,work_append]
    omega

/-- No exclusive disk can request I before the switch. -/
theorem Cut.discard_cost (h : Cut c xs P Q r pre post B)
    (o : Oriented c left xs P Q f) :
    IntervalCost P Q r (Discard left r) c pre 1 := by
  intro a z d split full
  have lock := locked f (Nat.le_refl _) c xs o.q o.fixed
  rw [h.split,split,high_append,high_append,high_append] at lock
  apply Nat.le_of_not_gt
  intro few
  have off : Avoids (c f) (high r (run c a) z) := by
    apply avoids_band lock.parts.1.parts.1.parts.2
    intro i ge lt hit
    have seen : Visits pre i := by
      rw [split,visits_append,visits_append]
      exact .inl (.inr hit)
    have p := off_start h.before ⟨ge,seen⟩
    have q := h.avoids.1.start seen
    have share := (o.first i lt p q).1
    have le := work_mono (A := fun j => j = i) (C := Discard left r)
      (fun _ eq => eq.symm ▸ And.intro ge share) z
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (work_seen hit) le) few)
  obtain ⟨m,mem,hit⟩ := full _ o.fp o.fq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact hit.elim (fun l => (off e he).1 l.symm) (fun l => (off e he).2 l.symm)

theorem Located.before_paid (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (h : Scan P Q r c pre k) :
    k + work (Discard left r) (pre.take 1) ≤ 2*work (Discard left r) xs := by
  have cost : IntervalCost P Q r (Discard left r) c pre 1 := by
    intro a z d split full
    exact loc.cut.discard_cost o a z (d++mid) (by rw [split,List.append_assoc]) full
  have le := h.overlap cost
  rw [loc.cut.split,work_append,work_append]
  omega

theorem Located.scan_bound (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs)
    (h : Scan P Q r c pre k) :
    k + 2*(work (Shares c xs P r) pre + work (fun i => i.val < r) mid +
      2^(t+1)*count (Shares c xs P r) + 3) ≤ 4*(2^(t+1)*(t+4)) := by
  have le := loc.before_paid o h
  have right := loc.right_with_discard o short
  have line := loc.prefix_line t
  have front (i) (hit : Visits pre i) : Visits xs i := by
    rw [loc.cut.split,List.append_assoc,visits_append]
    exact .inl hit
  rw [work_append,loc.group_work front,Nat.mul_assoc 2 _ (t+4)] at right
  omega

/-- The first complete interval before launch makes every share move.
Only those shares, all initially outside P, are projected. -/
theorem Located.share_scan (loc : Located c xs P Q f b pre mid post r B)
    (h : Scan P Q r c pre (k+1)) :
    ∃ V : Word 5, Plays (count (Shares c xs P r)) V ∧ V.length ≤ work (Shares c xs P r) pre := by
  have full : Complete P Q (high r c pre) := by
    cases h with
    | @step _ us x vs _ _ _ first _ =>
      rw [← List.singleton_append,← List.append_assoc,high_append]
      intro A ap aq
      obtain ⟨m,mem,hit⟩ := first A ap aq
      exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_left _ mem,hit⟩
  have leg := ((legalPath_append ..).mp loc.cut.parts.1).1
  have off := loc.cut.avoids.1
  rw [word_append] at off
  obtain ⟨V,v,len⟩ := complete_play (S := Shares c xs P r) leg off.parts.1
    (fun _ hi => hi.1.1) (fun _ hi => ⟨hi.2,loc.cut.off.start hi.1.2⟩) full
  exact ⟨V,v,Nat.le_of_eq len⟩

theorem Located.eight_no_scan (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (h : Scan P Q r c pre k) (many : 8 ≤ count (Shares c xs P r)) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨V,v,len⟩ := loc.share_scan h
    have size := v.size
    have budget := loc.scan_bound o short h
    omega

/-- If there is an ordinary bottom and just one spare low move, even
a single entry after launch is impossible. The bottom's own departure
would have to be paid first. -/
theorem Located.one_spare (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (spare : work (Shares c xs P r) pre + work (fun i => i.val < r) mid ≤ 1) :
    ∀ i, Shares c xs P r i → ¬AtPeg c (pre++mid) i P := by
  intro i si visit
  rcases visit.split with before | after
  · have two := entry_exit si.2 (loc.share_exit si) before
    have le := work_mono (A := fun j => j = i) (C := Shares c xs P r)
      (fun _ eq => eq.symm ▸ si) pre
    omega
  have hit : Visits mid i := Classical.byContradiction
    (fun idle => loc.share_exit si (after.start_of_idle idle))
  rcases loc.start with ⟨_,empty⟩ | ⟨d,D,vs,hd,_,split,_⟩
  · rw [count_zero empty] at ord; omega
  have ne : d ≠ i := fun e => si.2 (e ▸ hd.2.2)
  cases mid with
  | nil => simp [Visits] at hit
  | cons a mid =>
    have e : a = (d,D) := (List.cons.inj split).1
    subst a
    have seen := ((visits_cons ..).mp hit).resolve_left ne
    have le := work_mono (A := fun j => j = i) (C := fun j => j.val < r)
      (fun _ eq => eq.symm ▸ si.1.1) mid
    have one := work_seen seen
    have low := loc.ordinary d hd
    simp only [work,List.countP_cons,low,decide_true,ite_true] at spare le one
    omega

theorem Located.nine_free (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (h : Scan P Q r c pre k) (nine : count (Shares c xs P r) = 9) :
    ∀ i, Shares c xs P r i → ¬AtPeg c (pre++mid) i P := by
  have positive := (loc.range o short (Nat.le_refl _) tight).level_five.1
  have spare := loc.scan_bound o short h
  rw [nine] at spare
  exact loc.one_spare (by omega) (by omega)

end Hanoi.Replay.Switch
