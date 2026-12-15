import HanoiReplaySwitchChain

/-! Iterate over actual requests. Every nonfinal complete block ends
before launch. Its closing request is also in the following block and
has no effect on the selected low ranks. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a p z l : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs : List (Move n 6)}
    {S : Fin n → Prop}

theorem Located.next_interval {W : Fin n → Prop} (loc : Located c xs P Q f b pre mid post r B)
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+2))
    (small : ∀ i, W i → Low xs r i)
    (cheap : IntervalCost P Q r W (run c front) (us++mid) l)
    (miss : ¬Complete P Q (high r (run c pre) mid)) :
    ∃ x y, us = x++y ∧ Scan P Q r (run c (front++x)) (y++mid) (k+1) ∧
      l ≤ work W x ∧ ∀ i, Low xs r i → run c front i ≠ P → Visits x i := by
  generalize part : us++mid = all at h cheap
  cases h with
  | @step _ x m y _ big _ full tail =>
    have next := tail.full_of_pos (by omega)
    obtain ⟨v,cut,rest⟩ : ∃ v, us = x++v ∧ v++mid = m::y := by
      rcases List.append_eq_append_iff.mp part with ⟨a,ha,hb⟩|⟨a,ha,hb⟩
      · exfalso
        apply miss
        rw [eq,hb,high_append,run_append]
        rw [ha,run_append] at next
        intro X xp xq
        obtain ⟨m,mem,hit⟩ := next X xp xq
        exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_right _ mem,hit⟩
      exact ⟨a,ha,hb.symm⟩
    have bill := cheap [] (x++[m]) y (by simp) full
    have skip : ¬Low xs r m.1 := fun lo => Nat.not_le_of_gt lo.1 big
    have noW : ¬W m.1 := fun v => skip (small _ v)
    have zero : work W [m] = 0 := by simp [work,List.countP_cons,noW]
    rw [work_append,zero] at bill
    refine ⟨x,v,cut,by rw [run_append,rest]; exact tail,bill,?_⟩
    intro i si out
    have away : run c front i ≠ Q := fun e => loc.cut.off.stays (loc.cut.off.start si.2)
      ⟨front,us++mid++post,by simp [loc.cut.split,eq],e⟩
    have leg := loc.cut.parts.1
    rw [eq,List.append_assoc,part,legalPath_append] at leg
    obtain ⟨s,mem,hit⟩ := full _ out away
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    apply Classical.byContradiction
    intro no
    have idle : ¬Visits (x++[m]) i := by
      rw [visits_append]
      exact fun v => v.elim no (fun ⟨d,hm,e⟩ => skip
        ((List.mem_singleton.mp hm ▸ e : m.1 = i).symm ▸ si))
    have path : LegalPath (run c front) (x++[m]++y) := by simpa using leg.2
    have stop := locked i (Nat.le_of_lt si.1) _ _ ((legalPath_append ..).mp path).1 idle
    exact hit.elim (fun h => (stop e he).1 h.symm) (fun h => (stop e he).2 h.symm)

theorem Located.finish_reserve (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (eq : pre = front++us) (full : Complete P Q (high r (run c front) (us++mid)))
    (book : Reserve S c Q front a p z) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (t : Nat) :
    2^(t+1)*count S + towerChargeAt 1 t ≤
      p + (2^t*a - z) + work S (us++mid) + towerChargeAt 2 t := by
  obtain ⟨d,X,vs,hd,max,idle,leg,off,tail⟩ := loc.launch_head ord
  rw [eq] at leg off idle
  have wait : ¬Visits front d := fun v => idle ((visits_append ..).mpr (.inl v))
  have first := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
  have last (i) (si : S i) : i ≤ d := by
    by_cases moved : Visits front i
    · exact Fin.le_of_lt (below_waiting first atP si (incl _ hd) moved wait)
    exact max _ ⟨Nat.lt_of_lt_of_le (low i si).1 loc.bound,(low i si).2,
      (atP i si).start_of_idle moved⟩
  have active (i) (si : S i) (out : run c front i ≠ P) : Visits (us++(d,X)::vs) i := by
    have v := loc.observed_move eq full (low _ si) out
    rcases tail with yes|⟨no,_⟩
    · rwa [yes] at v
    rw [no,List.append_nil] at v
    exact (visits_append ..).mpr (.inl v)
  have cost := book.finish pos leg off (fun i si => loc.cut.off.start (low i si).2)
    atP some (incl _ hd) last idle active t
  have le : work S vs ≤ work S mid := by
    rcases tail with m|⟨m,v⟩
    · rw [m]; simp [work,List.countP_cons]
    rw [m,v]; exact Nat.le_refl _
  rw [work_append]
  omega

/-- Every nonfinal completion reduces the subsidy at the last gate
by at least l, up to saturation. There is no bound on the number
of observations, the slope index, or the number of disks. -/
theorem Located.iterate {W : Fin n → Prop} (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (small : ∀ i, W i → Low xs r i) (subW : ∀ i, S i → W i)
    (cheap : IntervalCost P Q r W (run c front) (us++mid) l)
    (book : Reserve S c Q front a p z) (pos : 1 ≤ p) (pace : l ≤ max a z)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (t : Nat) :
    2^(t+1)*count S + towerChargeAt 1 t ≤
      p + (2^t*a - (z + k*l)) + work W (us++mid) + towerChargeAt 2 t := by
  induction k generalizing front us p z with
  | zero =>
    have cost := loc.finish_reserve ord eq (h.full_of_pos (by omega))
      book pos low incl atP some t
    have le := work_mono subW (us++mid)
    omega
  | succ k ih =>
    obtain ⟨x,y,cut,tail,cost,outside⟩ := loc.next_interval eq h small cheap miss
    have path := loc.cut.parts.1
    have away := loc.cut.avoids.1
    rw [eq,cut,← List.append_assoc,List.append_assoc (front++x)] at path away
    rw [word_append] at away
    have le := work_mono subW x
    have next := book.advance (q := p + work W x) (y := z+l)
      pos ((legalPath_append ..).mp path).1 away.parts.1
      (fun i si => loc.cut.off.start (low i si).2) atP some
      (fun i si => outside i (low i si)) (by omega) (by omega) (by omega)
    have newCost : IntervalCost P Q r W (run c (front++x)) (y++mid) l := by
      rw [cut,List.append_assoc] at cheap
      rw [run_append]
      exact cheap.suffix
    have sub := ih (by rw [eq,cut,List.append_assoc]) tail newCost next (by omega) (by omega)
      (fun i si => (atP i si).front x) (by
        obtain ⟨i,si,hit⟩ := some
        exact ⟨i,si,(visits_append ..).mpr (.inl hit)⟩)
    rw [cut,List.append_assoc,work_append,Nat.succ_mul]
    omega

/-- Start at a board with a nonempty set of visitors. Only the cost
of one entry per visitor is reserved in the prefix. -/
theorem Located.chain_cost (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (cheap : IntervalCost P Q r (Low xs r) (run c front) (us++mid) l)
    (any : 0 < count (Touched c xs P r front))
    (pace : l ≤ count (Touched c xs P r front)) (t : Nat) :
    2^(t+1)*(count (Ordinary c xs P b) + count (Touched c xs P r front)) +
      towerChargeAt 1 t + (work (Shares c xs P r) front - count (Touched c xs P r front)) ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t +
        (2^t*count (Touched c xs P r front) - (count (Touched c xs P r front) + k*l)) := by
  let O := Ordinary c xs P b
  let T := Touched c xs P r front
  let S := fun i => O i ∨ T i
  let U := Shares c xs P r
  have low (i) (si : S i) : Low xs r i :=
    si.elim (fun oi => ⟨loc.ordinary i oi,oi.2.1⟩) (fun ti => ti.1.1)
  have onP (i) (si : S i) : AtPeg c front i P :=
    si.elim (fun oi => ⟨[],front,rfl,oi.2.2⟩) (fun ti => ti.2)
  have move (i) (ti : T i) : Visits front i :=
    Classical.byContradiction fun no => ti.1.2 (ti.2.start_of_idle no)
  have some : ∃ i, S i ∧ Visits front i := by
    apply Classical.byContradiction
    intro no
    have := count_zero (A := T) (fun i ti => no ⟨i,.inr ti,move i ti⟩)
    exact Nat.ne_of_gt any this
  have leg := loc.cut.parts.1
  have off := loc.cut.avoids.1
  rw [eq,List.append_assoc] at leg off
  rw [word_append] at off
  have book := reserve_start (O := O) (T := T) (S := S)
    ((legalPath_append ..).mp leg).1 off.parts.1 (fun _ => Iff.rfl)
    (fun _ oi => oi.2.2) (fun _ ti => ti.1.2) (fun _ ti => ti.2)
  change 0 < count T at any
  change l ≤ count T at pace
  have line := loc.iterate ord miss eq h (fun _ u => u) low cheap book (by omega) (by omega)
    low (fun _ s => .inl s) onP some t
  have sz : count S = count O + count T :=
    count_union_disjoint (fun _ => Iff.rfl) (fun _ oi ti => ti.1.2 oi.2.2)
  rw [sz] at line
  have share := work_many (S := T) (k := 1) (xs := front) (fun i ti => work_seen (move _ ti))
  have sl := work_mono (A := T) (C := U) (fun _ ti => ti.1) front
  have part : work (Low xs r) front = work O front + work U front := by
    apply work_partition
    · intro i _
      constructor
      · intro h
        by_cases e : c i = P
        · exact .inl ⟨Nat.lt_of_lt_of_le h.1 loc.bound,h.2,e⟩
        exact .inr ⟨h,e⟩
      exact fun v => v.elim (fun oi => ⟨loc.ordinary i oi,oi.2.1⟩) (fun ui => ui.1)
    exact fun _ oi ui => ui.2 oi.2.2
  have bill := work_mono (A := Low xs r) (C := fun i => i.val < r) (fun _ s => s.1) (pre++mid)
  rw [eq,List.append_assoc,work_append,part] at bill
  rw [eq,List.append_assoc]
  change 2^(t+1)*(count O + count T) + _ + (work U front - count T) ≤
    _ + towerChargeAt 2 t + (2^t*count T - (count T + k*l))
  omega

end Hanoi.Replay.Switch
