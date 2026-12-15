import HanoiReplaySwitchTwice

/-! Extract the last complete interval of a scan. The boundary
request may belong to two intervals. Being upper, it moves no low
disk and its overlap has zero cost on that projection. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r k : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs extra : List (Move n 6)}
    {S : Fin n → Prop}

theorem Scan.last_block (h : Scan P Q r c xs (k+1))
    (low : ∀ i, S i → i.val < r) (cost : IntervalCost P Q r S c xs 1) :
    ∃ x y, xs = x++y ∧ Complete P Q (high r (run c x) y) ∧ k ≤ work S x := by
  induction k generalizing c xs with
  | zero => exact ⟨[],xs,rfl,h.full_of_pos (by decide),Nat.zero_le _⟩
  | succ k ih =>
    cases h with
    | @step _ a m z _ big _ full tail =>
      have le := cost [] (a++[m]) z (by simp) full
      have skip : ¬S m.1 := fun v => Nat.not_le_of_gt (low _ v) big
      have empty : work S [m] = 0 := by simp [work,List.countP_cons,skip]
      rw [work_append,empty] at le
      obtain ⟨x,y,eq,endp,size⟩ := ih tail cost.suffix
      exact ⟨a++x,y,by rw [eq,List.append_assoc],by rwa [run_append],
        by rw [work_append]; omega⟩

theorem Scan.two_blocks (h : Scan P Q r c xs (k+2))
    (low : ∀ i, S i → i.val < r) (cost : IntervalCost P Q r S c xs 1)
    (leg : LegalPath c xs) (init : ∀ i, S i → c i ≠ Q) :
    ∃ x y, xs = x++y ∧ Complete P Q (high r (run c x) y) ∧
      k+1 ≤ work S x ∧ ∀ i, S i → c i ≠ P → Visits x i := by
  cases h with
  | @step _ a m z _ big _ full tail =>
    have le := cost [] (a++[m]) z (by simp) full
    have skip : ¬S m.1 := fun v => Nat.not_le_of_gt (low _ v) big
    have empty : work S [m] = 0 := by simp [work,List.countP_cons,skip]
    rw [work_append,empty] at le
    obtain ⟨x,y,eq,endp,size⟩ := tail.last_block low cost.suffix
    refine ⟨a++x,y,by rw [eq,List.append_assoc],by rwa [run_append],
      by rw [work_append]; omega,?_⟩
    intro i si ap
    obtain ⟨M,mem,hit⟩ := full _ ap (init _ si)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    rw [← List.singleton_append,← List.append_assoc] at leg
    apply (visits_append ..).mpr
    left
    apply Classical.byContradiction
    intro no
    have idle : ¬Visits (a++[m]) i := by
      rw [visits_append]
      exact fun v => v.elim no (fun ⟨d,hm,eq⟩ => skip
        ((List.mem_singleton.mp hm ▸ eq : m.1 = i).symm ▸ si))
    have stop := locked i (Nat.le_of_lt (low _ si)) _ _ ((legalPath_append ..).mp leg).1 idle
    exact hit.elim (fun h => (stop e he).1 h.symm) (fun h => (stop e he).2 h.symm)

theorem Located.split_last (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ k) (eq : pre = front++us)
    (h : Scan P Q r (run c front) (us++mid) (k+1))
    (cheap : IntervalCost P Q r (Low xs r) c (pre++mid) 1)
    (miss : ¬Complete P Q (high r (run c pre) mid)) :
    ∃ x y, us = x++y ∧ Complete P Q (high r (run c (front++x)) (y++mid)) ∧
      k ≤ work (Low xs r) x ∧ ∀ i, Low xs r i → run c front i ≠ P → Visits x i := by
  cases k with
  | zero => omega
  | succ k =>
    have path := loc.cut.parts.1
    rw [eq,List.append_assoc] at path cheap
    have init (i) (si : Low xs r i) : run c front i ≠ Q :=
      fun e => loc.cut.off.stays (loc.cut.off.start si.2)
        ⟨front,us++mid++post,by simp [loc.cut.split,eq],e⟩
    obtain ⟨x,y,part,full,le,act⟩ := h.two_blocks (S := Low xs r) (fun _ h => h.1)
      cheap.suffix ((legalPath_append ..).mp path).2 init
    rcases List.append_eq_append_iff.mp part with ⟨a,ha,hb⟩|⟨a,ha,hb⟩
    · exfalso
      apply miss
      rw [eq,hb,high_append,run_append]
      intro X xp xq
      rw [ha,run_append] at full
      obtain ⟨m,mem,hit⟩ := full X xp xq
      exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_right _ mem,hit⟩
    · exact ⟨x,a,ha,by rw [run_append,← hb]; exact full,le,act⟩

/-- Ordinary disks started at the observation paid the slope-two
tower line. The g share entries and the next g low moves supply
the other 2g units needed for the full low group. -/
theorem Located.started_paid (loc : Located c xs P Q f b pre mid post r B)
    (eq : pre = front++us) (all : ∀ i, Shares c xs P r i → AtPeg c front i P)
    (paid : count (Shares c xs P r) ≤ work (Low xs r) extra) :
    2*count (fun i => Low xs r i ∧ Visits front i) ≤ work (Low xs r) (front++extra)+5 := by
  let O := fun i => Ordinary c xs P b i ∧ Visits front i
  let U := fun i => Low xs r i ∧ Visits front i
  let S := Shares c xs P r
  have move (i) (si : S i) : Visits front i := Classical.byContradiction
    (fun no => si.2 ((all i si).start_of_idle no))
  have split (i) : U i ↔ O i ∨ S i := by
    constructor
    · intro ui
      by_cases atP : c i = P
      · exact .inl ⟨⟨Nat.lt_of_lt_of_le ui.1.1 loc.bound,ui.1.2,atP⟩,ui.2⟩
      exact .inr ⟨ui.1,atP⟩
    rintro (oi|si)
    · exact ⟨⟨loc.ordinary i oi.1,oi.1.2.1⟩,oi.2⟩
    exact ⟨si.1,move i si⟩
  have apart (i) (oi : O i) (si : S i) := si.2 oi.1.2.2
  have sz := count_union_disjoint split apart
  have path := loc.cut.parts.1
  have avoid := loc.cut.avoids.1
  rw [eq,List.append_assoc] at path avoid
  rw [word_append] at avoid
  have lb := slope_before 0 (count O) (work O front) (by
    intro pos
    have h := tower_projection (i := 2) (S := O) ((legalPath_append ..).mp path).1
      avoid.parts.1 (P := P) (fun _ oi => oi.1.2.2) (fun _ oi => oi.2) pos
    omega)
  have share := work_many (k := 1) (S := S) (xs := front) (fun i h => work_seen (move i h))
  have cost : work U front = work O front + work S front :=
    work_partition _ (fun i _ => split i) apart
  have le := work_mono (A := U) (C := Low xs r) (fun _ h => h.1) front
  simp only [towerChargeAt,General.seed,show IntervalBound.tri 3 = 6 by rfl,
    show IntervalBound.tri 4 = 10 by rfl] at lb
  change count S ≤ _ at paid
  change 2*count U ≤ _
  rw [work_append]
  omega

theorem Located.long_impossible (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (large : 4 ≤ count (Low xs r))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us)
    (all : ∀ i, Shares c xs P r i → AtPeg c front i P)
    (any : ∃ i, Shares c xs P r i)
    (h : Scan P Q r (run c front) (us++mid) (k+1))
    (many : count (Shares c xs P r) ≤ k) : False := by
  have pos : 1 ≤ k := by
    obtain ⟨i,si⟩ := any
    have le := count_subset (J := fun j => j=i) (S := Shares c xs P r)
      (fun _ e => e.symm ▸ si)
    rw [count_one] at le
    omega
  obtain ⟨x,y,part,full,bill,act⟩ := loc.split_last pos eq h (loc.scan_cost (Nat.le_refl _) tight) miss
  have paid := loc.started_paid eq all (Nat.le_trans many bill)
  have split : pre = front++x++y := by rw [eq,part,List.append_assoc]
  obtain ⟨d,X,vs,hd,max,idle,leg,off,tail⟩ := loc.launch_head ord
  rw [split] at leg off idle
  have atP (i) (si : Low xs r i) : AtPeg c front i P := by
    by_cases onP : c i = P
    · exact ⟨[],front,rfl,onP⟩
    exact all _ ⟨si,onP⟩
  have some : ∃ i, Low xs r i ∧ Visits front i := by
    obtain ⟨i,si⟩ := any
    exact ⟨i,si.1,Classical.byContradiction (fun no => si.2 ((all _ si).start_of_idle no))⟩
  have sd : Low xs r d := ⟨loc.ordinary d hd,hd.2.1⟩
  have last (i) (si : Low xs r i) : i ≤ d := by
    by_cases onP : c i = P
    · exact max _ ⟨Nat.lt_of_lt_of_le si.1 loc.bound,si.2,onP⟩
    have v : Visits front i := Classical.byContradiction
      (fun no => onP ((atP _ si).start_of_idle no))
    have wait : ¬Visits front d := fun h => idle
      ((visits_append ..).mpr (.inl ((visits_append ..).mpr (.inl h))))
    have path := ((legalPath_append ..).mp ((legalPath_append ..).mp
      ((legalPath_append ..).mp leg).1).1).1
    exact Fin.le_of_lt (below_waiting path atP si sd v wait)
  have active (i) (si : Low xs r i) (out : run c (front++x) i ≠ P) :
      Visits (y++(d,X)::vs) i := by
    have v := loc.observed_move split full si out
    rcases tail with yes|⟨no,_⟩
    · rwa [yes] at v
    rw [no,List.append_nil] at v
    exact (visits_append ..).mpr (.inl v)
  have lower := gate_four leg off (fun _ h => loc.cut.off.start h.2) atP some large sd last
    idle act active paid
  rw [← split] at lower
  have le := work_mono (A := Low xs r) (C := fun i => i.val < r) (fun _ h => h.1) (pre++mid)
  rw [work_append] at le
  have tailLe : work (Low xs r) vs ≤ work (Low xs r) mid := by
    rcases tail with a|⟨a,b⟩
    · rw [a]; simp [work,List.countP_cons]
    rw [a,b]; exact Nat.le_refl _
  have charge := level_five_constants.2.2
  omega

/-- After the last entry, a positive scan count is at most g.
A scan then needs just one retained share. -/
theorem Located.last_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (small : count (Shares c xs P r) ≤ 5)
    (all : count (Touched c xs P r pre) = count (Shares c xs P r)) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  let g := count (Shares c xs P r)
  have nz := rg.positive
  obtain ⟨y,h,z,split,low,few,many⟩ := cut_entry (a := g-1)
    (pre := pre) (xs := xs) (c := c) (P := P) (r := r) (by unfold g; omega)
  have eq : pre = (y++[h])++z := by simp [split]
  unfold g at *
  have sz : count (Touched c xs P r (y++[h])) = count (Shares c xs P r) := by
    have le := count_subset (J := Touched c xs P r (y++[h])) (S := Shares c xs P r)
      (fun _ t => t.1)
    omega
  have seen (i) (si : Shares c xs P r i) : AtPeg c (y++[h]) i P := by
    have le := remove_size (S := Shares c xs P r) (D := Touched c xs P r (y++[h]))
      (fun _ h => h.1)
    apply Classical.byContradiction
    intro no
    have one := count_subset (J := fun j => j=i)
      (S := fun i => Shares c xs P r i ∧ ¬Touched c xs P r (y++[h]) i)
      (fun _ e => e.symm ▸ And.intro si (fun t => no t.2))
    rw [count_one] at one
    omega
  obtain ⟨k,runScan⟩ := scan (by decide : 5 ≤ 6)
    (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r (run c (y++[h])) (z++mid)
  have earlier : Scan P Q r (run c y) ((h::z)++mid) k := by
    rw [run_append] at runScan
    exact Scan.add_low low runScan
  cases k with
  | zero =>
    apply loc.before_fits o (Nat.le_refl _) split earlier
    exact ⟨1,by decide,by omega,by simp [limit]; omega⟩
  | succ k =>
    have ord := rg.level_five.1
    have charge := level_five_constants.2.2
    have large : 4 ≤ count (Low xs r) := by omega
    have room : k < count (Shares c xs P r) := by
      apply Nat.lt_of_not_ge
      exact loc.long_impossible (by omega) large tight
        (loc.few_after o short (Nat.le_refl _) tight) eq seen
        (loc.has_share (Nat.le_refl _) tight) runScan
    rw [loc.group_size,← sz] at large
    have cost := loc.gate_cost (by omega) eq (runScan.full_of_pos (by omega))
      (by omega) large 0
    have advance := touch_extra y [h] xs P c r
    apply loc.paid_scan (j := 1) o split earlier (by decide) (by omega)
    simp only [Nat.reduceAdd,Nat.reducePow,limit] at cost ⊢
    omega

/-- The level-five schedule now follows from the actual scans. -/
theorem level_five_schedules : BoundedSchedules 1 := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  apply Classical.byContradiction
  intro fail
  obtain ⟨cap,hard⟩ := loc.hard_five o short tight tests rg fail
  by_cases six : count (Shares c xs P r) = 6
  · exact fail (loc.six_clear o rg six (by omega))
  rcases hard with all|⟨five,other⟩|⟨eq,_⟩
  · exact fail (loc.last_clear o short tight rg (by omega) all)
  · exact fail (loc.five_clear o short rg five (.inr other))
  · contradiction

/-- Unrestricted six-peg replay price of weight four. -/
theorem level_five_price : Price 3 1 :=
  six_price (short_all 1) (schedules_of_remaining (Nat.le_refl _)
    (remaining_of_bounded (Nat.le_refl _) level_five_schedules))

end Hanoi.Replay.Switch
