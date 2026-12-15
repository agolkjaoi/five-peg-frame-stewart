import HanoiReplaySwitchBefore

/-! At level five, after the last first entry of a share, either
another share must still respond to every complete scan or the
available budget limits the number of scans directly. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Gates

variable {n r t j k : Nat} {c : Board n 6} {P Q B A : Fin 6} {f b : Fin n}
    {xs pre mid post left front us : List (Move n 6)} {w : Word 6}

theorem Located.paid_scan (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (split : pre = front++us) (h : Scan P Q r (run c front) (us++mid) k)
    (sm : j ≤ 6)
    (room : j + count (Touched c xs P r front) ≤ count (Shares c xs P r))
    (pay : 2^(t+1)*(count (Ordinary c xs P b)+count (Shares c xs P r)) +
        towerChargeAt 1 t + (work (Shares c xs P r) front - count (Touched c xs P r front)) +
        (k+2)*limit j ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t +
        2*2^(t+1)*j + (count (Shares c xs P r)-j)) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  let S := Shares c xs P r
  let D := Touched c xs P r front
  let T := fun i => S i ∧ ¬D i
  have sz : count T + count D = count S := remove_size (fun _ h => h.1)
  change j + count D ≤ count S at room
  obtain ⟨J,inc,size⟩ := choose_size (S := T) (d := j) (by omega)
  have sub (i) (hi : J i) := (inc i hi).1
  have free (i) (hi : J i) : ¬AtPeg c front i P := fun h => (inc i hi).2 ⟨sub i hi,h⟩
  have init (i) (hi : J i) : CommonPeg P Q (run c front i) :=
    ⟨fun h => free i hi (h ▸ AtPeg.final _ _ _),
      fun eq => loc.cut.off.stays (loc.cut.off.start (sub i hi).1.2)
      ⟨front,us++mid++post,by rw [loc.cut.split,split]; simp,eq⟩⟩
  have svc := h.tiny o.ne ⟨loc.cut.away,loc.cut.other⟩ (by omega : count J ≤ 6) init
  apply Service.can_clear (start := front) (rest := us++mid) (by rw [split,List.append_assoc])
    sub free svc
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have amount : count E + count J = count (Shares c xs P r) := remove_size sub
  have credit := work_many (k := 1) (xs := left) (S := E) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have erased := work_mono (A := E) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  have part : work S front = work D front + work T front := by
    apply work_partition
    · intro i _
      by_cases h : D i
      · exact ⟨fun _ => .inl h,fun _ => h.1⟩
      simp [T,h]
    exact fun _ d e => e.2 d
  have visits := work_many (k := 1) (S := D) (xs := front) (fun _ h =>
    work_seen (Classical.byContradiction (fun v => h.1.2 (h.2.start_of_idle v))))
  have uses : work J front + count D ≤ work S front := by
    have := work_mono inc front
    omega
  unfold S D at uses
  have le := count_subset sub
  rw [Budget,loc.group_size,show 0+1=1 by rfl,show 0+2=2 by rfl,size]
  rw [size] at le
  have id := congrArg (fun v => 2*2^(t+1)*v)
    (Nat.sub_add_cancel (show j ≤ count (Ordinary c xs P b) + count (Shares c xs P r) by omega))
  simp only [Nat.mul_add,Nat.mul_assoc 2] at id pay ⊢
  omega

theorem Scan.full_of_pos (h : Scan P Q r c xs k) (pos : 0 < k) :
    Complete P Q (high r c xs) :=
  Classical.byContradiction (fun no => Nat.ne_of_gt pos (h.zero_of_missed no))

theorem Located.discard_after (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (split : pre = front++us) (h : Scan P Q r (run c front) (us++mid) k) :
    k ≤ 2*work (Discard left r) xs := by
  have all := loc.cut.discard_cost o
  rw [split,List.append_assoc] at all
  have le := h.overlap all.suffix
  rw [loc.cut.split,split,List.append_assoc front,work_append,work_append]
  omega

theorem Located.unvisited_cost (loc : Located c xs P Q f b pre mid post r B)
    (split : pre = front++us) (h : Scan P Q r (run c front) (us++mid) k)
    (none : mid = []) (room : count (Touched c xs P r pre) < count (Shares c xs P r)) :
    k ≤ work (fun i => Shares c xs P r i ∧ ¬Touched c xs P r front i) (us++mid) := by
  subst mid
  rw [List.append_nil] at h ⊢
  obtain ⟨i,si,free⟩ : ∃ i, Shares c xs P r i ∧ ¬AtPeg c pre i P := by
    apply Classical.byContradiction
    intro fail
    exact Nat.not_le_of_lt room (count_subset (fun j sj => ⟨sj,
      Classical.byContradiction (fun no => fail ⟨j,sj,no⟩)⟩))
  let U := fun i => Shares c xs P r i ∧ ¬Touched c xs P r front i
  have hi : U i := ⟨si,fun t => free (by rw [split]; exact t.2.front _)⟩
  have le := work_mono (A := fun j => j=i) (C := U) (fun _ eq => eq.symm ▸ hi) us
  have rate : IntervalCost P Q r (fun j => j=i) (run c front) us 1 := by
    intro a z v eq full
    have away : run c (front++a) i ≠ P :=
      fun hit => free ⟨_,z++v,by simp [split,eq],hit⟩
    have leg := loc.cut.parts.1
    rw [List.append_nil,split,eq,List.append_assoc a,← List.append_assoc front,
      legalPath_append] at leg
    have awayQ : run c (front++a) i ≠ Q := fun hit => loc.cut.off.stays (loc.cut.off.start si.1.2)
      ⟨_,z++v++post,by simp [loc.cut.split,split,eq],hit⟩
    obtain ⟨m,mem,hit⟩ := full _ (by rwa [run_append] at away) (by rwa [run_append] at awayQ)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    apply work_seen
    apply Classical.byContradiction
    intro idle
    rw [run_append] at leg
    have stop := locked i (Nat.le_of_lt si.1.1) _ _ ((legalPath_append ..).mp leg.2).1 idle
    exact hit.elim (fun x => (stop e he).1 x.symm) (fun x => (stop e he).2 x.symm)
  have bill := h.cost (S := fun j => j=i) (fun j eq => eq.symm ▸ si.1.1) rate
  change k ≤ work U us
  omega

theorem touch_extra (front us : List (Move n 6)) (xs : List (Move n 6)) (P : Fin 6)
    (c : Board n 6) (r : Nat) :
    work (Shares c xs P r) front - count (Touched c xs P r front) +
      count (Touched c xs P r (front++us)) ≤ work (Shares c xs P r) (front++us) := by
  let S := Shares c xs P r
  let D := Touched c xs P r front
  let T := Touched c xs P r (front++us)
  let E := fun i => T i ∧ ¬D i
  have sz : count E + count D = count T := remove_size (fun _ h => ⟨h.1,h.2.front _⟩)
  have prior := work_many (k := 1) (S := D) (xs := front) (fun _ h =>
    work_seen (Classical.byContradiction (fun v => h.1.2 (h.2.start_of_idle v))))
  have after := work_many (k := 1) (S := E) (xs := us) (by
    intro i h
    have new := h.1.2.split.resolve_left (fun a => h.2 ⟨h.1.1,a⟩)
    apply work_seen
    exact Classical.byContradiction fun no =>
      h.2 ⟨h.1.1,(new.start_of_idle no) ▸ AtPeg.final c front i⟩)
  have l := work_mono (A := D) (C := S) (fun _ h => h.1) front
  have y := work_mono (A := E) (C := S) (fun _ h => h.1.1) us
  rw [work_append]
  change work S front - count D + count T ≤ work S front + work S us
  omega

theorem Scan.add_low {a : Move n 6} (small : a.1.val < r)
    (h : Scan P Q r (place c a.1 a.2) xs k) :
    Scan P Q r c (a::xs) k := by
  cases h with
  | stop few => exact .stop (by simpa only [high,if_pos small] using few)
  | @step _ u x v _ big few full tail =>
    exact .step (us := a::u) big (by simpa only [high,if_pos small] using few)
      (by simpa only [List.cons_append,high,if_pos small] using full) tail

/-- Choose the final first entry. At least one disk is still
eligible just before it, and when the last share never enters,
that share pays one move per complete interval. -/
theorem Located.five_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (five : count (Shares c xs P r) = 5)
    (cases : count (Touched c xs P r pre) = 5 ∨
      (count (Touched c xs P r pre) = 4 ∧ work (fun i => i.val < r) mid = 0)) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  let g := count (Touched c xs P r pre)
  have nz : 4 ≤ g := by unfold g; omega
  obtain ⟨y,h,z,split,small,few,many⟩ := cut_entry (a := g-1)
    (pre := pre) (xs := xs) (c := c) (P := P) (r := r) (by unfold g; omega)
  have eq : pre = (y++[h])++z := by simp [split]
  have front : count (Touched c xs P r (y++[h])) = g := by
    have le := count_subset (J := Touched c xs P r (y++[h])) (S := Touched c xs P r pre)
      (fun _ t => ⟨t.1,by rw [eq]; exact t.2.front _⟩)
    unfold g at *
    omega
  obtain ⟨k,runScan⟩ := scan (by decide : 5 ≤ 6)
    (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r (run c (y++[h])) (z++mid)
  have earlier : Scan P Q r (run c y) ((h::z)++mid) k := by
    rw [run_append] at runScan
    exact Scan.add_low small runScan
  unfold g at *
  by_cases no : k = 0
  · apply loc.before_fits o (Nat.le_refl _) split earlier
    rw [five,no]
    rcases cases with big|little
    · exact ⟨1,by decide,by omega,by simp [limit]; omega⟩
    · exact ⟨2,by decide,by omega,by simp [limit]; omega⟩
  have ord := rg.level_five.1
  have cost := loc.gate_cost (by omega) eq (runScan.full_of_pos (by omega))
    (by omega) (by omega) 0
  have advance := touch_extra y [h] xs P c r
  apply loc.paid_scan (j := 1) o split earlier (by decide) (by omega)
  have charge := level_five_constants.2.2
  rw [five] at cost ⊢
  simp only [Nat.reduceAdd,Nat.reducePow,limit] at cost ⊢
  rcases cases with big|⟨little,m⟩
  · have limit := loc.right_with_discard o short
    have blocks := loc.discard_after o eq runScan
    rw [five] at limit
    simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at limit
    omega
  · have none : mid = [] := by
      apply Classical.byContradiction
      intro nonempty
      have start := loc.started_mid (by omega) nonempty
      have le := work_mono (C := fun i => i.val < r) loc.ordinary mid
      omega
    have moves := loc.unvisited_cost eq runScan none (by omega)
    omega

end Hanoi.Replay.Switch
