import HanoiReplaySwitchObserve

/-! A complete interval after an observation forces the ordinary
tower to pay an additional half-slope per earlier visitor. This also
covers intervals straddling the departure of the ordinary bottom. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation GatherBook

variable {n r t : Nat} {c : Board n 6} {P Q B : Fin 6} {f b d : Fin n}
    {xs pre mid post left front us : List (Move n 6)}

theorem Located.launch_head (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b)) :
    ∃ d X vs, Ordinary c xs P b d ∧ (∀ i, Ordinary c xs P b i → i ≤ d) ∧
      ¬Visits pre d ∧ LegalPath c (pre++(d,X)::vs) ∧ Avoids Q (word c (pre++(d,X)::vs)) ∧
      (mid = (d,X)::vs ∨ (mid = [] ∧ vs = [])) := by
  rcases loc.start with ⟨_,empty⟩ | ⟨d,D,vs,hd,max,eq,idle,_⟩
  · rw [count_zero empty] at ord; omega
  cases mid with
  | nil =>
    simp only [List.nil_append] at eq
    have leg := loc.cut.legal
    have off := loc.cut.off
    rw [loc.cut.split,List.append_nil,eq,← List.singleton_append,← List.append_assoc] at leg off
    rw [word_append] at off
    exact ⟨d,D,[],hd,max,idle,((legalPath_append ..).mp leg).1,off.parts.1,.inr ⟨rfl,rfl⟩⟩
  | cons a mid =>
    have first := (List.cons.inj eq).1
    subst a
    exact ⟨d,D,mid,hd,max,idle,loc.cut.parts.1,loc.cut.avoids.1,.inl rfl⟩

theorem Located.observed_move (loc : Located c xs P Q f b pre mid post r B)
    (split : pre = front++us)
    (full : Complete P Q (high r (run c front) (us++mid))) {i : Fin n}
    (low : Low xs r i) (away : run c front i ≠ P) : Visits (us++mid) i := by
  have leg := loc.cut.parts.1
  rw [split,List.append_assoc,legalPath_append] at leg
  have fq : run c front i ≠ Q := fun h => loc.cut.off.stays (loc.cut.off.start low.2)
    ⟨front,us++mid++post,by rw [loc.cut.split,split]; simp,h⟩
  obtain ⟨m,mem,hit⟩ := full _ away fq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  apply Classical.byContradiction
  intro no
  have stop := locked i (Nat.le_of_lt low.1) _ _ leg.2 no
  exact hit.elim (fun h => (stop e he).1 h.symm) (fun h => (stop e he).2 h.symm)

theorem Located.observed_tower (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (split : pre = front++us)
    (full : Complete P Q (high r (run c front) (us++mid)))
    (any : 0 < count (Touched c xs P r front))
    (large : 4 ≤ count (Ordinary c xs P b) + count (Touched c xs P r front)) (t : Nat) :
    2^(t+2)*count (Ordinary c xs P b) + towerChargeAt 1 (t+1) +
      2^(t+1)*count (Touched c xs P r front) + work (Touched c xs P r front) front ≤
      work (fun i => Ordinary c xs P b i ∨ Touched c xs P r front i) (pre++mid)
        + towerChargeAt 2 (t+1) := by
  let O := Ordinary c xs P b
  let T := Touched c xs P r front
  let S := fun i => O i ∨ T i
  obtain ⟨d,X,vs,hd,max,idle,leg,off,tail⟩ := loc.launch_head ord
  rw [split] at leg off idle
  have first := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
  have wait : ¬Visits front d := fun v => idle ((visits_append ..).mpr (.inl v))
  have atP (i) (si : S i) : AtPeg c front i P :=
    si.elim (fun oi => ⟨[],front,rfl,oi.2.2⟩) (fun ti => ti.2)
  have low (i) (si : S i) : Low xs r i :=
    si.elim (fun oi => ⟨loc.ordinary _ oi,oi.2.1⟩) (fun ti => ti.1.1)
  have live (i) (si : S i) (hit : Visits front i) : Visits (us++(d,X)::vs) i := by
    by_cases pos : run c front i = P
    · have lt := below_waiting first atP si (.inl hd) hit wait
      have step : Legal (run c (front++us)) (d,X) := ((legalPath_append ..).mp leg).2.1
      have away := (step.2 i lt).1
      have stay := run_stationary c d (front++us) (fun a h e => idle ⟨a,h,e⟩)
      apply Classical.byContradiction
      intro no
      have unchanged := run_stationary (run c front) i us (fun a h e =>
        no ⟨a,List.mem_append_left _ h,e⟩)
      rw [stay,hd.2.2,run_append,unchanged] at away
      exact away pos
    have act := loc.observed_move split full (low i si) pos
    rcases tail with eq|⟨eq,_⟩
    · rwa [eq] at act
    rw [eq,List.append_nil] at act
    exact (visits_append ..).mpr (.inl act)
  have pay := charged_observation t (S := S) (O := O) (T := T) leg off large
    (fun _ => Iff.rfl) (fun _ h => h.2.2) (fun _ h => h.1.2) (fun _ h => h.2) any
    (fun i si => loc.cut.off.start (low i si).2) hd max idle live
  have le : work S vs ≤ work S mid := by
    rcases tail with eq|⟨eq,h⟩
    · rw [eq]; simp [work,List.countP_cons]
    rw [eq,h]; exact Nat.le_refl _
  rw [← split] at pay
  rw [work_append]
  exact Nat.le_trans pay (Nat.add_le_add_right (Nat.add_le_add_left le _) _)

theorem Located.gate_cost (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (split : pre = front++us)
    (full : Complete P Q (high r (run c front) (us++mid)))
    (any : 0 < count (Touched c xs P r front))
    (large : 4 ≤ count (Ordinary c xs P b) + count (Touched c xs P r front)) (t : Nat) :
    2^(t+2)*count (Ordinary c xs P b) + towerChargeAt 1 (t+1) +
      2^(t+1)*count (Touched c xs P r front) + work (Shares c xs P r) front +
      max (count (Shares c xs P r) - count (Touched c xs P r front))
        (work (fun i => Shares c xs P r i ∧ ¬Touched c xs P r front i) (us++mid)) ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 (t+1) := by
  let O := Ordinary c xs P b
  let S := Shares c xs P r
  let T := Touched c xs P r front
  let U := fun i => S i ∧ ¬T i
  let A := fun i => O i ∨ T i
  have size : count U + count T = count S := remove_size (fun _ h => h.1)
  have move (i) (ui : U i) : Visits (us++mid) i :=
    loc.observed_move split full ui.1.1 (fun hit => ui.2 ⟨ui.1,hit ▸ AtPeg.final _ _ _⟩)
  have active := work_many (k := 1) (S := U) (xs := us++mid)
    (fun i ui => work_seen (move i ui))
  have share : work S front = work T front + work U front := by
    apply work_partition
    · intro i _
      by_cases h : T i
      · exact ⟨fun _ => .inl h,fun _ => h.1⟩
      simp [U,h]
    exact fun _ yes no => no.2 yes
  have parts : work (fun i => i.val < r) (pre++mid) = work A (pre++mid) + work U (pre++mid) := by
    apply work_partition
    · intro i hit
      constructor
      · intro lt
        have v : Visits xs i := by rw [loc.cut.split,visits_append]; exact .inl hit
        by_cases onP : c i = P
        · exact .inl (.inl ⟨Nat.lt_of_lt_of_le lt loc.bound,v,onP⟩)
        by_cases ti : T i
        · exact .inl (.inr ti)
        exact .inr ⟨⟨⟨lt,v⟩,onP⟩,ti⟩
      rintro ((oi|ti)|ui)
      · exact loc.ordinary _ oi
      · exact ti.1.1.1
      · exact ui.1.1.1
    exact fun _ ai ui => ai.elim (fun oi => ui.1.2 oi.2.2) ui.2
  have bill := loc.observed_tower ord split full any large t
  have tail : work U (pre++mid) = work U front + work U (us++mid) := by
    rw [split,List.append_assoc,work_append]
  change 2^(t+2)*count O + towerChargeAt 1 (t+1) + 2^(t+1)*count T + work T front ≤
    work A (pre++mid) + towerChargeAt 2 (t+1) at bill
  rw [parts,tail]
  change 2^(t+2)*count O + towerChargeAt 1 (t+1) + 2^(t+1)*count T +
    work S front + max (count S - count T) (work U (us++mid)) ≤ _
  omega

/-- At level five with six shares, the fourth first entry leaves
a suffix whose requests avoid at least one common peg. -/
theorem Located.fourth_missed (loc : Located c xs P Q f b pre mid post r B)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (six : count (Shares c xs P r) = 6)
    (split : pre = front++us) (many : 4 ≤ count (Touched c xs P r front)) :
    ¬Complete P Q (high r (run c front) (us++mid)) := by
  intro full
  have ord := rg.level_five.1
  have cost := loc.gate_cost (by omega) split full (by omega) (by omega) 0
  have active := work_many (k := 1) (S := Touched c xs P r front) (xs := front)
    (fun i h => work_seen (Classical.byContradiction (fun no => h.1.2 (h.2.start_of_idle no))))
  have le := work_mono (A := Touched c xs P r front) (C := Shares c xs P r)
    (fun _ h => h.1) front
  have upper := rg.level_five.2.2.2.2.2.2
  have charge := level_five_constants.2.2
  simp only [Nat.reduceAdd,Nat.reducePow] at cost
  omega

end Hanoi.Replay.Switch
