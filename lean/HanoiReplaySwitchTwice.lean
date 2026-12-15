import HanoiReplaySwitchFive

/-! Two observations after every selected disk has visited P.
The first recovers slope two for every future first departure.
This includes a departure before the end of the observation interval. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r k : Nat} {c : Board n 6} {P Q B X : Fin 6} {f b d : Fin n}
    {xs pre mid post left front us vs extra : List (Move n 6)}
    {S : Fin n → Prop}

theorem visited_count (S : Fin n → Prop) (front : List (Move n 6)) :
    count (fun i => S i ∧ Visits front i) ≤ work S front := by
  have a := work_many (k := 1) (S := fun i => S i ∧ Visits front i)
    (xs := front) (fun _ h => work_seen h.2)
  have b := work_mono (A := fun i => S i ∧ Visits front i) (C := S)
    (fun _ h => h.1) front
  omega

theorem departed_count (atP : ∀ i, S i → AtPeg c front i P)
    (leg : LegalPath c (front++us++(d,X)::vs)) (sd : S d) (idle : ¬Visits (front++us) d) :
    count (fun j => S j ∧ j ≤ d) ≤ work S (front++us) + 1 := by
  have wait (i) (si : S i) (h : ¬Visits (front++us) i) : c i = P :=
    ((atP i si).front us).start_of_idle h
  have step : Legal (run c (front++us)) (d,X) := ((legalPath_append ..).mp leg).2.1
  have sub := count_subset (J := fun i => (S i ∧ i ≤ d) ∧ i ≠ d)
    (S := fun i => S i ∧ Visits (front++us) i) (by
      intro i h
      refine ⟨h.1.1,?_⟩
      apply Classical.byContradiction
      intro no
      have lt : i < d := by have := h.1.2; have := h.2; omega
      apply (step.2 i lt).1
      rw [run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩),
        run_stationary _ _ _ (fun a ha e => idle ⟨a,ha,e⟩),wait i h.1.1 no,wait d sd idle])
  rw [← count_remove (A := fun j => S j ∧ j ≤ d) (i := d) ⟨sd,Fin.le_refl _⟩]
  exact Nat.add_le_add_right (Nat.le_trans sub (visited_count _ _)) _

theorem gate_two (leg : LegalPath c (front++us++(d,X)::vs))
    (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i) (sd : S d) (last : ∀ i, S i → i ≤ d)
    (idle : ¬Visits (front++us) d)
    (live : ∀ i, S i → Visits front i → Visits (us++(d,X)::vs) i) :
    2*count S ≤ work S (front++us) + work S vs + 5 := by
  by_cases large : 4 ≤ count S
  case neg =>
    obtain ⟨i,si,hit⟩ := some
    have one := work_seen hit
    have le := work_mono (A := fun j => j=i) (C := S) (fun _ eq => eq.symm ▸ si) front
    rw [work_append]
    omega
  have now := visited_count S front
  suffices h : 2*count S + 0 + 0 ≤ work S front + (work S us + work S vs) + 5 by
    rw [work_append]; omega
  apply observation_gate gate_first large leg off init atP some sd last idle live (by omega)
  intro i si _ x D y cut wait
  rw [cut] at leg
  have all : LegalPath c (front++x++(i,D)::(y++(d,X)::vs)) := by simpa using leg
  have le := departed_count atP all si wait
  rw [work_append] at le
  omega

/-- Every selected rank that had already moved lies below a waiting
disk. If it is on P, it must move before the waiting disk departs. -/
theorem live_at_departure (leg : LegalPath c (front++us++(d,X)::vs))
    (atP : ∀ i, S i → AtPeg c front i P) (sd : S d) (idle : ¬Visits (front++us) d)
    (outside : ∀ i, S i → run c front i ≠ P → Visits (us++(d,X)::vs) i) :
    ∀ i, S i → Visits front i → Visits (us++(d,X)::vs) i := by
  intro i si moved
  by_cases onP : run c front i = P
  · have wait : ¬Visits front d := fun h => idle ((visits_append ..).mpr (.inl h))
    have path := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    have lt := below_waiting path atP si sd moved wait
    have step : Legal (run c (front++us)) (d,X) := ((legalPath_append ..).mp leg).2.1
    apply Classical.byContradiction
    intro no
    have fixed := run_stationary (run c front) i us
      (fun a h e => no ⟨a,List.mem_append_left _ h,e⟩)
    have atD := (atP _ sd).start_of_idle wait
    apply (step.2 i lt).1
    rw [run_stationary _ d _ (fun a ha e => idle ⟨a,ha,e⟩),atD,run_append,fixed,onP]
  exact outside _ si onP

/-- Project down to any disk still waiting at the first observation.
All the started disks are included, so the same observation works. -/
theorem gate_two_rank (leg : LegalPath c (front++us++(d,X)::vs))
    (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i) (sd : S d)
    (idle : ¬Visits (front++us) d)
    (outside : ∀ i, S i → run c front i ≠ P → Visits (us++(d,X)::vs) i) :
    2*count (fun j => S j ∧ j ≤ d) ≤ work S (front++us) + work S vs + 5 := by
  let T := fun i => S i ∧ i ≤ d
  have sub (i) (ti : T i) := ti.1
  have someT : ∃ i, T i ∧ Visits front i := by
    obtain ⟨i,si,v⟩ := some
    have wait : ¬Visits front d := fun h => idle ((visits_append ..).mpr (.inl h))
    have path := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    exact ⟨i,⟨si,Fin.le_of_lt (below_waiting path atP si sd v wait)⟩,v⟩
  have pay := gate_two (S := T) leg off (fun i h => init i h.1) (fun i h => atP i h.1)
    someT ⟨sd,Fin.le_refl _⟩ (fun _ h => h.2) idle
    (fun i h => live_at_departure leg atP sd idle outside i h.1)
  exact Nat.le_trans pay (Nat.add_le_add_right
    (Nat.add_le_add (work_mono sub _) (work_mono sub _)) _)

theorem gate_two_now (leg : LegalPath c (front++extra))
    (off : Avoids Q (word c (front++extra)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (outside : ∀ i, S i → run c front i ≠ P → Visits extra i)
    (paid : 2*count (fun i => S i ∧ Visits front i) ≤ work S (front++extra)+5) :
    2*count (fun i => S i ∧ Visits (front++extra) i) ≤ work S (front++extra)+5 := by
  by_cases new : ∃ i, S i ∧ Visits (front++extra) i ∧ ¬Visits front i
  case neg =>
    have le := count_subset (J := fun i => S i ∧ Visits (front++extra) i)
      (S := fun i => S i ∧ Visits front i) (fun i h =>
        ⟨h.1,Classical.byContradiction (fun no => new ⟨i,h.1,h.2,no⟩)⟩)
    omega
  obtain ⟨j,sj,vj,fresh⟩ := new
  obtain ⟨_,⟨d,rfl,sd,seen,no⟩,least⟩ := least_witness
    (A := fun u => ∃ i, n-i.val = u ∧ S i ∧ Visits (front++extra) i ∧ ¬Visits front i)
    ⟨_,j,rfl,sj,vj,fresh⟩
  have sub := count_subset (J := fun i => S i ∧ Visits (front++extra) i)
    (S := fun i => S i ∧ i ≤ d) (by
      intro i h
      refine ⟨h.1,?_⟩
      by_cases v : Visits front i
      · exact Fin.le_of_lt (below_waiting ((legalPath_append ..).mp leg).1 atP h.1 sd v no)
      have := least _ ⟨i,rfl,h.1,h.2,v⟩
      omega)
  obtain ⟨us,D,vs,eq,fixed⟩ := first_disk_move d extra ((visits_append ..).mp seen |>.resolve_left no)
  subst extra
  have path : LegalPath c (front++us++(d,D)::vs) := by rwa [List.append_assoc]
  have away : Avoids Q (word c (front++us++(d,D)::vs)) := by rwa [List.append_assoc]
  have idle : ¬Visits (front++us) d := by
    rw [visits_append]
    exact fun h => h.elim no (fun ⟨a,ha,e⟩ => fixed a ha e)
  have h := gate_two_rank path away init atP some sd idle outside
  have len : work S vs ≤ work S ((d,D)::vs) := by simp [work,List.countP_cons]
  rw [← List.append_assoc] at sub
  rw [← List.append_assoc,work_append]
  omega

/-- Two observation intervals, with the second allowed to straddle
the first departure of d. The initial credit is required only for
the disks already started before the first interval. -/
theorem gate_four (leg : LegalPath c (front++extra++us++(d,X)::vs))
    (off : Avoids Q (word c (front++extra++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (large : 4 ≤ count S) (sd : S d) (last : ∀ i, S i → i ≤ d)
    (idle : ¬Visits (front++extra++us) d)
    (first : ∀ i, S i → run c front i ≠ P → Visits extra i)
    (second : ∀ i, S i → run c (front++extra) i ≠ P → Visits (us++(d,X)::vs) i)
    (paid : 2*count (fun i => S i ∧ Visits front i) ≤ work S (front++extra)+5) :
    4*count S ≤ work S (front++extra++us) + work S vs + 25 := by
  have prev := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
  have away := off
  rw [word_append,word_append] at away
  have now := gate_two_now prev away.parts.1.parts.1 init atP some first paid
  have seen (i) (si : S i) := (atP i si).front extra
  have any : ∃ i, S i ∧ Visits (front++extra) i := by
    obtain ⟨i,si,h⟩ := some
    exact ⟨i,si,(visits_append ..).mpr (.inl h)⟩
  have live := live_at_departure leg seen sd idle second
  have price : GateRule 2 0 5 4 0 25 := by
    intro r n a D X z rn gate prior
    have charge := level_five_constants.2.2
    have step := gate_slope 0 (a := a) (z := z) rn gate (by
      simp only [towerChargeAt,General.seed,show IntervalBound.tri 3 = 6 by rfl,
        show IntervalBound.tri 4 = 10 by rfl]
      omega)
    simp only [Nat.reduceAdd,Nat.reducePow] at step
    omega
  suffices h : 4*count S + 0 + 0 ≤
      work S (front++extra)+(work S us + work S vs)+25 by
    rw [work_append]
    omega
  apply observation_gate price large leg off init seen any sd last idle live (by omega)
  intro i si _ x D y cut wait
  have path : LegalPath c (front++(extra++x)++(i,D)::[]) := by
    have eq : front++extra++us++(d,X)::vs =
        (front++(extra++x)++[(i,D)])++(y++(d,X)::vs) := by simp [cut]
    rw [eq] at leg
    exact ((legalPath_append ..).mp leg).1
  have miss : Avoids Q (word c (front++(extra++x)++(i,D)::[])) := by
    have eq : front++extra++us++(d,X)::vs =
        (front++(extra++x)++[(i,D)])++(y++(d,X)::vs) := by simp [cut]
    rw [eq,word_append] at off
    exact off.parts.1
  have outside (j) (sj : S j) (out : run c front j ≠ P) :
      Visits (extra++x++(i,D)::[]) j :=
    (visits_append ..).mpr (.inl ((visits_append ..).mpr (.inl (first j sj out))))
  rw [List.append_assoc] at wait
  have lb := gate_two_rank path miss init atP some si wait outside
  rw [← List.append_assoc,work_append,show work S [] = 0 by rfl] at lb
  omega

end Hanoi.Replay.Switch
