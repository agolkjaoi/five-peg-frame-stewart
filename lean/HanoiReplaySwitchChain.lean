import HanoiReplaySwitchLast

/-! A reusable price at an observation, valid for every legal
continuation. The prefix price p is allowed to exclude copies.
The observation need not precede all the departures in the interval. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n h p a z : Nat} {c : Board n 6} {P Q X : Fin 6} {d : Fin n}
    {front us vs extra : List (Move n 6)} {S : Fin n → Prop}

def debit : Nat → Nat
  | 0 => 0
  | t+1 => towerChargeAt 1 t

def allowance : Nat → Nat
  | 0 => 1
  | t+1 => towerChargeAt 2 t

theorem scale_gate (h : Nat) :
    GateRule (2^h) (debit h) (allowance h)
      (2^(h+1)) (debit (h+1)) (allowance (h+1)) := by
  cases h with
  | zero =>
    intro r n a D X z rn gate prior
    have le := gate_first rn gate (z := z) (a := a) (by simpa [allowance,debit] using prior)
    simp only [allowance,debit,towerChargeAt,General.seed,show IntervalBound.tri 3 = 6 by rfl,
      show IntervalBound.tri 4 = 10 by rfl]
    omega
  | succ t => exact gate_power t

theorem tiny_scale (h : Nat) :
    2^(h+1)*3 + debit (h+1) ≤ 1 + allowance (h+1) := by
  cases h with
  | zero => simp [debit,allowance,towerChargeAt,General.seed,IntervalBound.tri]
  | succ t =>
    have rate : 2^(t+1)*3 ≤ General.K 2 t := by
      induction t with
      | zero => simp [General.seed,IntervalBound.tri]
      | succ t ih =>
        rw [General.step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc]
        omega
    have charge := charge_difference 1 t
    rw [show 1+1=2 by decide] at charge
    rw [debit,allowance,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

/-- The same price covers the started ranks here and any future
rank through its first departure, excluding that departure. -/
structure Quote (S : Fin n → Prop) (c : Board n 6) (Q : Fin 6)
    (front : List (Move n 6)) (h p : Nat) : Prop where
  here : 2^h * count (fun i => S i ∧ Visits front i) + debit h ≤ p + allowance h
  next : ∀ {d X us}, S d → ¬Visits (front++us) d →
    LegalPath c (front++us++[(d,X)]) → Avoids Q (word c (front++us++[(d,X)])) →
    2^h * count (fun j => S j ∧ j ≤ d) + debit h ≤ p + work S us + allowance h

theorem Quote.rank (prev : Quote S c Q front h p) (pos : 1 ≤ p)
    (leg : LegalPath c (front++us++(d,X)::vs))
    (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i) (sd : S d)
    (idle : ¬Visits (front++us) d)
    (outside : ∀ i, S i → run c front i ≠ P → Visits (us++(d,X)::vs) i) :
    2^(h+1)*count (fun j => S j ∧ j ≤ d) + debit (h+1) ≤
      p + (work S us + work S vs) + allowance (h+1) := by
  let T := fun i => S i ∧ i ≤ d
  have sub (i) (ti : T i) := ti.1
  by_cases large : 4 ≤ count T
  case neg =>
    have le := Nat.mul_le_mul_left (2^(h+1)) (show count T ≤ 3 by omega)
    have := tiny_scale h
    change 2^(h+1)*count T + _ ≤ _
    omega
  have someT : ∃ i, T i ∧ Visits front i := by
    obtain ⟨i,si,v⟩ := some
    have wait : ¬Visits front d := fun u => idle ((visits_append ..).mpr (.inl u))
    have path := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    exact ⟨i,⟨si,Fin.le_of_lt (below_waiting path atP si sd v wait)⟩,v⟩
  have now := Nat.mul_le_mul_left (2^h) (count_subset
    (J := fun i => T i ∧ Visits front i) (S := fun i => S i ∧ Visits front i)
    (fun _ v => ⟨v.1.1,v.2⟩))
  have exactCost (x y : List (Move n 6)) (D : Fin 6) (i : Fin n)
      (cut : us = x++(i,D)::y) : work S x = work T x := by
    have l : LegalPath c (front++x) := by
      rw [cut,← List.append_assoc] at leg
      exact ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    have no : ¬Visits (front++x) d := by
      rw [cut,← List.append_assoc] at idle
      exact fun v => idle ((visits_append ..).mpr (.inl v))
    have eq : work S x = work T x + work (fun _ => False) x := by
      apply work_partition
      · intro j vj
        exact ⟨fun sj => .inl ⟨sj,Fin.le_of_lt
          (below_waiting l (fun i si => (atP i si).front x) sj sd
            ((visits_append ..).mpr (.inr vj)) no)⟩,fun v => (v.resolve_right id).1⟩
      exact fun _ _ no => no
    simpa [work] using eq
  suffices cost : 2^(h+1)*count T + debit (h+1) + 0 ≤
      p + (work T us + work T vs) + allowance (h+1) by
    have l := work_mono sub us
    have r := work_mono sub vs
    change 2^(h+1)*count T + _ ≤ _
    omega
  apply observation_gate (scale_gate h) large leg off (fun i s => init i s.1)
    (fun i s => atP i s.1) someT ⟨sd,Fin.le_refl _⟩ (fun _ s => s.2) idle
    (fun i s => live_at_departure leg atP sd idle outside i s.1)
  · have := prev.here
    omega
  intro i si lt x D y cut wait
  have part : front++us++(d,X)::vs =
      (front++x++[(i,D)])++(y++(d,X)::vs) := by simp [cut]
  rw [part,legalPath_append] at leg
  rw [part,word_append] at off
  have bound := prev.next si.1 wait leg.1 off.parts.1
  have le := Nat.mul_le_mul_left (2^h) (count_subset
    (J := fun j => T j ∧ j ≤ i) (S := fun j => S j ∧ j ≤ i) (fun _ s => ⟨s.1.1,s.2⟩))
  rw [exactCost x y D i cut] at bound
  omega

/-- Count new starts only on the part of the word still being charged. -/
theorem starts_append (S : Fin n → Prop) (front extra : List (Move n 6)) :
    count (fun i => S i ∧ Visits (front++extra) i) ≤
      count (fun i => S i ∧ Visits front i) + work S extra := by
  let T := fun i => S i ∧ Visits (front++extra) i
  let A := fun i => S i ∧ Visits front i
  have sz : count (fun i => T i ∧ ¬A i) + count A = count T :=
    remove_size (fun _ h => ⟨h.1,(visits_append ..).mpr (.inl h.2)⟩)
  have le := count_subset (J := fun i => T i ∧ ¬A i)
    (S := fun i => S i ∧ Visits extra i) (fun i h =>
      ⟨h.1.1,((visits_append ..).mp h.1.2).resolve_left (fun v => h.2 ⟨h.1.1,v⟩)⟩)
  have := visited_count S extra
  change count T ≤ count A + _
  omega

theorem quote_one (atP : ∀ i, S i → AtPeg c front i P)
    (paid : count (fun i => S i ∧ Visits front i) ≤ p) :
    Quote S c Q front 0 p := by
  constructor
  · simp only [debit,allowance]; omega
  intro d X us sd idle leg _
  have wait (i) (si : S i) (no : ¬Visits (front++us) i) : c i = P :=
    ((atP i si).front us).start_of_idle no
  have step : Legal (run c (front++us)) (d,X) := ((legalPath_append ..).mp leg).2.1
  have le := count_subset (J := fun i => (S i ∧ i ≤ d) ∧ i ≠ d)
    (S := fun i => S i ∧ Visits (front++us) i) (by
      intro i h
      refine ⟨h.1.1,?_⟩
      apply Classical.byContradiction
      intro no
      have lt : i < d := by have := h.1.2; have := h.2; omega
      apply (step.2 i lt).1
      rw [run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩),
        run_stationary _ _ _ (fun a ha e => idle ⟨a,ha,e⟩),wait i h.1.1 no,wait d sd idle])
  have len := starts_append S front us
  rw [← count_remove (A := fun j => S j ∧ j ≤ d) (i := d) ⟨sd,Fin.le_refl _⟩]
  simp only [debit,allowance]
  omega

/-- Advance across an arbitrary observation interval. When there is a new
start, use its largest rank, allowing the tail through the observation.
Otherwise one can reuse the previous price at the same slope. -/
theorem Quote.advance {q : Nat} (prev : Quote S c Q front h p) (pos : 1 ≤ p)
    (leg : LegalPath c (front++extra)) (off : Avoids Q (word c (front++extra)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (outside : ∀ i, S i → run c front i ≠ P → Visits extra i)
    (base : 2^(h+1) * count (fun i => S i ∧ Visits front i) + debit (h+1) ≤
      q + allowance (h+1))
    (enough : p + work S extra ≤ q) :
    Quote S c Q (front++extra) (h+1) q := by
  constructor
  · by_cases new : ∃ i, S i ∧ Visits (front++extra) i ∧ ¬Visits front i
    case neg =>
      have le := count_subset (J := fun i => S i ∧ Visits (front++extra) i)
        (S := fun i => S i ∧ Visits front i) (fun i v =>
          ⟨v.1,Classical.byContradiction (fun no => new ⟨i,v.1,v.2,no⟩)⟩)
      have := Nat.mul_le_mul_left (2^(h+1)) le
      omega
    obtain ⟨j,sj,vj,fresh⟩ := new
    obtain ⟨_,⟨d,rfl,sd,seen,no⟩,least⟩ := least_witness
      (A := fun u => ∃ i, n-i.val = u ∧ S i ∧ Visits (front++extra) i ∧ ¬Visits front i)
      ⟨_,j,rfl,sj,vj,fresh⟩
    have sub := count_subset (J := fun i => S i ∧ Visits (front++extra) i)
      (S := fun i => S i ∧ i ≤ d) (by
        intro i v
        refine ⟨v.1,?_⟩
        by_cases hit : Visits front i
        · exact Fin.le_of_lt (below_waiting ((legalPath_append ..).mp leg).1 atP v.1 sd hit no)
        have := least _ ⟨i,rfl,v.1,v.2,hit⟩
        omega)
    have le := Nat.mul_le_mul_left (2^(h+1)) sub
    obtain ⟨us,D,vs,eq,fixed⟩ := first_disk_move d extra ((visits_append ..).mp seen |>.resolve_left no)
    subst extra
    have path : LegalPath c (front++us++(d,D)::vs) := by rwa [List.append_assoc]
    have away : Avoids Q (word c (front++us++(d,D)::vs)) := by rwa [List.append_assoc]
    have idle : ¬Visits (front++us) d := by
      rw [visits_append]
      exact fun h => h.elim no (fun ⟨a,ha,e⟩ => fixed a ha e)
    have cost := prev.rank pos path away init atP some sd idle outside
    have len : work S vs ≤ work S ((d,D)::vs) := by simp [work,List.countP_cons]
    rw [work_append] at enough
    omega
  intro d D us sd idle path away
  rw [List.append_assoc front extra us] at idle path away
  have active (i) (si : S i) (miss : run c front i ≠ P) :
      Visits (extra++us++[(d,D)]) i :=
    (visits_append ..).mpr (.inl ((visits_append ..).mpr (.inl (outside i si miss))))
  have cost := prev.rank pos path away init atP some sd idle active
  rw [work_append,show work S [] = 0 by rfl] at cost
  omega

/-- The same observation controls all supporting lines. For a group with
a extra ranks, z is the part of their line already paid. No line needs
a negative subsidy. -/
structure Reserve (S : Fin n → Prop) (c : Board n 6) (Q : Fin 6)
    (front : List (Move n 6)) (a p z : Nat) : Prop where
  starts : count (fun i => S i ∧ Visits front i) ≤ p
  lines : ∀ h, Quote S c Q front h (p + (2^h*a - z))

theorem Reserve.advance {q y : Nat} (book : Reserve S c Q front a p z) (pos : 1 ≤ p)
    (leg : LegalPath c (front++extra)) (off : Avoids Q (word c (front++extra)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (outside : ∀ i, S i → run c front i ≠ P → Visits extra i)
    (cost : p + work S extra ≤ q) (same : p+y ≤ q+z)
    (step : p + work S extra + y ≤ q + z + max a z) :
    Reserve S c Q (front++extra) a q y := by
  have l := starts_append S front extra
  have len := book.starts
  refine ⟨by omega,?_⟩
  intro t
  cases t with
  | zero => exact quote_one (fun i si => (atP i si).front _) (by omega)
  | succ h =>
    apply (book.lines h).advance (by omega) leg off init atP some outside
    · have := (book.lines (h+1)).here
      omega
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    have le : a ≤ 2^h*a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega

/-- The final observation is allowed to straddle the last departure.
The suffix after this departure is charged, but the departing move
itself need not be paid. -/
theorem Reserve.finish (book : Reserve S c Q front a p z) (pos : 1 ≤ p)
    (leg : LegalPath c (front++us++(d,X)::vs))
    (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i) (sd : S d) (last : ∀ i, S i → i ≤ d)
    (idle : ¬Visits (front++us) d)
    (outside : ∀ i, S i → run c front i ≠ P → Visits (us++(d,X)::vs) i) (h : Nat) :
    2^(h+1)*count S + towerChargeAt 1 h ≤
      p + (2^h*a - z) + (work S us + work S vs) + towerChargeAt 2 h := by
  have bound := (book.lines h).rank (by omega) leg off init atP some sd idle outside
  have all := Nat.mul_le_mul_left (2^(h+1))
    (count_subset (J := S) (S := fun j => S j ∧ j ≤ d) (fun j sj => ⟨sj,last j sj⟩))
  rw [debit,allowance] at bound
  omega

/-- Seed the estimates with the ordinary tower work and one entry
per selected visitor. Earlier moves of those visitors are free for
copying, even if the visitor just entered P on the last move. -/
theorem reserve_start {O T : Fin n → Prop}
    (leg : LegalPath c front) (off : Avoids Q (word c front))
    (split : ∀ i, S i ↔ O i ∨ T i)
    (onP : ∀ i, O i → c i = P) (start : ∀ i, T i → c i ≠ P)
    (hit : ∀ i, T i → AtPeg c front i P) :
    Reserve S c Q front (count T) (work O front + count T) (count T) := by
  have apart (i) (oi : O i) (ti : T i) := start i ti (onP i oi)
  have atP (i) (si : S i) : AtPeg c front i P := by
    rcases (split i).mp si with oi|ti
    · exact ⟨[],front,rfl,onP i oi⟩
    exact hit i ti
  have move (i) (ti : T i) : Visits front i := Classical.byContradiction fun no =>
    start i ti ((hit i ti).start_of_idle no)
  have now : count (fun i => S i ∧ Visits front i) =
      count (fun i => O i ∧ Visits front i) + count T := by
    apply count_union_disjoint
    · intro i
      rw [split]
      exact ⟨fun h => h.1.imp_left (fun oi => ⟨oi,h.2⟩),fun h =>
        h.elim (fun o => ⟨.inl o.1,o.2⟩) (fun ti => ⟨.inr ti,move _ ti⟩)⟩
    exact fun _ h => apart _ h.1
  have size := visited_count O front
  refine ⟨by omega,?_⟩
  intro h
  cases h with
  | zero => exact quote_one atP (by omega)
  | succ t =>
    constructor
    · let A := fun i => O i ∧ Visits front i
      have price := slope_before t (count A) (work O front) (by
        intro pos
        have le := work_mono (A := A) (C := O) (fun _ h => h.1) front
        have := tower_projection (i := 2) (S := A) leg off
          (P := P) (fun i h => onP i h.1) (fun _ h => h.2) pos
        omega)
      unfold A at price
      rw [now,Nat.mul_add,debit,allowance]
      omega
    intro i D x si wait path avoid
    have oi := ((split i).mp si).resolve_right (fun ti =>
      wait ((visits_append ..).mpr (.inl (move i ti))))
    let U := fun j => O j ∧ j ≤ i
    have all (j) (uj : U j) : Visits (front++x++[(i,D)]) j := by
      by_cases eq : j=i
      · exact ⟨(i,D),by simp,eq.symm⟩
      apply Classical.byContradiction
      intro no
      have ji : j < i := by have := uj.2; omega
      exact (barrier j i ji _ _ path no).1 ((onP i oi).trans (onP j uj.1).symm)
        ⟨(i,D),by simp,rfl⟩
    have eq : count (fun j => S j ∧ j ≤ i) = count U + count T := by
      apply count_union_disjoint
      · intro j
        rw [split]
        constructor
        · exact fun h => h.1.imp_left (fun o => ⟨o,h.2⟩)
        rintro (u|tj)
        · exact ⟨.inl u.1,u.2⟩
        have lt := below_waiting leg atP ((split j).mpr (.inr tj)) si (move j tj)
          (fun h => wait ((visits_append ..).mpr (.inl h)))
        exact ⟨.inr tj,Fin.le_of_lt lt⟩
      exact fun _ h => apart _ h.1
    have pay := predecessor t path avoid (by simp) (fun _ u => u.1) onP all split apart (Nat.le_refl _)
    have part : work S front = work O front + work T front :=
      work_partition _ (fun i _ => split i) apart
    rw [work_append,work_append] at pay
    rw [debit,allowance,eq]
    omega

end Hanoi.Replay.Switch
