import HanoiReplaySwitchTrace

/-! One observation in the original six-peg arm. At an observation
all selected disks have visited P. Those that have moved form an
initial segment in the order of the selected ranks. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation IntervalBound

variable {n t p z : Nat} {S T : Fin n → Prop} {c : Board n 6}
    {P Q X : Fin 6} {d : Fin n} {front us vs : List (Move n 6)}

theorem below_waiting (leg : LegalPath c front)
    (atP : ∀ i, S i → AtPeg c front i P)
    {i j : Fin n} (si : S i) (sj : S j)
    (moved : Visits front i) (waits : ¬Visits front j) : i < j := by
  have pos := (atP _ sj).start_of_idle waits
  by_cases same : i = j
  · exact False.elim (waits (same ▸ moved))
  apply Classical.byContradiction
  intro no
  by_cases start : c i = c j
  · exact (barrier j i (by omega) _ _ leg waits).1 start moved
  obtain ⟨x,y,eq,h⟩ := atP _ si
  rw [eq,legalPath_append] at leg
  rw [eq,visits_append] at waits
  exact blocked_larger_stays_off c (by omega : j < i) x leg.1
    (fun a ha e => waits (.inl ⟨a,ha,e⟩)) start (h.trans pos.symm)

theorem rank_floor {a : Nat} (inside : ∀ i, T i → S i) (room : a ≤ (ranks S).length)
    (yes : ∀ j : Fin (ranks S).length, j.val < a → T ((ranks S).get j)) :
    a ≤ count T := by
  have bound := count_subset (J := fun j : Fin (ranks S).length => j.val < a)
    (S := T ∘ (ranks S).get) yes
  rwa [count_lt room,count_focus inside] at bound

/-- A predecessor may be priced by the number of started disks or
by the rank of any later first departure. The new conclusion refers
to the largest selected rank and includes the tail after its move. -/
theorem observation_gate {u α β v γ δ : Nat} (rule : GateRule u α β v γ δ)
    (large : 4 ≤ count S)
    (leg : LegalPath c (front++us++(d,X)::vs))
    (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i) (bottom : S d) (last : ∀ i, S i → i ≤ d)
    (idle : ¬Visits (front++us) d)
    (live : ∀ i, S i → Visits front i → Visits (us++(d,X)::vs) i)
    (now : u*count (fun i => S i ∧ Visits front i) + α + z ≤
      p + β)
    (later : ∀ i, S i → i < d → ∀ x D y, us = x++(i,D)::y → ¬Visits (front++x) i →
      u*count (fun j => S j ∧ j ≤ i) + α + z ≤
        p + work S x + β) :
    v*count S + γ + z ≤
      p + (work S us + work S vs) + δ := by
  let F := (ranks S).get
  have mem (i) : S (F i) := (members S _).mpr ⟨i,rfl⟩
  have ord : ∀ i j, i < j → F i < F j := order_get _ (ranks_sorted S)
  rw [List.append_assoc,legalPath_append] at leg
  rw [List.append_assoc,word_append] at off
  rw [visits_append] at idle
  obtain ⟨m,eq⟩ := (members S _).mp bottom
  have fm : F m = d := eq
  have max : m.val+1 = (ranks S).length := by
    apply Nat.le_antisymm m.isLt
    apply Nat.le_of_not_gt
    intro lt
    have i := ord m ⟨m.val+1,lt⟩ (Nat.lt_succ_self _)
    have j := last _ (mem ⟨m.val+1,lt⟩)
    omega
  have wait : ¬Visits front (F m) := fun h => idle (.inl (fm ▸ h))
  have ex : ∃ a : Nat, ∃ i : Fin (ranks S).length, i.val = a ∧ ¬Visits front (F i) :=
    ⟨_,m,rfl,wait⟩
  obtain ⟨_,⟨i,rfl,hi⟩,min⟩ := least_witness ex
  have low (j : Fin (ranks S).length) (lt : j.val < i.val) : Visits front (F j) :=
    Classical.byContradiction (fun no => Nat.not_le_of_gt lt (min _ ⟨j,rfl,no⟩))
  have high (j : Fin (ranks S).length) (le : i.val ≤ j.val) : ¬Visits front (F j) := by
    intro v
    have smaller := below_waiting leg.1 atP (mem j) (mem i) v hi
    have h := ord i j
    by_cases ji : i = j
    · exact hi (ji.symm ▸ v)
    omega
  have positive : 0 < i.val := by
    obtain ⟨a,sa,v⟩ := some
    obtain ⟨j,rfl⟩ := (members S _).mp sa
    exact Nat.lt_of_not_ge (fun zero => high j (by omega) v)
  apply traced_gate (F := F) (X := X) (m := m) (c := run c front) (P := P) (Q := Q)
    rule ord (members S) large positive (by omega) max
  · intro j ge
    have fix := high j ge
    exact (run_stationary _ _ _ (fun a ha h => fix ⟨a,ha,h⟩)).trans
      ((atP _ (mem j)).start_of_idle fix)
  · rw [fm]; exact leg.2
  · rw [fm]; exact off.parts.2
  · intro j sj h
    exact off.parts.1.stays (init j sj) (h ▸ AtPeg.final c front j)
  · rw [fm]; exact fun v => idle (.inr v)
  · rw [fm]
    exact fun j lt => live _ (mem j) (low _ lt)
  · have le := rank_floor (S := S) (T := fun j => S j ∧ Visits front j)
      (fun _ h => h.1) (Nat.le_of_lt i.isLt) (fun j h => ⟨mem j,low _ h⟩)
    have := Nat.mul_le_mul_left (u) le
    omega
  · intro j ge jm x D y cut fix
    have lt := ord j m jm
    have v := later _ (mem j) (by omega) x D y cut (by
      rw [visits_append]; exact fun h => h.elim (high j ge) fix)
    have le := rank_floor (S := S) (T := fun a => S a ∧ a ≤ F j) (a := j.val+1)
      (fun _ h => h.1) j.isLt (by
        intro a al
        refine ⟨mem a,?_⟩
        by_cases h : a = j
        · rw [h]; exact Fin.le_refl _
        exact Fin.le_of_lt (ord a j (by omega)))
    have := Nat.mul_le_mul_left (u) le
    omega

theorem slope_before (t k w : Nat) (bound : 0 < k → distance 2 k ≤ 2*w+1) :
    2^(t+1)*k + towerChargeAt 1 t ≤ w + towerChargeAt 2 t := by
  cases t with
  | zero =>
    by_cases live : 0 < k
    · have lo : EssentialLowerBound k 5 k := fun d ys => Grosu.disk_count _ _ d ys
      have le := same_size 2 lo
      have := bound live
      simp only [towerChargeAt,General.seed,show tri 3 = 6 by rfl,show tri 4 = 10 by rfl]
      omega
    rw [show k = 0 by omega]
    simp only [towerChargeAt,General.seed,show tri 3 = 6 by rfl,show tri 4 = 10 by rfl]
    omega
  | succ t =>
    have h := tower_prefix_line t (fun i _ => five i) bound
    have step := charge_difference 1 t
    rw [show 1+1=2 by decide] at step
    rw [show t+1+1=t+2 by omega]
    omega

/-- At most one terminal move is free in the ordinary projection.
Moves of T lie outside the projected ordinary word. -/
theorem predecessor (t : Nat) {O U : Fin n → Prop} {tail : List (Move n 6)}
    (leg : LegalPath c (us++tail)) (off : Avoids Q (word c (us++tail)))
    (short : tail.length ≤ 1) (sub : ∀ i, U i → O i) (onP : ∀ i, O i → c i = P)
    (hit : ∀ i, U i → Visits (us++tail) i)
    (split : ∀ i, S i ↔ O i ∨ T i) (apart : ∀ i, O i → T i → False)
    (le : count U + count T ≥ z) :
    2^(t+1)*z + towerChargeAt 1 t + work T us ≤
      work S us + 2^(t+1)*count T + towerChargeAt 2 t := by
  have paid := slope_before t (count U) (work O us) (by
    intro pos
    have line := tower_projection (i := 2) (S := U) leg off
      (fun i h => onP i (sub i h)) hit pos
    have left := work_mono sub us
    have right := Nat.le_trans (work_le (A := U) tail) short
    rw [work_append] at line
    omega)
  have both : work S us = work O us + work T us :=
    work_partition _ (fun i _ => split i) apart
  have bound := Nat.mul_le_mul_left (2^(t+1)) le
  rw [Nat.mul_add] at bound
  omega

/-- An observation retains a selected set T of visitors in addition
to the tower O. The slope increment is paid per visitor and all of
their earlier moves remain available as well. -/
theorem charged_observation (t : Nat) {O : Fin n → Prop}
    (leg : LegalPath c (front++us++(d,X)::vs)) (off : Avoids Q (word c (front++us++(d,X)::vs)))
    (large : 4 ≤ count O + count T) (split : ∀ i, S i ↔ O i ∨ T i)
    (onP : ∀ i, O i → c i = P) (start : ∀ i, T i → c i ≠ P)
    (hit : ∀ i, T i → AtPeg c front i P) (any : 0 < count T)
    (init : ∀ i, S i → c i ≠ Q) (bottom : O d) (last : ∀ i, O i → i ≤ d)
    (idle : ¬Visits (front++us) d)
    (live : ∀ i, S i → Visits front i → Visits (us++(d,X)::vs) i) :
    2^(t+2)*count O + towerChargeAt 1 (t+1) + 2^(t+1)*count T + work T front ≤
      work S (front++us) + work S vs + towerChargeAt 2 (t+1) := by
  have apart (i) (oi : O i) (ti : T i) := start i ti (onP i oi)
  have sz := count_union_disjoint split apart
  have atP (i) (si : S i) : AtPeg c front i P := by
    rcases (split i).mp si with oi|ti
    · exact ⟨[],front,rfl,onP i oi⟩
    exact hit i ti
  have move (i) (ti : T i) : Visits front i := Classical.byContradiction fun no =>
    start i ti ((hit i ti).start_of_idle no)
  have some : ∃ i, S i ∧ Visits front i := by
    apply Classical.byContradiction
    intro no
    have := count_zero (A := T) (fun i ti => no ⟨i,(split _).mpr (.inr ti),move i ti⟩)
    omega
  have bound : ∀ i, S i → i ≤ d := by
    intro i si
    rcases (split _).mp si with oi|ti
    · exact last i oi
    have wait : ¬Visits front d := fun h => idle ((visits_append ..).mpr (.inl h))
    have leg₀ := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    exact Fin.le_of_lt (below_waiting leg₀ atP si ((split d).mpr (.inl bottom)) (move i ti) wait)
  suffices h : 2^(t+2)*count S + towerChargeAt 1 (t+1) + work T front ≤
      (work S front + 2^(t+1)*count T) + (work S us + work S vs) + towerChargeAt 2 (t+1) by
    rw [sz,Nat.mul_add,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc,
      Nat.mul_assoc 2 _ (count T)] at h
    rw [work_append,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc]
    omega
  apply observation_gate (gate_power t) (by omega) leg off init atP some ((split d).mpr (.inl bottom))
    bound idle live
  · have leg₀ := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
    rw [word_append,word_append] at off
    have l : LegalPath c (front++[]) := by simpa
    have h : Avoids Q (word c (front++[])) := by simpa using off.parts.1.parts.1
    apply predecessor t (U := fun i => O i ∧ Visits front i) l h (by simp)
      (fun _ h => h.1) onP (fun _ h => by simpa using h.2) split apart
    apply Nat.le_of_eq
    apply count_union_disjoint
    · intro i
      rw [split]
      exact ⟨fun h => h.1.imp_left (fun oi => ⟨oi,h.2⟩),fun h =>
        h.elim (fun o => ⟨.inl o.1,o.2⟩) (fun ti => ⟨.inr ti,move _ ti⟩)⟩
    · exact fun _ h => apart _ h.1
  · intro i si _ x D y cut wait
    have oi := ((split i).mp si).resolve_right (fun ti =>
      wait ((visits_append ..).mpr (.inl (move i ti))))
    have part : front++us++(d,X)::vs =
        (front++x++[(i,D)])++(y++(d,X)::vs) := by simp [cut]
    rw [part,legalPath_append] at leg
    rw [part,word_append] at off
    have l := leg.1
    have h := off.parts.1
    let U := fun j => O j ∧ j ≤ i
    have all (j) (uj : U j) : Visits (front++x++[(i,D)]) j := by
      by_cases eq : j=i
      · exact ⟨(i,D),by simp,eq.symm⟩
      apply Classical.byContradiction
      intro no
      have ji : j < i := by have := uj.2; omega
      exact (barrier j i ji _ _ l no).1 ((onP i oi).trans (onP j uj.1).symm)
        ⟨(i,D),by simp,rfl⟩
    have eq : count (fun j => S j ∧ j ≤ i) = count U + count T := by
      apply count_union_disjoint
      · intro j
        rw [split]
        constructor
        · exact fun h => h.1.imp_left (fun o => ⟨o,h.2⟩)
        rintro (u|tj)
        · exact ⟨.inl u.1,u.2⟩
        have leg₀ := ((legalPath_append ..).mp ((legalPath_append ..).mp l).1).1
        have lt := below_waiting leg₀ atP ((split j).mpr (.inr tj)) si (move j tj)
          (fun h => wait ((visits_append ..).mpr (.inl h)))
        exact ⟨.inr tj,Fin.le_of_lt lt⟩
      · exact fun _ h => apart _ h.1
    have pay := predecessor t l h (by simp) (fun _ u => u.1) onP all split apart (Nat.le_of_eq eq)
    rw [work_append,work_append] at pay
    omega

end Hanoi.Replay.Switch
