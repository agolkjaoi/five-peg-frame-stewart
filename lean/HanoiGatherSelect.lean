import HanoiGatherChoice
import HanoiGatherReach
import HanoiReplaySwitchDiscard

/-! A six-rank gathering lemma. Deleting disks preserves the order
of the remaining ranks and requires no contiguity hypothesis. -/
namespace Hanoi.Replay.GatherBook
open Essential Switch

variable {n d : Nat} {xs : Row}

def FindSix (xs : Row) (d : Nat) :=
  ∃ ys, ys.Sublist xs ∧ ys.length = 6 ∧ price ys ≤ d

theorem expensive (n d : Nat) (h : xs.length = 6+n) (fail : ¬FindSix xs d) :
    xs ∈ blocked d n := by
  induction n generalizing xs with
  | zero =>
    have mem := contains xs
    rw [h] at mem
    exact List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.lt_of_not_ge
      (fun ok => fail ⟨xs,.refl _,h,ok⟩))⟩
  | succ n ih =>
    cases xs with
    | nil => simp at h; omega
    | cons a xs =>
      have f : ¬FindSix xs d := by
        rintro ⟨ys,s,l,p⟩
        exact fail ⟨ys,s.cons a,l,p⟩
      have len : ((a::xs).take 6).length = 6 := by rw [List.length_take,h]; omega
      rw [blocked]
      exact List.mem_filter.mpr ⟨extend_row (ih (by simp at h; omega) f) _,
        decide_eq_true (Nat.lt_of_not_ge (fun ok => fail ⟨_,List.take_sublist ..,len,ok⟩))⟩

theorem across_sub (xs : Row) : (across xs).Sublist xs := by
  have s := (List.take_sublist 2 (xs.drop 5)).trans (show (xs.drop 5).Sublist (xs.drop 4)
    from by simpa [List.drop_drop] using List.drop_sublist 1 (xs.drop 4))
  have a := s.append_left (xs.take 4)
  rw [List.take_append_drop] at a
  exact a

theorem six_from_eight (len : xs.length = 8) (cap : ∀ a, xs.count a ≤ 4) :
    FindSix xs 16 := by
  apply Classical.byContradiction
  intro fail
  have full := List.all_eq_true.mp eight xs (expensive 2 16 len fail)
  obtain ⟨a,_,big⟩ := List.any_eq_true.mp full
  exact Nat.not_lt_of_ge (cap a) (of_decide_eq_true big)

theorem six_from_nine (len : xs.length = 9) (cap : ∀ a, xs.count a ≤ 4) :
    FindSix xs 15 := by
  apply Classical.byContradiction
  intro fail
  have full := List.all_eq_true.mp nine xs (expensive 3 15 len fail)
  rcases Bool.or_eq_true_iff.mp full with bad|cheap
  · obtain ⟨a,_,big⟩ := List.any_eq_true.mp bad
    exact Nat.not_lt_of_ge (cap a) (of_decide_eq_true big)
  exact fail ⟨_,across_sub xs,by simp [across,len]; decide,of_decide_eq_true cheap⟩

theorem rank_sublist {S : Fin n → Prop} {ds : List (Fin n)} (sub : ds.Sublist (ranks S)) :
    ranks (fun i => i ∈ ds) = ds := by
  classical
  let J : Fin n → Prop := fun i => i ∈ ds
  have sorted : ds.Sublist (List.finRange n) :=
    sub.trans (by unfold ranks; exact List.filter_sublist)
  have inJ := sorted.filter (fun i => @decide (J i) (Classical.propDecidable _))
  have eq : ds.filter (fun i => @decide (J i) (Classical.propDecidable _)) = ds := by
    apply List.filter_eq_self.mpr
    intro i h
    simpa only [decide_eq_true_eq] using (show J i from h)
  rw [eq] at inJ
  have le := Grosu.distinct_count (ranks J) ds ((ranks_sorted J).imp Fin.ne_of_lt)
    (fun _ mem => mem_ranks.mp mem)
  exact (inJ.eq_of_length (Nat.le_antisymm inJ.length_le le)).symm

theorem rank_row (S : Fin n → Prop) (c : Board n 4) (a : Fin 4) :
    List.ofFn (home a ∘ (c ∘ (ranks S).get)) = (ranks S).map (home a ∘ c) := by
  apply List.ext_getElem (by simp)
  intro j h k
  rw [List.getElem_ofFn,List.getElem_map]
  rfl

theorem selected {S : Fin n → Prop} {c : Board n 4} {a : Fin 4}
    (h : FindSix ((ranks S).map (home a ∘ c)) d) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ count J = 6 ∧
      Reach (c ∘ (ranks J).get) (fun _ => a) d := by
  obtain ⟨ys,sub,len,cheap⟩ := h
  obtain ⟨ds,s,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.length_map] at len
  let J : Fin n → Prop := fun i => i ∈ ds
  have eq : ranks J = ds := rank_sublist s
  have size : (ranks J).length = 6 := eq ▸ len
  refine ⟨J,fun _ h => mem_ranks.mp (s.subset h),size,?_⟩
  apply (gather _ a (Nat.le_of_eq size)).weaken
  rw [rank_row,eq]
  exact cheap

theorem choose_size {S : Fin n → Prop} (room : d ≤ count S) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ count J = d := by
  have sub := List.take_sublist d (ranks S)
  refine ⟨fun i => i ∈ (ranks S).take d,fun _ h => mem_ranks.mp (sub.subset h),?_⟩
  rw [count,rank_sublist sub,List.length_take]
  exact Nat.min_eq_left room

theorem remove_size {S D : Fin n → Prop} (sub : ∀ i, D i → S i) :
    count (fun i => S i ∧ ¬D i) + count D = count S := by
  symm
  apply count_union_disjoint
  · intro i
    by_cases h : D i
    · exact ⟨fun _ => .inr h,fun _ => sub _ h⟩
    simp [h]
  exact fun _ no yes => no.2 yes

theorem row_cap {S : Fin n → Prop} {c : Board n 6} {xs : List (Move n 6)}
    {P Q : Fin 6} (pq : P ≠ Q) (leg : LegalPath c xs) (off : Avoids P (word c xs))
    (one : ∀ i, S i → movesOf [i] xs = 1) (seen : ∀ i, S i → Visits xs i)
    (away : ∀ i, S i → c i ≠ Q) (a : Fin 4) :
    ∀ y, ((ranks S).map (home a ∘ (down P Q ∘ c))).count y ≤ 4 := by
  intro y
  let g := home a ∘ (down P Q ∘ c)
  let ds := (ranks S).filter (fun i => g i == y)
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  change ds.length ≤ 4
  have mem : ∀ i ∈ ds, S i := fun i hi => mem_ranks.mp (List.mem_filter.mp hi).1
  have same (i) (hi : i ∈ ds) (j) (hj : j ∈ ds) : c i = c j := by
    have e : g i = g j := (eq_of_beq (List.mem_filter.mp hi).2).trans
      (eq_of_beq (List.mem_filter.mp hj).2).symm
    have x := off.start (seen _ (mem i hi))
    have z := off.start (seen _ (mem j hj))
    have u : omitPeg P (c i) ≠ omitPeg P Q := fun h =>
      away _ (mem _ hi) (omit_inj x pq.symm h)
    have v : omitPeg P (c j) ≠ omitPeg P Q := fun h =>
      away _ (mem _ hj) (omit_inj z pq.symm h)
    exact omit_inj x z (omit_inj u v (home_inj a e))
  by_cases some : ∃ i, i ∈ ds
  case neg =>
    rw [List.eq_nil_iff_forall_not_mem.mpr (fun i hi => some ⟨i,hi⟩)]; simp
  obtain ⟨i,hi⟩ := some
  have cp := off.start (seen _ (mem i hi))
  let dst := ((List.finRange 6).erase P).erase (c i)
  have nd : (List.finRange 6).Nodup := (rank_order 6).imp Fin.ne_of_lt
  have pos := nd.mem_erase_iff.mpr ⟨cp,rank_mem _⟩
  have sz : dst.length = 4 := by
    unfold dst
    rw [List.length_erase_of_mem pos,
      List.length_erase_of_mem (rank_mem P),List.length_finRange]
  have unique : (ds.map (run c xs)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((ranks_sorted S).filter (fun i => g i == y))
    intro j l hj hl lt eq
    exact Fin.ne_of_lt lt (Grosu.one_move_unique leg (same _ hj _ hl) eq
      (one _ (mem j hj)) (one _ (mem l hl)))
  have le := Grosu.distinct_count _ dst unique (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have visit := seen j (mem _ hj)
    have free : run c xs j ≠ P := fun h =>
      off.stays (off.start visit) (h ▸ AtPeg.final c xs j)
    have changed := Grosu.single_changes c xs leg j visit (one _ (mem _ hj))
    exact (nd.erase P).mem_erase_iff.mpr ⟨fun h => changed ((same _ hj _ hi).trans h.symm),
      nd.mem_erase_iff.mpr ⟨free,rank_mem _⟩⟩)
  rwa [List.length_map,sz] at le

end Hanoi.Replay.GatherBook
