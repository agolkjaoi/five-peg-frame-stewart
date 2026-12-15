import HanoiReplayCornerReplace

/-! Confinement of the high moves, and the price of a passage through
a specified board. Ranks need not be consecutive. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n r k z : Nat} {S : List (Fin p)} {P A B : Fin p}
    {w u : Board n p} {xs ys ls : List (Move n p)} {i : Fin n}

theorem inside_part {U V : Word p} (h : Inside S V) (sub : U.Sublist V) : Inside S U :=
  fun _ no => (h _ no).sub sub

theorem inside_before (h : Inside S (high r w (xs++ys))) : Inside S (high r w xs) := by
  rw [high_append] at h;exact inside_part h (List.sublist_append_left ..)

theorem inside_after (h : Inside S (high r w (xs++ys))) :
    Inside S (high r (run w xs) ys) := by
  rw [high_append] at h;exact inside_part h (List.sublist_append_right ..)

theorem on_start (h : Inside S (high r w xs)) (hit : AboveCut r xs i) : w i ∈ S :=
  Classical.byContradiction (fun no => off_start (h _ no) hit rfl)

theorem on_end (h : Inside S (high r w xs)) (ge : r ≤ i.val) (start : w i ∈ S) :
    run w xs i ∈ S := by
  induction xs generalizing w with
  | nil => exact start
  | cons m ms ih =>
    have tail : Inside S (high r (place w m.1 m.2) ms) := by
      intro P no
      have off := h _ no
      rw [high] at off
      split at off
      · exact off
      · exact off.step.2
    apply ih tail
    by_cases same : i = m.1
    · subst i
      have dest : m.2 ∈ S := by
        apply Classical.byContradiction
        intro no
        have off := h _ no
        rw [high,if_neg (Nat.not_lt_of_le ge)] at off
        exact off.step.1.2 rfl
      simpa [place] using dest
    simpa [place,same] using start

theorem on_edge {D : Fin p} (h : Inside S (high r w ((i,D)::xs))) (ge : r ≤ i.val) :
    w i ∈ S ∧ D ∈ S := by
  refine ⟨on_start h ⟨ge,⟨_,List.mem_cons_self,rfl⟩⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have off := h _ no
  simp only [high,if_neg (Nat.not_lt_of_le ge)] at off
  exact off.step.1.2 rfl

theorem Opening.corridor {S : List (Fin 4)} {A P : Fin 4} {F : Fin z → Fin n}
    {d : Board z 4} {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)}
    (o : Opening S A d F w a xs) (rev : Reversed w ((a::xs)++ys) u ls)
    (off : Avoids P (high r u ls)) (all : ∀ i, Visits xs (F i)) (hit : ∃ i, r ≤ (F i).val) :
    (∀ X, X ∈ S ↔ X ≠ P) ∧ Inside S (high r w ((a::xs)++ys)) := by
  obtain ⟨i,ge⟩ := hit
  rw [rev.upper] at off
  have forward : Avoids P (high r w ((a::xs)++ys)) := by simpa using off.reverse
  have ap : A ≠ P := by
    rw [← o.tower i]
    exact off_start forward ⟨ge,(visits_append ..).mpr
      (.inl ((visits_cons ..).mpr (.inr (all _))))⟩
  have g := Nat.le_trans ge (Nat.le_of_lt (o.larger i))
  have edge := forward
  rw [List.cons_append,high,if_neg (Nat.not_lt_of_le g)] at edge
  have ⟨bp,cp⟩ := edge.step.1
  have bc : w a.1 ≠ a.2 := o.legal.1.1
  have ⟨ab,ac⟩ := o.away
  have eq (X : Fin 4) : X ∈ S ↔ X ≠ P := by
    constructor
    · intro x same
      subst X
      have e := o.tri.unique o.fromPeg o.toPeg bc x bp cp
      have f := o.tri.unique o.fromPeg o.toPeg bc o.origin ab.symm ac.symm
      exact ap (f.symm.trans e)
    intro xp
    by_cases xa : X = A
    · rw [xa];exact o.origin
    by_cases xb : X = w a.1
    · rw [xb];exact o.fromPeg
    rw [show X = a.2 by omega];exact o.toPeg
  refine ⟨eq,fun X no => ?_⟩
  have same : X = P := Classical.byContradiction (fun ne => no ((eq _).mpr ne))
  rw [same];exact forward

theorem selected_cost (s : Triangle S) (a : A ∈ S) (leg : LegalPath w xs)
    (h : Inside S (high r w xs)) (F : Fin k → Fin n)
    (ord : ∀ i j, i < j → F i < F j) (ge : ∀ i, r ≤ (F i).val)
    (start : Resident S (w ∘ F)) (last : ∀ i, run w xs (F i) = A) :
    cornerDist S (w ∘ F) A ≤ (high r w xs).length := by
  obtain ⟨us,l,e,_,_,_,upper⟩ := select F ord _ _ leg
  have sub := upper r 0 (fun i _ => ge i)
  rw [high_zero] at sub
  have cost := s.shortest start a (xs := us) ⟨l,e.trans (funext last),inside_part h sub⟩
  exact Nat.le_trans cost (by simpa only [length_word] using sub.length_le)


theorem selected_transfer (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (leg : LegalPath w xs) (h : Inside S (high r w xs)) (F : Fin k → Fin n)
    (ord : ∀ i j, i < j → F i < F j) (ge : ∀ i, r ≤ (F i).val)
    (start : ∀ i, w (F i) = A) (last : ∀ i, run w xs (F i) = B) :
    2^k ≤ (high r w xs).length + 1 := by
  have cost := selected_cost s b leg h F ord ge (fun i => by
    change w (F i) ∈ S;rw [start];exact a) last
  rw [show w ∘ F = fun _ => A from funext start] at cost
  have := s.dist_other b a ab.symm k
  omega

theorem last_occurrence (hit : Visits xs i) :
    ∃ pre D post, xs = pre ++ (i,D)::post ∧ ¬ Visits post i := by
  induction xs with
  | nil => simp [Visits] at hit
  | cons m xs ih =>
    by_cases live : Visits xs i
    · obtain ⟨pre,D,post,e,no⟩ := ih live
      exact ⟨m::pre,D,post,by rw [e,List.cons_append],no⟩
    have e := ((visits_cons ..).mp hit).resolve_right live
    exact ⟨[],m.2,xs,by simp [← e],live⟩

/-- Left arms are read forwards here. At the last move of any
active high rank, one endpoint is the terminal tower peg. -/
theorem TowerEnd.incident {Q : Fin p} {D : Fin p} (tw : TowerEnd r u ls Q)
    (rev : Reversed w (xs ++ (i,D)::ys) u ls)
    (ge : r ≤ i.val) (idle : ¬Visits ys i) :
    run w xs i = Q ∨ D = Q := by
  have hit : Visits ls i := (rev.seen _).mpr ((visits_append ..).mpr
    (.inr ⟨_,List.mem_cons_self,rfl⟩))
  have dst : u i = D := by
    rw [← rev.last,run_append,run,run_stationary _ i ys (fun m hm e => idle ⟨m,hm,e⟩)]
    simp [place]
  by_cases tgt : u i = Q
  · exact .inr (dst.symm.trans tgt)
  obtain ⟨B,one⟩ := tw i ⟨ge,hit⟩ tgt
  rw [rev.upper] at one
  have edge := one (edge (run w xs i) D) (by
    rw [List.mem_reverse,high_append]
    exact List.mem_append.mpr (.inr (by simp [high])))
  exact (edge_cases edge).imp And.left And.right

theorem TowerEnd.below {Q : Fin p} (tw : TowerEnd r u ls Q)
    (leg : LegalPath u ls) {g : Fin n} (hi : AboveCut r ls i) (lt : i < g)
    (live : Visits ls g) : u i = Q := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨B,h⟩ := tw i hi ne
  exact h.blocks leg (Nat.le_refl _) lt (h.starts (Nat.le_refl _) hi.2) live

/-- At a specified higher move all selected smaller ranks occupy the
unique third peg. The active groups need not fill the rank interval. -/
theorem third_at_move {D : Fin p} (s : Triangle S)
    (l : LegalPath w ((i,D)::xs)) (on : Inside S (high r w ((i,D)::xs))) (ge : r ≤ i.val)
    {g : Fin n} (lt : g < i) (mem : w g ∈ S) : w g = third S (w i) D := by
  obtain ⟨x,y⟩ := on_edge on ge
  have free := l.1.2 g lt
  exact (s.unique x y l.1.1 mem free.1.symm free.2.symm).symm


/-- Once rank i has first moved, at least a full tower transfer
on all smaller active high ranks remains. Use its last move in
the suffix, which is incident with Q even for the exceptional disk. -/
theorem TowerEnd.after_hit {Q : Fin p} (tw : TowerEnd r u ls Q) (s : Triangle S)
    (rev : Reversed w (xs++ys) u ls) (on : Inside S (high r w (xs++ys)))
    (ge : r ≤ i.val) (hit : Visits ys i) (F : Fin k → Fin n)
    (ord : ∀ a b, a < b → F a < F b)
    (active : ∀ a, AboveCut r ls (F a)) (small : ∀ a, F a < i) :
    2^k ≤ (high r (run w xs) ys).length := by
  obtain ⟨pre,D,post,eq,idle⟩ := last_occurrence hit
  subst ys
  rw [← List.append_assoc] at rev on
  have visit : Visits ls i := (rev.seen i).mpr ((visits_append ..).mpr
    (.inr ⟨_,List.mem_cons_self,rfl⟩))
  have use := tw.incident rev ge idle
  let b := run w (xs++pre)
  let c := place b i D
  have leg : LegalPath b ((i,D)::post) := ((legalPath_append ..).mp rev.forward).2
  have inside : Inside S (high r b ((i,D)::post)) := inside_after on
  obtain ⟨x,y⟩ := on_edge inside ge
  have ne : b i ≠ D := leg.1.1
  obtain ⟨z,az,dz⟩ := s.other x y ne
  have mem : Q ∈ S := use.elim (fun e => e ▸ x) (fun e => e ▸ y)
  have diff : third S (b i) D ≠ Q := use.elim
    (fun e => fun v => az (e.trans v.symm)) (fun e => fun v => dz (e.trans v.symm))
  have start (a) : c (F a) = third S (b i) D := by
    have live := (rev.seen _).mp (active a).2
    have here := on_end (inside_before on) (active a).1 (on_start on ⟨(active a).1,live⟩)
    simpa only [c,place,if_neg (Fin.ne_of_lt (small a))] using
      third_at_move s leg inside ge (small a) here
  have last (a) : run c post (F a) = Q := by
    have h := tw.below rev.back (active a) (small a) visit
    rw [← rev.last,run_append,run] at h
    exact h
  have rest : Inside S (high r c post) := by
    intro P no
    have off := inside P no
    simp only [high,if_neg (Nat.not_lt_of_le ge)] at off
    exact off.step.2
  have cost := selected_transfer s z mem diff leg.2 rest F ord (fun a => (active a).1) start last
  rw [high_append,← run_append,List.length_append]
  change 2^k ≤ _ + (high r b ((i,D)::post)).length
  simp only [high,if_neg (Nat.not_lt_of_le ge),List.length_cons]
  exact Nat.le_trans cost (Nat.le_add_left ..)


/-- While a stationary member of a three-peg group stays in place,
at most one larger rank can move. -/
theorem Triangle.one_above (s : Triangle S) (leg : LegalPath w xs)
    (on : Inside S (high r w xs)) (ge : r ≤ i.val)
    (mem : w i ∈ S) (idle : ¬ Visits xs i)
    {a b : Fin n} (ia : i < a) (ib : i < b) (va : Visits xs a) (vb : Visits xs b) : a = b := by
  have sub : Inside S (high i.val w xs) := by
    intro P no
    rw [← letters_high]
    exact letters_off (on _ no) (fun _ f lt => False.elim (Nat.not_le_of_lt lt (Nat.le_trans ge f)))
  have lock := locked _ (Nat.le_refl _) _ _ leg idle
  obtain ⟨X,hx⟩ := List.exists_mem_of_ne_nil (high i.val w xs)
    (fun nil => high_nil nil _ (Nat.le_of_lt ia) va)
  have proper' (Y) (hy : Y ∈ high i.val w xs) : Y.1 < Y.2 :=
    proper _ _ leg Y ((high_sub ..).subset hy)
  have inside (Y) (hy : Y ∈ high i.val w xs) : Y.1 ∈ S ∧ Y.2 ∈ S :=
    ⟨Classical.byContradiction (fun no => (sub _ no _ hy).1 rfl),
     Classical.byContradiction (fun no => (sub _ no _ hy).2 rfl)⟩
  have first := proper' _ hx
  have x := inside _ hx
  have pair := lock _ hx
  have cover {C} (inS : C ∈ S) (away : C ≠ w i) : C = X.1 ∨ C = X.2 := by
    by_cases eq : C = X.1
    · exact .inl eq
    exact .inr ((s.unique mem x.1 pair.1.symm inS away.symm (Ne.symm eq)).symm.trans
      (s.unique mem x.1 pair.1.symm x.2 pair.2.symm (Fin.ne_of_lt first)))
  have one : OneEdge X.1 X.2 (high i.val w xs) := by
    intro Y hy
    have l := cover (inside _ hy).1 (lock _ hy).1
    have u := cover (inside _ hy).2 (lock _ hy).2
    have ord := proper' _ hy
    rw [edge,if_pos first]
    exact Prod.ext (show Y.1 = X.1 by omega) (show Y.2 = X.2 by omega)
  by_cases lt : a < b
  · exact False.elim (one.blocks leg (Nat.le_of_lt ia) lt (one.starts (Nat.le_of_lt ia) va) vb)
  by_cases gt : b < a
  · exact False.elim (one.blocks leg (Nat.le_of_lt ib) gt (one.starts (Nat.le_of_lt ib) vb) va)
  omega

theorem smaller_count {T : Fin n → Prop} (i : Fin n)
    (few : ∀ a b, T a → T b → i < a → i < b → a = b) :
    count T ≤ count (fun a => T a ∧ a < i) + 2 := by
  have part := count_union_disjoint (A := T) (B := fun a => T a ∧ a < i)
    (C := fun a => T a ∧ i ≤ a) (fun a => ⟨fun h => (Nat.lt_or_ge a.val i.val).imp
      (fun l => ⟨h,l⟩) (fun g => ⟨h,g⟩),fun v => v.elim And.left And.left⟩)
      (fun _ x y => Nat.not_le_of_lt x.2 y.2)
  have last := count_union_disjoint (A := fun a => T a ∧ i ≤ a)
    (B := fun a => T a ∧ a = i) (C := fun a => T a ∧ i < a)
    (fun a => by by_cases h : T a <;> simp [h] <;> omega)
    (fun a x y => by omega)
  have one := count_incl (A := fun a => T a ∧ a = i) (D := fun a => a = i) (fun _ h => h.2)
  rw [count_one] at one
  by_cases ex : ∃ a, T a ∧ i < a
  · obtain ⟨a,h⟩ := ex
    have := count_single (A := fun a => T a ∧ i < a) h (fun b l => few b a l.1 h.1 l.2 h.2)
    omega
  have := count_zero (A := fun a => T a ∧ i < a) (fun a h => ex ⟨a,h⟩)
  omega

end Hanoi.Replay.Switch
