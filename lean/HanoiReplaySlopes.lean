import HanoiReplayCoverCredit

/-! A cut whose next application is allowed to use a different slope. -/
namespace Hanoi.Replay.Tail
open Essential GrosuCut Propagation

variable {n i a : Nat}

private theorem paid_suffix {c : Board n (i+4)}
    {xs : List (Move n (i+4))} {V : Word (i+4)}
    (le : a ≤ n) (leg : LegalPath c xs) (low : Covers a xs)
    (play : Plays (n-a) V) (inc : V.Sublist (high a c xs))
    (cost : 4*V.length + distance i (n-a) ≤ 4*(high a c xs).length + (2*i+3))
    (exactCost : Sharp (i+1) n) :
    distance (i+1) n + distance i (n-a) + 4 ≤ 4*xs.length := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at play cost ⊢
  obtain ⟨W,ok,_,len⟩ := reinsert a _ _ leg low inc play
  have := exactCost W ok
  omega

/-- The bottom may leave *inside* the observed interval. Low moves
after that departure may complete the required activity. In the second
branch the cost before the visitor remains a separate summand. -/
theorem gate_step {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {xs ys : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ m.val) (last : m.val+1 = n)
    (base : ∀ j, a ≤ j.val → c j = P)
    (full : LegalPath c ((xs++[(m,X)])++ys)) (idle : ¬Visits xs m)
    (loAll : Covers a ((xs++[(m,X)])++ys))
    (exactCost : Sharp (i+1) n) :
    distance (i+1) n + distance i (n-a) ≤ 4*(xs.length+ys.length) ∨
    ∃ d : Fin n, a ≤ d.val ∧ d < m ∧
      ∃ us D vs, xs = us ++ (d,D)::vs ∧ ¬Visits us d ∧
        distance (i+1) n + distance i (n-(d.val+1)) + 4*us.length ≤ 4*xs.length := by
  have leg := ((legalPath_append ..).mp full).1
  have ⟨lx,step⟩ := (legalPath_append c xs [(m,X)]).mp leg
  have old : run c xs m=P :=
    (run_stationary c m xs (fun a h e => idle ⟨a,h,e⟩)).trans (base m lt)
  have clear (j) (h : j < m) : run c xs j ≠ P ∧ run c xs j ≠ X := by
    rw [← old]; exact step.1.2 j h
  have moved (j) (ge : a ≤ j.val) (h : j < m) : Visits xs j := by
    apply Classical.byContradiction
    intro no
    exact (clear j h).1 ((run_stationary _ j xs (fun a h e => no ⟨a,h,e⟩)).trans (base j ge))
  have live (j : Fin n) (ge : a ≤ j.val) : Visits (xs++[(m,X)]) j := by
    rw [visits_append]
    by_cases eq : j = m
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    exact .inl (moved j ge (by omega))
  obtain ⟨d,L,small,lp,ll,off,hit⟩ := visitor_cut c P X m xs (base m lt) last (by omega) idle clear
  have safe (r : Nat) (gt : d.val < r) (le : r ≤ m.val) :
      Avoids L (high r c (xs++[(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high (fun j ge => off j (by omega)))
    simp only [high,old,if_neg (show ¬m.val < r by omega)]
    exact Avoids.single lp.symm ll.symm
  by_cases da : d.val < a
  · obtain ⟨_,V,play,inc,cost⟩ := clip_upper (q := i+2) (tower_clip i)
      (show a ≤ n by omega) P L _ base leg live (safe a da lt)
    have pay := paid_suffix (show a ≤ n by omega) full loAll play
      (show V.Sublist (high a c ((xs++[(m,X)])++ys)) by
        rw [high_append]
        exact inc.trans (List.sublist_append_left ..))
      (by rw [high_append,List.length_append]; omega) exactCost
    simp only [List.length_append,List.length_cons,List.length_nil] at pay
    exact Or.inl (by omega)
  obtain ⟨_,V,play,inc,cost⟩ := clip_upper (q := i+2) (tower_clip i)
    (show d.val+1 ≤ n from d.isLt) P L _ (c := c) (fun j ge => base j (by omega))
    leg (fun j ge => live j (by omega)) (safe _ (by omega) (by omega))
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move d xs (moved d (by omega) small)
  have fixed : ¬Visits us d := fun ⟨t,h,e⟩ => fix t h e
  have hi (k) (ge : d ≤ k) : ¬Visits us k := by
    by_cases e : k=d
    · exact e.symm ▸ fixed
    exact (barrier d k (by omega) c us ((legalPath_append ..).mp lx).1 fixed).1
      ((base k (by omega)).trans (base d (by omega)).symm)
  have empty := high_idle (d.val+1) c us (fun k ge => hi k (by omega))
  have lo : Covers (d.val+1) (((d,D)::vs)++[(m,X)]) := by
    intro j low
    rw [visits_append]
    left
    by_cases eq : j=d
    · exact ⟨_,List.mem_cons_self,eq.symm⟩
    obtain ⟨k,ge,km,on⟩ := hit j (by omega)
    have seen := on.split.resolve_left (fun early => (clear j (by omega)).1
      ((early.start_of_idle (hi k ge)).symm.trans (base k (by omega))))
    have v := ((visits_append ..).mp (moved k (by omega) km)).resolve_left (hi k ge)
    apply seen.activation ((legalPath_append ..).mp lx).2 (show j < k by omega) v
    rw [run_append]
  rw [List.append_assoc] at leg inc cost
  rw [high_append,empty,List.nil_append] at inc cost
  have pay := paid_suffix (show d.val+1 ≤ n from d.isLt)
    ((legalPath_append ..).mp leg).2 lo play inc cost exactCost
  simp only [List.length_append,List.length_cons,List.length_nil] at pay
  refine Or.inr ⟨d,by omega,small,us,D,vs,rfl,fixed,?_⟩
  simp only [List.length_append,List.length_cons]
  omega

/-- With slope 2w on the full word, the saving in the predecessor
has slope w. Here C and B denote the two cell intercepts. -/
theorem halve_price {w C B s r X Y R : Nat}
    (cost : 4*(2*w*s+B) ≤ 4*C + 4*(w*r) + X)
    (gate : X + 4*Y ≤ 4*R) :
    2*w*s+B+Y ≤ C+w*r+R := by
  omega

end Hanoi.Replay.Tail

namespace Hanoi.Replay.General
open Essential Propagation

theorem slopes_knot : start 3 (4+4) = 330 := by
  have h := SixCutoff.start_six 8
  rw [FrameLevels.tet_formula] at h
  change start 3 8 = _
  omega

theorem slopes_constant : K 3 4 = 4733 := by
  have h := exact_constant 3 4
  have s := SixCutoff.start_six 7
  have b := SixCutoff.base_six 6
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 4 + base 3 7 + 2*3+5 = 2^7*start 3 7 at h
  omega

/-- The two remaining premises refer to sizes on one finite interval
and prices from index 4 on. No lower replay price is assumed. -/
theorem six_from_slopes
    (prices : ∀ t, 4 ≤ t → Price 3 t)
    (finite : ∀ m, 153 ≤ m → m ≤ 330 → ∀ W : Word 6, Plays m W →
      2^5*m ≤ W.length + 4733)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 4) (support_from_tail prices ?_) n
  intro m hm W play
  rw [slopes_knot] at hm
  rw [slopes_constant]
  by_cases lo : 153 ≤ m
  · exact finite m lo hm W play
  have := play.size
  change 2^5*m ≤ _
  omega

end Hanoi.Replay.General
