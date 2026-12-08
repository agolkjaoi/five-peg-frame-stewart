import HanoiMarks
import HanoiFivePeg

/-! The before- and after-landing inequalities in the counting argument.
At a mark retain the disks below b other than the initially outside disks
of rank at least t. B bounds an actual preparation of this retained board. -/
namespace Hanoi

theorem TowerLowerBound.succ {w p H : Nat} (lower : TowerLowerBound w p H) :
    TowerLowerBound (w+1) p H := by
  intro src dst ne ms legal full
  obtain ⟨replay,hl,he,hc⟩ := project_selected Fin.castSucc (fun _ _ h => h)
    (fun _ => true) (fun _ => rfl) (fun _ => src) ms legal
  rw [full] at he
  have bound := lower src dst ne replay hl he
  exact Nat.le_trans bound (by simpa using hc)

namespace MarkProblem

variable {n : Nat} (g : MarkProblem n)

def kept (t : Nat) (c : Board n 5) (ds : List (Fin n)) :=
  ds.filter (fun d => !decide (t ≤ d.val ∧ c d ≠ g.P))

/-- After removing the outside disks of rank at least t, the preparation B
in both landing inequalities is available from the split recurrence alone. -/
theorem kept_preparation (t : Nat) (c : Board n 5) (below : List (Fin n))
    (sorted : below.Pairwise (· < ·)) :
    Reach (c ∘ (g.kept t c below).get) (fun _ => g.P) (t * (frameFive t + 1)) := by
  let ds := g.kept t c below
  have order : ds.Pairwise (· < ·) := sorted.filter _
  have increasing (i j : Fin ds.length) (h : i < j) : ds.get i < ds.get j :=
    List.pairwise_iff_getElem.mp order _ _ i.isLt j.isLt h
  have index (k : Nat) (hk : k < ds.length) : k ≤ (ds.get ⟨k,hk⟩).val := by
    induction k with
    | zero => omega
    | succ k ih =>
      have prev := ih (by omega)
      have lt := increasing ⟨k,by omega⟩ ⟨k+1,hk⟩ (Nat.lt_succ_self k)
      exact Nat.le_trans (Nat.succ_le_succ prev) lt
  apply frameFive_prepare
  intro i hi
  have rank := index i.val i.isLt
  have keptDisk := (List.mem_filter.mp (List.get_mem ds i)).2
  apply Classical.byContradiction
  intro outside
  have erased : decide (t ≤ (ds.get i).val ∧ c (ds.get i) ≠ g.P) = true :=
    decide_eq_true ⟨Nat.le_trans hi rank,outside⟩
  change (!decide (t ≤ (ds.get i).val ∧ c (ds.get i) ≠ g.P)) = true at keptDisk
  rw [erased] at keptDisk
  contradiction

private theorem kept_count (t : Nat) (c : Board n 5) (ds : List (Fin n)) :
    (g.kept t c ds).length + (ds.filter (fun d => decide (t ≤ d.val ∧ c d ≠ g.P))).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases h : decide (t ≤ d.val ∧ c d ≠ g.P) <;>
      simp only [kept,List.filter_cons,h,Bool.not_true,Bool.false_eq_true,if_false,if_true,
        List.length_cons,Bool.not_false] at ih ⊢ <;> omega

private theorem kept_replay (t : Nat) (mark : Board n 5) (below : List (Fin n)) (b : Fin n)
    (groups : g.small = below ++ [b]) (sorted : g.small.Pairwise (· < ·))
    (u : Board n 5) (ms : List (Move n 5)) (legal : LegalPath u ms) :
    Reach (u ∘ (g.kept t mark below).get) (run u ms ∘ (g.kept t mark below).get) (movesOf g.small ms) := by
  rw [groups] at sorted
  have ord := (List.pairwise_append.mp sorted).1.filter (fun d => !decide (t ≤ d.val ∧ mark d ≠ g.P))
  exact project_selected _ (fun i j lt => List.pairwise_iff_getElem.mp ord _ _ i.isLt j.isLt lt)
    (fun d => decide (d ∈ g.small)) (fun i => decide_eq_true (groups ▸ List.mem_append_left [b]
      (List.mem_filter.mp (List.get_mem (g.kept t mark below) i)).1)) u ms legal

private theorem kept_lt (t : Nat) (c : Board n 5) (below : List (Fin n)) (b : Fin n)
    (groups : g.small = below ++ [b]) (sorted : g.small.Pairwise (· < ·)) (i : Fin (g.kept t c below).length) :
    (g.kept t c below).get i < b := by
  rw [groups] at sorted
  exact (List.pairwise_append.mp sorted).2.2 _ (List.mem_filter.mp (List.get_mem _ i)).1 b (by simp)

private theorem lower_at_clear {w H limit : Nat} {P Q : Fin 5} (ne : P ≠ Q) {u : Board w 5}
    (route : Reach (fun _ => P) u limit) (bare : Evacuated (fun peg => peg ≠ P ∧ peg ≠ Q) u)
    (lower : TowerLowerBound (w+1) 5 H) : H ≤ 2*limit+1 := by
  obtain ⟨ms,hl,he,hc⟩ := route
  have feasible : EvacuationLength w P Q ms.length := ⟨ms,hl,he ▸ bare,rfl⟩
  have h := tower_bound_at_evacuation ne feasible lower
  omega

/-- Before landing, the prefix followed by preparation completes a tower,
and undoing preparation followed by the path to landing evacuates it.
Only small-disk moves of the original prefix and suffix are charged. -/
theorem before_landing_bound (t : Nat) (b : Fin n) (below : List (Fin n))
    (groups : g.small = below ++ [b]) (sorted : g.small.Pairwise (· < ·)) (rank : t ≤ b.val)
    (src : Fin 5) (ne : src ≠ g.P) (front next tail : List (Move n 5))
    (legal : LegalPath (fun _ => src) (front ++ (next ++ (b,g.P)::tail)))
    (outside : run (fun _ => src) front b ≠ g.P) (H B : Nat)
    (lower : TowerLowerBound (g.small.length - (g.outer t (run (fun _ => src) front)).length) 5 H)
    (prep : let c := run (fun _ => src) front
            Reach (c ∘ (g.kept t c below).get) (fun _ => g.P) B) :
    3*H ≤ 2*movesOf g.small (front ++ next) + 4*B + 1 := by
  let c := run (fun _ => src) front
  let ds := g.kept t c below
  have total := g.kept_count t c below
  have len : g.small.length - (g.outer t c).length = ds.length := by
    simp [outer,groups,rank,show c b ≠ g.P from outside] at ⊢
    simp at total
    dsimp only [ds]; omega
  change TowerLowerBound (g.small.length - (g.outer t c).length) 5 H at lower
  rw [len] at lower
  have ⟨frontLegal,rest⟩ := (legalPath_append ..).mp legal
  have ⟨nextLegal,landing⟩ := (legalPath_append ..).mp rest
  have hm : Legal (run c next) (b,g.P) := landing.1
  have full := (g.kept_replay t c below b groups sorted (fun _ => src) front frontLegal).trans prep
  obtain ⟨path,hl,he,hc⟩ := full
  have first := lower src g.P ne path hl he
  have ret := prep.back.trans (g.kept_replay t c below b groups sorted c next nextLegal)
  have second := lower_at_clear (Ne.symm hm.1) ret
    (fun i => (hm.2 _ (g.kept_lt t c below b groups sorted i)).symm) lower.succ
  simp only [movesOf,List.countP_append] at hc second ⊢
  omega

/-- After landing, the first departure and the return from the prepared
tower are disjoint. The landing itself can be the first departure. -/
theorem after_landing_bound (t : Nat) (b : Fin n) (below : List (Fin n))
    (groups : g.small = below ++ [b]) (sorted : g.small.Pairwise (· < ·))
    (allSmall : ∀ d, d ≤ b → d ∈ g.small) (src : Fin 5) (pre post : List (Move n 5))
    (legal : LegalPath (fun _ => src) (pre ++ (b,g.P)::post))
    (landed : run (fun _ => src) (pre ++ (b,g.P)::post) b = g.P) (W H B : Nat)
    (lowerW : TowerLowerBound (b.val+1) 5 W)
    (lowerH : let c := run (fun _ => src) (pre ++ (b,g.P)::post)
              TowerLowerBound (g.small.length - (g.outer t c).length) 5 H)
    (prep : let c := run (fun _ => src) (pre ++ (b,g.P)::post)
            Reach (c ∘ (g.kept t c below).get) (fun _ => g.P) B) :
    W + H ≤ 2 * (movesOf g.small (pre ++ (b,g.P)::post) + B) := by
  let before := run (fun _ => src) pre
  let after := place before b g.P
  let c := run after post
  let ds := g.kept t c below
  let prepareAt (u : Board n 5) := Reach (u ∘ (g.kept t u below).get) (fun _ => g.P) B
  change prepareAt _ at prep
  have endEq : run (fun _ => src) (pre ++ (b,g.P)::post) = c := run_append ..
  rw [endEq] at lowerH prep landed
  have total := g.kept_count t c below
  have len : g.small.length - (g.outer t c).length = ds.length+1 := by
    simp [outer,groups,landed]
    simp at total
    dsimp only [ds]; omega
  change TowerLowerBound (g.small.length - (g.outer t c).length) 5 H at lowerH
  rw [len] at lowerH
  have ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have hm : Legal before (b,g.P) := hr.1
  have endLegal : LegalPath (fun _ => src) (pre ++ [(b,g.P)]) :=
    (legalPath_append ..).mpr ⟨hl,hm,True.intro⟩
  obtain ⟨q,l,neq,feasible,cost⟩ := first_departure_charged b src _ endLegal
    ⟨(b,g.P),List.mem_append_right _ (by simp),rfl⟩ (fun d => decide (d ∈ g.small))
    (fun d hd => decide_eq_true (allSmall d hd))
  have first := tower_bound_at_evacuation neq feasible lowerW
  have ret := ((g.kept_replay t c below b groups sorted after post hr.2).trans prep).back
  have second := lower_at_clear (Ne.symm hm.1) ret (by
    intro i
    have lt := g.kept_lt t c below b groups sorted i
    simpa only [after,Function.comp_apply,place,if_neg (Fin.ne_of_lt lt)] using (hm.2 _ lt).symm) lowerH
  simp only [movesOf,List.countP_append,List.countP_cons,List.countP_nil,Nat.zero_add] at cost second ⊢
  omega

end MarkProblem
end Hanoi
