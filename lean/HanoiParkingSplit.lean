import HanoiPegOrder
import HanoiPegCompression

/-! Charge the motions of the final pile, the selected outsiders, and
all exceptional disks directly on the original parent evacuation. -/
namespace Hanoi.ParkingSplit
open PegOrder

variable {n k j p : Nat}

private def renameRoute {q : Nat} (name : Fin p → Fin q) (r : Route k p) : Route k q :=
  ⟨r.disk,name r.src,name r.dst⟩

private theorem omit_routes (P : Fin (p+2)) (c : Board k (p+2)) (xs : List (Route k (p+2)))
    (initial : ∀ i, c i ≠ P) (actual : Follows c xs) (off : ∀ e ∈ xs, e.dst ≠ P) :
    let ys := xs.map (renameRoute (omitPeg P))
    Follows (omitPeg P ∘ c) ys ∧
    run (omitPeg P ∘ c) (ys.map Route.move) = omitPeg P ∘ run c (xs.map Route.move) ∧
    ∀ i, run c (xs.map Route.move) i ≠ P := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,initial⟩
  | cons e xs ih =>
    have dst := off e (by simp)
    have update : place (omitPeg P ∘ c) e.disk (omitPeg P e.dst) = omitPeg P ∘ place c e.disk e.dst := by
      funext i; by_cases eq : i=e.disk <;> simp [place,eq,Function.comp_apply]
    have clear (i : Fin k) : place c e.disk e.dst i ≠ P := by
      by_cases eq : i=e.disk <;> simp [place,eq,dst,initial]
    obtain ⟨tail,last,empty⟩ := ih _ clear actual.2 (fun y mem => off y (List.mem_cons_of_mem e mem))
    rw [← update] at tail last
    have step : Valid (omitPeg P ∘ c) (renameRoute (omitPeg P) e) := by
      refine ⟨congrArg (omitPeg P) actual.1.1,?_,?_⟩
      · exact fun eq => actual.1.2.1 (omit_inj (initial _) dst eq)
      · intro i lt
        exact ⟨fun eq => (actual.1.2.2 i lt).1 (omit_inj (initial i) (initial _) eq),
          fun eq => (actual.1.2.2 i lt).2 (omit_inj (initial i) dst eq)⟩
    exact ⟨⟨step,tail⟩,last,empty⟩

/-- Routes of the selected outsiders on one fewer peg. The source of
each move is taken from the original parent board. -/
def reduced (P A : Fin (p+2)) (tag : Fin n → Option (Fin k)) (ms : List (Move n (p+2))) :=
  (selectRoutes tag (record (fun _ => A) ms)).map (renameRoute (omitPeg P))

/-- Price actually paid by disks neither selected nor in the final pile. -/
def exceptional (b : Board n p) (P : Fin p) (tag : Fin n → Option (Fin k))
    (ms : List (Move n p)) := ms.countP (fun m => (tag m.1).isNone && b m.1 != P)

private theorem omitted_counts (b : Board n p) (P : Fin p) (tag : Fin n → Option (Fin k))
    (disjoint : ∀ d, b d = P → tag d = none) (ms : List (Move n p)) :
    ms.countP (fun m => (tag m.1).isNone) =
      ms.countP (fun m => b m.1 == P) + exceptional b P tag ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases onPile : b m.1 = P
    · have dropped := disjoint m.1 onPile
      simp [exceptional,List.countP_cons,onPile,dropped] at ih ⊢; omega
    · cases select : tag m.1 <;> simp [exceptional,List.countP_cons,onPile,select] at ih ⊢ <;> omega

private theorem child_distance (i h : Nat) (A X : Fin (i+3)) (ax : A ≠ X) :
    Propagation.distance i (h+1) ≤ 2*evacuationDistance h A X+1 := by
  obtain ⟨v,va,vx⟩ := spare_peg (by omega : 3 ≤ i+3) A X
  obtain ⟨xs,legal,last,_⟩ := (Propagation.distance_spec i h).1 A v
  have ev : EvacuationLength h A X xs.length := ⟨xs,legal,by rw [last]; exact fun _ => ⟨va,vx⟩,rfl⟩
  exact tower_bound_at_evacuation ax (evacuationDistance_spec ev).1 (Propagation.tower_lower i (h+1))

/-- A lower bound on the *actual parent path*, allowing arbitrary small
parking witnesses and arbitrary ranks among the selected outsiders. -/
theorem physical_split (i : Nat) (A X P : Fin (i+4)) (ax : A ≠ X) (ap : A ≠ P) (xp : X ≠ P)
    (ms : List (Move n (i+4))) (legal : LegalPath (fun _ => A) ms)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) ms))
    (idx : Fin k → Fin n) (tag : Fin n → Option (Fin k)) (ord : ∀ a b, a < b → idx a < idx b)
    (tags : ∀ d a, tag d = some a ↔ idx a = d)
    (off : ∀ e ∈ selectRoutes tag (record (fun _ => A) ms), e.dst ≠ P)
    (V : Fin (i+3)) (good : V ≠ omitPeg P A ∧ V ≠ omitPeg P X)
    (park : Board j (i+3)) (empty : ∀ a, park a ≠ omitPeg P A ∧ park a ≠ V)
    {G : Nat} (prep : Reach (fun _ => omitPeg P A) park G)
    (free : ∀ e ∈ (ancestors V (reduced P A tag ms)).1, ∀ a, park a ≠ e.src ∧ park a ≠ e.dst) :
    let b := run (fun _ => A) ms
    2*Propagation.distance (i+1) (PegCompression.pile b P).length + Propagation.distance i (j+k+1)
      + 2*exceptional b P tag ms ≤ 2*ms.length+1+4*G := by
  let b := run (fun _ => A) ms
  let pile := PegCompression.pile b P
  have onPile (t : Fin pile.length) : b (pile.get t) = P :=
    beq_iff_eq.mp (List.mem_filter.mp (List.get_mem pile t)).2
  obtain ⟨left,ll,le,lc⟩ := project_selected pile.get
    (Essential.order_get pile ((Grosu.ranks_sorted n).filter _)) (fun d => b d == P)
    (fun t => beq_iff_eq.mpr (onPile t)) (fun _ => A) ms legal
  have tower := Propagation.tower_lower (i+1) pile.length A P ap left ll (le.trans (funext onPile))
  obtain ⟨f,orig⟩ := record_spec (fun _ => A) ms legal
  obtain ⟨sub,el,counts⟩ := select_spec idx tag ord tags _ _ f
  rw [orig] at el
  change run (fun _ : Fin k => A) ((selectRoutes tag (record (fun _ => A) ms)).map Route.move) = b ∘ idx at el
  obtain ⟨small,last,finalOff⟩ := omit_routes P _ _ (fun _ => ap) sub off
  rw [el] at last finalOff
  have disjoint (d : Fin n) (dp : b d=P) : tag d=none := by
    cases eq : tag d with
    | none => rfl
    | some t => exact False.elim (finalOff t (by simpa [Function.comp_def,(tags d t).mp eq,b] using dp))
  have finalBoard : Evacuated (fun v => v ≠ omitPeg P A ∧ v ≠ omitPeg P X)
      (run (fun _ => omitPeg P A) ((reduced P A tag ms).map Route.move)) := by
    intro a
    have eq := congrFun last a
    change run (fun _ => omitPeg P A) ((reduced P A tag ms).map Route.move) a =
      omitPeg P (b (idx a)) at eq
    rw [eq]
    exact ⟨fun h => (ends _).1 (omit_inj (finalOff a) ap h),fun h => (ends _).2 (omit_inj (finalOff a) xp h)⟩
  have parkBound := evacuation_from_routes good park empty prep _ small finalBoard free
  have child := child_distance i (j+k) (omitPeg P A) (omitPeg P X) (fun h => ax (omit_inj ap xp h))
  have len := congrArg List.length orig
  have charges := congrArg (List.countP (fun m : Move n (i+4) => (tag m.1).isNone)) orig
  simp only [List.length_map] at len parkBound
  simp only [List.countP_map,Function.comp_def,Route.move] at charges
  have paid := omitted_counts b P tag disjoint ms
  change 2*Propagation.distance (i+1) pile.length+Propagation.distance i (j+k+1)
    +2*exceptional b P tag ms ≤ _
  omega

/-- For every permitted selection of outsiders, a first failure pays
strictly less for the exceptions than twice the preparation price. -/
theorem first_failure (i l e : Nat) (A X P : Fin (i+4)) (ax : A ≠ X) (ap : A ≠ P) (xp : X ≠ P)
    (ms : List (Move n (i+4))) (legal : LegalPath (fun _ => A) ms)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) ms))
    (idx : Fin k → Fin n) (tag : Fin n → Option (Fin k)) (ord : ∀ a b, a < b → idx a < idx b)
    (tags : ∀ d a, tag d = some a ↔ idx a = d)
    (off : ∀ t ∈ selectRoutes tag (record (fun _ => A) ms), t.dst ≠ P)
    (V : Fin (i+3)) (good : V ≠ omitPeg P A ∧ V ≠ omitPeg P X)
    (park : Board j (i+3)) (empty : ∀ a, park a ≠ omitPeg P A ∧ park a ≠ V)
    {G : Nat} (prep : Reach (fun _ => omitPeg P A) park G)
    (free : ∀ t ∈ (ancestors V (reduced P A tag ms)).1, ∀ a, park a ≠ t.src ∧ park a ≠ t.dst)
    (pileNonempty : 0 < (PegCompression.pile (run (fun _ => A) ms) P).length)
    (sizes : (PegCompression.pile (run (fun _ => A) ms) P).length+(j+k)=n)
    (cell : n+1=Propagation.start (i+1) l+e) (fit : e ≤ Propagation.width (i+1) l)
    (cheap : 2*ms.length+1 < Propagation.cost (i+1) l e)
    (same : ∀ m, m<n+1 → Propagation.Plan (i+1) m (Propagation.distance (i+1) m))
    (fewer : ∀ m, m<n+1 → Propagation.Plan i m (Propagation.distance i m)) :
    exceptional (run (fun _ => A) ms) P tag ms < 2*G := by
  have lower := physical_split i A X P ax ap xp ms legal ends idx tag ord tags off V good park empty prep free
  let s := (PegCompression.pile (run (fun _ => A) ms) P).length
  change 0 < s at pileNonempty
  change s+(j+k)=n at sizes
  have plan := Propagation.Plan.split (Nat.zero_lt_succ _) (same s (by omega)) (fewer (j+k+1) (by omega))
  have size : s+(j+k+1)=Propagation.start (i+1) l+e := by omega
  have fs := (Propagation.optimal_split_cost (i+1) l e fit).2 _ (size ▸ plan)
  change 2*Propagation.distance (i+1) s+Propagation.distance i (j+k+1)+_ ≤ _ at lower
  omega

end Hanoi.ParkingSplit
