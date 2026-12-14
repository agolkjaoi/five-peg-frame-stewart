import HanoiShortSupport

/-! The base of the strict replay estimate. Every return to an already
visited peg costs one extra unit in the slope-two bound, on any board. -/
namespace Hanoi.Replay.Detour
open Essential FrameLevels IntervalBound ShortTrips ShortTrips.Middle

variable {n p : Nat} {c : Board n p} {ms : List (Move n p)} {d : Fin n}

def support (c : Board n p) (ms : List (Move n p)) (d : Fin n) : List (Fin p) :=
  (List.finRange p).filter fun x => decide (x ∈ itinerary d c ms)

theorem support_mem (x : Fin p) : x ∈ support c ms d ↔ x ∈ itinerary d c ms := by
  have mem : x ∈ List.finRange p := List.mem_iff_get.mpr ⟨⟨x.val,by simp⟩,by simp⟩
  simp [support, mem]

theorem at_support (c : Board n p) (ms : List (Move n p)) (d : Fin n) (t : Nat) :
    pos c ms t d ∈ support c ms d :=
  (support_mem _).mpr (List.mem_of_getElem? (look c ms d t))

def returns (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  (itinerary d c ms).length - (support c ms d).length

def total (c : Board n p) (ms : List (Move n p)) :=
  ((List.finRange n).map (returns c ms)).sum

theorem sizes (leg : LegalPath c ms) (live : Visits ms d) :
    2 ≤ (support c ms d).length ∧ (¬HasPair c ms d → 3 ≤ (support c ms d).length) := by
  obtain ⟨m,hm,e⟩ := live
  have paid : 0 < movesOf [d] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
  obtain ⟨t,a,b,_,ev⟩ := event_at c ms leg d 0 paid
  have ab : a ≠ b := ev.source ▸ ev.allowed.1
  have ha := at_support c ms d t
  have hb := at_support c ms d (t+1)
  rw [ev.source] at ha
  rw [ev.afterPeg] at hb
  constructor
  · exact Grosu.distinct_count [a,b] _ (by simp [ab]) (by
      intro x h; simp at h; rcases h with rfl | rfl <;> assumption)
  intro none
  obtain ⟨s,clear⟩ := witness none ev
  obtain ⟨xa,xb⟩ := clear d (Nat.le_refl _)
  exact Grosu.distinct_count [pos c ms s d,a,b] _ (by simp [ab,xa,xb]) (by
    intro x h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact at_support c ms d s
    · exact ha
    · exact hb)

/-- A largest user is unique even if several different pairs are available. -/
theorem owner_count {c : Board n (p+1)} {ms : List (Move n (p+1))}
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (owned : ∀ d ∈ ds, HasPair c ms d) : ds.length ≤ tri p := by
  classical
  let label (d : Fin n) := if h : d ∈ ds then (owned d h).choose else []
  have cert (d : Fin n) (h : d ∈ ds) : label d ∈ labels (p+1) 2 ∧
      (label d).length = 2 ∧ Owner c ms d (label d) := by
    simpa [label,h] using (owned d h).choose_spec
  have nd : (ds.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sorted
    intro i d hi hd lt eq
    have left := (cert i hi).2.2
    rw [eq] at left
    exact left.2 d lt (cert d hd).2.2.1
  have h := Grosu.distinct_count _ (labels (p+1) 2) nd (by
    intro S mem; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem; exact (cert d hd).1)
  have len := (choice_lengths (List.finRange (p+1))).2.1
  simp only [List.length_finRange,tri_succ] at len
  rw [List.length_map,labels] at h
  omega

theorem return_bound (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (live : ∀ i, Visits ms i) :
    2*n + total c ms ≤ ms.length + tri p := by
  classical
  let own (i : Fin n) := decide (HasPair c ms i)
  have count := owner_count (c:=c) (ms:=ms) ((List.finRange n).filter own)
    ((Grosu.ranks_sorted n).filter own) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have charge (ds : List (Fin n)) (nd : ds.Nodup) :
      2*ds.length + (ds.map (returns c ms)).sum ≤ movesOf ds ms + (ds.filter own).length := by
    induction ds with
    | nil => simp
    | cons i ds ih =>
      have tail := ih (List.nodup_cons.mp nd).2
      obtain ⟨lo,hi⟩ := sizes leg (live i)
      have len := itinerary_length i c ms
      have within : (support c ms i).length ≤ (itinerary i c ms).length :=
        Grosu.distinct_count _ _ (((Grosu.ranks_sorted (p+1)).filter _).imp Fin.ne_of_lt)
          (fun x h => (support_mem x).mp h)
      rw [movesOf_cons ms i ds nd, List.map_cons, List.sum_cons, List.length_cons]
      by_cases h : HasPair c ms i
      · rw [List.filter_cons_of_pos (by simpa [own] using h),List.length_cons]
        unfold returns at *
        omega
      · have := hi h
        rw [List.filter_cons_of_neg (by simpa [own] using h)]
        unfold returns at *
        omega
  have bound := charge (List.finRange n) ((Grosu.ranks_sorted n).imp Fin.ne_of_lt)
  rw [List.length_finRange] at bound
  have budget : movesOf (List.finRange n) ms ≤ ms.length := List.countP_le_length
  unfold total
  omega

/-- A disk's first two moves leave a peg and return to it. -/
theorem loop_cost {x y : Fin p} {tail : List (Fin p)}
    (loop : itinerary d c ms = x::y::x::tail) : 0 < returns c ms d := by
  have nd : (support c ms d).Nodup := ((Grosu.ranks_sorted p).filter _).imp Fin.ne_of_lt
  have small := Grosu.distinct_count _ (y::x::tail) nd (by
    intro z h
    rw [support_mem,loop] at h
    simp at h ⊢
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  simp only [returns,loop,List.length_cons] at *
  omega

theorem four_base (c : Board n 4) (ms : List (Move n 4))
    (leg : LegalPath c ms) (live : ∀ i, Visits ms i) {a : Fin n} {I K : Fin 4}
    {tail : List (Fin 4)} (loop : itinerary a c ms = I::K::I::tail) :
    2*n + 1 ≤ ms.length + 6 := by
  have eq := return_bound 3 c ms leg live
  have mem : a ∈ List.finRange n := List.mem_iff_get.mpr ⟨⟨a.val,by simp⟩,by simp⟩
  have positive (ds : List (Fin n)) (h : a ∈ ds) : 0 < (ds.map (returns c ms)).sum := by
    induction ds with
    | nil => contradiction
    | cons j ds ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · have := loop_cost loop
        omega
      · have := ih h
        omega
  have lt : 0 < total c ms := positive _ mem
  rw [show tri 3 = 6 by decide] at eq
  omega

end Hanoi.Replay.Detour
