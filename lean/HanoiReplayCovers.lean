import HanoiSixReplayTail
import HanoiReplayTailSupport

/-! Restart descent at a request boundary. The reserve can consist
of a subconfiguration which is only *reachable* as a tower. A prefix
which was not charged against any request is paid for once. -/
namespace Hanoi.Replay.Tail
open Essential GrosuCut Propagation

variable {n i a B credit : Nat}

/-- Every rank where the omitted-peg bound is too small must be
covered by a tower obtainable at a specified preparation cost, or
by the unspent credit alone. No information about moves preceding
the observation is required by the induction. -/
theorem prepared_descent {c : Board n (i+4)} {P : Fin (i+4)}
    (pos : 0 < a) (base : ∀ j, a ≤ j.val → c j = P)
    (reserve : ∀ j : Fin n, a ≤ j.val →
      distance (i+1) (j.val+1) ≤ 2*(credit+B)+1 ∨
      (Sharp (i+1) (j.val+1) ∧
        distance (i+1) (j.val+1) ≤ distance i (j.val+1-a)) ∨
      ∃ v A, ∃ f : Fin (v+1) → Fin n, (∀ b d, b < d → f b < f d) ∧
        f (Fin.last v) = j ∧ Reach (c ∘ f) (fun _ => P) A ∧
        distance (i+1) (j.val+1)+2*A ≤ distance (i+1) (v+1)+2*(credit+B))
    (m : Fin n) (ge : a ≤ m.val) (xs : List (Move n (i+4))) (X : Fin (i+4))
    (leg : LegalPath c (xs++[(m,X)])) (idle : ¬Visits xs m) :
    distance (i+1) (m.val+1) ≤ 2*(credit+xs.length+B)+1 := by
  generalize he : m.val = z
  induction z using Nat.strongRecOn generalizing m xs X with
  | ind z ih =>
    rw [← he]
    rcases reserve m ge with paid | ⟨sharp,enough⟩ | ⟨v,A,f,order,last,prep,pay⟩
    · omega
    · have aux := at_rank (U := credit+B) pos ge base leg idle sharp
      rw [Nat.min_eq_left enough] at aux
      suffices distance (i+1) (m.val+1) ≤ 2*xs.length+1+2*(credit+B) by omega
      apply aux
      intro d da dm us D vs eq fixed
      have step : LegalPath c (us++[(d,D)]) := by
        rw [eq] at leg
        exact ((legalPath_append _ _ (vs++[(m,X)])).mp (by simpa using leg)).1
      have h := ih d.val (by omega) d da us D step fixed rfl
      omega
    · have hit : Visits ([]++(xs++[(m,X)])) (f (Fin.last v)) :=
        ⟨(m,X),by simp,last.symm⟩
      have cost := tower_at_visit f order _ [] (xs++[(m,X)]) leg hit P
        (B := A) prep (tower_lower (i+1) _)
      simp only [List.length_nil,List.length_append,List.length_cons] at cost
      omega

/-- A complete interval on any number of pegs. Each peg other than
P is empty at some observation, possibly at either endpoint. There
is a cut r such that all higher disks stay on their original side
of P. The low and the high-outside projections are essential, the
latter with one fewer peg, and pay from disjoint letters. -/
theorem cover_split {p : Nat} {c : Board n (p+2)} {P : Fin (p+2)}
    {xs : List (Move n (p+2))} (leg : LegalPath c xs)
    (cover : ∀ Q, Q ≠ P → ∃ us vs, xs = us++vs ∧ ∀ j, run c us j ≠ Q) :
    ∃ r, r ≤ n ∧
      (∀ j : Fin n, r ≤ j.val →
        (c j = P → ¬Visits xs j) ∧ (c j ≠ P → ¬AtPeg c xs j P)) ∧
      ∃ U : Word (p+2), ∃ V : Word (p+1), Plays r U ∧
        Plays (count (fun j : Fin n => r ≤ j.val ∧ c j ≠ P)) V ∧
        U.length+V.length ≤ xs.length := by
  classical
  have fixed (j : Fin n) (idle : ¬Visits xs j) : c j = P := by
    apply Classical.byContradiction
    intro out
    obtain ⟨us,vs,rfl,clear⟩ := cover (c j) out
    exact clear j (run_stationary _ j us
      (fun a ha e => idle ⟨a,List.mem_append_left _ ha,e⟩))
  let safe (r : Nat) := ∀ j : Fin n, r ≤ j.val → Visits xs j → ¬AtPeg c xs j P
  have all : safe n := fun j ge => False.elim (by omega)
  obtain ⟨r,good,least⟩ := least_witness (A := safe) ⟨n,all⟩
  have rn := least n all
  have sides (j : Fin n) (ge : r ≤ j.val) :
      (c j = P → ¬Visits xs j) ∧ (c j ≠ P → ¬AtPeg c xs j P) := by
    constructor
    · exact fun on v => good j ge v ⟨[],xs,rfl,on⟩
    · intro off
      exact good j ge (Classical.byContradiction (fun idle => off (fixed j idle)))
  let low := fun j : Fin n => j.val < r
  let outside := fun j : Fin n => r ≤ j.val ∧ c j ≠ P
  have activeLow (j : Fin n) (lt : low j) : Visits xs j := by
    apply Classical.byContradiction
    intro idle
    have atEnd := (run_stationary _ j xs (fun a h e => idle ⟨a,h,e⟩)).trans (fixed j idle)
    apply Nat.not_le.mpr lt
    apply least
    intro k ge v seen
    by_cases eq : j = k
    · exact idle (eq.symm ▸ v)
    exact idle (seen.activation leg (by omega) v atEnd)
  have activeOut (j : Fin n) (h : outside j) : Visits xs j :=
    Classical.byContradiction (fun idle => h.2 (fixed j idle))
  obtain ⟨ys,ly,_,_,vy,_,_,py,_⟩ :=
    select_full _ (order_get _ (ranks_sorted low)) c xs leg
  obtain ⟨zs,lz,_,_,vz,_,obs,pz,_⟩ :=
    select_full _ (order_get _ (ranks_sorted outside)) c xs leg
  have lo : Plays (count low) (word (c ∘ (ranks low).get) ys) :=
    ⟨_,_,ly,fun j => vy j (activeLow _ (mem_ranks.mp (List.get_mem ..))),rfl⟩
  have hi : Plays (count outside) (word (c ∘ (ranks outside).get) zs) :=
    ⟨_,_,lz,fun j => vz j (activeOut _ (mem_ranks.mp (List.get_mem ..))),rfl⟩
  have miss : Avoids P (word (c ∘ (ranks outside).get) zs) := by
    rw [← high_zero]
    apply avoid_high
    intro j _ seen
    have h : outside ((ranks outside).get j) := mem_ranks.mp (List.get_mem ..)
    exact (sides _ h.1).2 h.2 ((obs j P).mpr seen)
  obtain ⟨V,play,eq⟩ := hi.shrink miss
  rw [show count low = r from count_lt rn] at lo
  refine ⟨r,rn,sides,_,V,lo,play,?_⟩
  have len := congrArg List.length eq
  rw [List.length_map,length_word] at len
  have pay (S : Fin n → Prop) (j : Fin n) : S j ↔ ∃ k, (ranks S).get k = j :=
    mem_ranks.symm.trans List.mem_iff_get
  rw [length_word,len,py low (pay low),pz outside (pay outside)]
  exact work_disjoint (fun _ lt h => Nat.not_le.mpr lt h.1) _

/-- It suffices to test the interval-count bound where the next
integer number of transfers becomes affordable. The scaled bound
has upward slope at most one. -/
theorem integer_switch {setup f budget q Y N : Nat} (bound : Nat → Nat)
    (mono : ∀ a b, a ≤ b → bound a ≤ bound b)
    (slow : ∀ a b, a ≤ b → bound b + a ≤ bound a + b)
    (ok : f*N ≤ bound Y)
    (prev : setup+f*q ≤ budget)
    (next : bound (setup+f*(q+1)-budget) < f*(q+1)) :
    setup+f*N ≤ budget+Y := by
  let y := setup+f*(q+1)-budget
  by_cases low : Y ≤ y
  · have le : N ≤ q := by
      apply Classical.byContradiction
      intro h
      have z := Nat.mul_le_mul_left f (show q+1 ≤ N by omega)
      have := mono Y y low
      unfold y at *
      omega
    have := Nat.mul_le_mul_left f le
    omega
  have := slow y Y (by omega)
  unfold y at *
  omega

/-- If paying for N intervals fails, at least q+1 are present.
Delete the N-(q+1) cheapest ones. Their cost cancels the variable
part of the spare budget for *every* subset of the survivors. -/
theorem drop_cheapest {setup f budget q rem Y N : Nat}
    (div : budget = setup+f*q+rem) (lt : rem < f)
    (failure : budget+Y < setup+f*N) :
    q+1 ≤ N ∧ ∀ D m B : Nat, D + f*(N-(q+1)) + m ≤ Y+B →
      D+m ≤ (f-rem-1)+B := by
  have many : q+1 ≤ N := by
    by_cases h : N ≤ q
    · have := Nat.mul_le_mul_left f h
      omega
    omega
  have eq := congrArg (fun x => f*x) (Nat.sub_add_cancel many)
  change f*(N-(q+1)+(q+1)) = f*N at eq
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at eq
  exact ⟨many, fun D m B h => by omega⟩

/-- In the last case the cap from the original right-arm estimate
bounds the number of still untouched shares in each selected prefix.
Only the three capacity implications here require numerical input. -/
theorem adaptive_23 {N Y : Nat} (raw : Y ≤ 509)
    (first : Y ≤ 509 → N ≤ 27)
    (second : Y ≤ 204 → N ≤ 26)
    (third : Y ≤ 75 → N ≤ 23) :
    177+129+129*N ≤ 3584+Y := by
  omega

end Hanoi.Replay.Tail

namespace Hanoi.Replay.General
open Essential Propagation

theorem covers_knot : start 3 (8+4) = 1365 := by
  have h := SixCutoff.start_six 12
  rw [FrameLevels.tet_formula] at h
  change start 3 12 = _
  omega

theorem covers_constant : K 3 8 = 394749 := by
  have h := exact_constant 3 8
  have s := SixCutoff.start_six 11
  have b := SixCutoff.base_six 10
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 8 + base 3 11 + 2*3+5 = 2^11*start 3 11 at h
  omega

/-- The two remaining premises refer to sizes on one finite interval
and prices from index 8 on. No lower replay price is assumed. -/
theorem six_from_covers
    (prices : ∀ t, 8 ≤ t → Price 3 t)
    (finite : ∀ m, 773 ≤ m → m ≤ 1365 → ∀ W : Word 6, Plays m W →
      2^9*m ≤ W.length + 394749)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 8) (support_from_tail prices ?_) n
  intro m hm W play
  rw [covers_knot] at hm
  rw [covers_constant]
  by_cases lo : 773 ≤ m
  · exact finite m lo hm W play
  have := play.size
  change 2^9*m ≤ _
  omega

end Hanoi.Replay.General
