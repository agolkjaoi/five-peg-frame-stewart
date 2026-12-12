import HanoiFourPeg

/-! Replay a prescribed large-disk path with one move for each retained
small disk. Times enumerate events in the merged list, beginning at zero. -/
namespace Hanoi.DirectSchedule

variable {n p cut : Nat}

/-- Source piles are unpacked top first, target piles are built bottom
first, and a peg used in both roles finishes unpacking before any arrival. -/
structure Order (cut : Nat) (U V : Board n p) (time : Fin n → Nat) : Prop where
  different : ∀ i, i.val < cut → U i ≠ V i
  source : ∀ i d : Fin n, i < d → d.val < cut → U i = U d → time i < time d
  target : ∀ i d : Fin n, i < d → d.val < cut → V i = V d → time d < time i
  across : ∀ i d : Fin n, i.val < cut → d.val < cut → U i = V d → time i < time d

/-- The large board is read only at large ranks. A large event must
follow every small departure from either endpoint and precede every
small arrival there. These are comparisons of prescribed event times. -/
structure Schedule (cut T : Nat) (U V : Board n p) (time : Fin n → Nat)
    (big : Nat → Board n p) (event : Nat → Move n p) : Prop where
  occurs : ∀ i, i.val < cut → time i < T
  atTime : ∀ t, t < T → ∀ i, i.val < cut → ((event t).1 = i ↔ time i = t)
  lands : ∀ t, t < T → (event t).1.val < cut → (event t).2 = V (event t).1
  update : ∀ t, t < T → ∀ i, cut ≤ i.val →
    big (t+1) i = place (big t) (event t).1 (event t).2 i
  legalLarge : ∀ t, t < T → cut ≤ (event t).1.val →
    big t (event t).1 ≠ (event t).2 ∧ ∀ i, cut ≤ i.val → i < (event t).1 →
      big t i ≠ big t (event t).1 ∧ big t i ≠ (event t).2
  release : ∀ t, t < T → cut ≤ (event t).1.val → ∀ i, i.val < cut →
    (U i = big t (event t).1 ∨ U i = (event t).2) → time i < t
  settle : ∀ t, t < T → cut ≤ (event t).1.val → ∀ i, i.val < cut →
    (V i = big t (event t).1 ∨ V i = (event t).2) → t < time i

private def board (cut : Nat) (U V : Board n p) (time : Fin n → Nat)
    (big : Nat → Board n p) (t : Nat) : Board n p := fun i =>
  if i.val < cut then (if time i < t then V i else U i) else big t i

private theorem step {T : Nat} {U V : Board n p} {time : Fin n → Nat}
    {big : Nat → Board n p} {event : Nat → Move n p}
    (order : Order cut U V time) (s : Schedule cut T U V time big event) {t : Nat} (ht : t < T) :
    Legal (board cut U V time big t) (event t) := by
  let d := (event t).1
  by_cases low : d.val < cut
  · have now : time d = t := (s.atTime t ht d low).mp rfl
    have dst := s.lands t ht low
    have src : board cut U V time big t d = U d := by simp [board,low,now]
    change board cut U V time big t d ≠ (event t).2 ∧ _
    rw [src,dst]
    refine ⟨order.different d low,?_⟩
    intro i lt
    have small : i.val < cut := Nat.lt_trans lt low
    change board cut U V time big t i ≠ U d ∧ board cut U V time big t i ≠ V d
    by_cases moved : time i < t
    · simp only [board,small,if_true,moved]
      exact ⟨fun e => (Nat.not_lt_of_ge (Nat.le_of_lt moved)) (now ▸ order.across d i low small e.symm),
        fun e => (Nat.not_lt_of_ge (Nat.le_of_lt moved)) (now ▸ order.target i d lt low e)⟩
    · simp only [board,small,if_true,moved,if_false]
      exact ⟨fun e => moved (now ▸ order.source i d lt low e),
        fun e => moved (now ▸ order.across i d small low e)⟩
  · have large := Nat.le_of_not_gt low
    have orig := s.legalLarge t ht large
    have src : board cut U V time big t d = big t d := by simp [board,low]
    refine ⟨src ▸ orig.1,?_⟩
    intro i lt
    change board cut U V time big t i ≠ board cut U V time big t d ∧ _
    rw [src]
    by_cases small : i.val < cut
    · by_cases moved : time i < t
      · simp only [board,small,if_true,moved]
        have no := fun e => (Nat.not_lt_of_ge (Nat.le_of_lt moved)) (s.settle t ht large i small e)
        exact ⟨fun e => no (.inl e),fun e => no (.inr e)⟩
      · simp only [board,small,if_true,moved,if_false]
        have no := fun e => moved (s.release t ht large i small e)
        exact ⟨fun e => no (.inl e),fun e => no (.inr e)⟩
    · simpa [board,small] using orig.2 i (Nat.le_of_not_gt small) lt

private theorem advance {T : Nat} {U V : Board n p} {time : Fin n → Nat}
    {big : Nat → Board n p} {event : Nat → Move n p}
    (s : Schedule cut T U V time big event) {t : Nat} (ht : t < T) :
    place (board cut U V time big t) (event t).1 (event t).2 = board cut U V time big (t+1) := by
  funext i
  by_cases low : i.val < cut
  · by_cases active : (event t).1 = i
    · have now := (s.atTime t ht i low).mp active
      have dst : (event t).2 = V i := active ▸ s.lands t ht (active.symm ▸ low)
      simp [place,board,low,active,now,dst]
    · have other : time i ≠ t := fun e => active ((s.atTime t ht i low).mpr e)
      have before : time i < t+1 ↔ time i < t := by omega
      simp [place,board,low,Ne.symm active,before]
  · have next := s.update t ht i (Nat.le_of_not_gt low)
    by_cases active : i = (event t).1
    · subst i; simpa [place,board,low] using next.symm
    · simpa [place,board,low,active] using next.symm

/-- A compatible ordering yields an actual legal path with exactly the
prescribed events. The start and finish specify every retained rank. -/
theorem realize {T : Nat} {U V : Board n p} {time : Fin n → Nat}
    {big : Nat → Board n p} {event : Nat → Move n p}
    (order : Order cut U V time) (s : Schedule cut T U V time big event) :
    let start : Board n p := fun i => if i.val < cut then U i else big 0 i
    let finish : Board n p := fun i => if i.val < cut then V i else big T i
    let moves := (List.range T).map event
    LegalPath start moves ∧ run start moves = finish ∧ moves.length = T := by
  have replayPrefix (v : Nat) (hv : v ≤ T) :
      LegalPath (board cut U V time big 0) ((List.range v).map event) ∧
      run (board cut U V time big 0) ((List.range v).map event) = board cut U V time big v := by
    induction v with
    | zero => exact ⟨trivial,rfl⟩
    | succ v ih =>
      obtain ⟨legal,last⟩ := ih (by omega)
      have ht : v < T := by omega
      rw [List.range_succ,List.map_append]
      simp only [List.map_cons,List.map_nil,legalPath_append,run_append,last]
      exact ⟨⟨legal,step order s ht,trivial⟩,advance s ht⟩
  have first : board cut U V time big 0 = fun i => if i.val < cut then U i else big 0 i := by
    funext i; simp [board]
  have last : board cut U V time big T = fun i => if i.val < cut then V i else big T i := by
    funext i; by_cases low : i.val < cut
    · simp [board,low,s.occurs i low]
    · simp [board,low]
  obtain ⟨legal,finish⟩ := replayPrefix T (Nat.le_refl _)
  rw [first] at legal finish
  exact ⟨legal,finish.trans last,by simp⟩

end Hanoi.DirectSchedule

namespace Hanoi

variable {p j k : Nat}

/-- Both endpoints of a large move avoid every peg occupied by a
stationary smaller disk. Larger disks already underneath may stay. -/
def ClearsPark (park : Board j p) (c : Board k p) (m : Move k p) : Prop :=
  ∀ i, park i ≠ c m.1 ∧ park i ≠ m.2

theorem replay_below_fixed (park : Board j p) (big : Board k p) (xs : List (Move k p))
    (legal : LegalPath big xs) (free : EveryStep (ClearsPark park) big xs) :
    Reach (joinRanks park big) (joinRanks park (run big xs)) xs.length := by
  induction xs generalizing big with
  | nil => exact Reach.refl _
  | cons m xs ih =>
    obtain ⟨d,dst⟩ := m
    let lifted : Fin (j+k) := ⟨j+d.val,by omega⟩
    have high : ¬j+d.val < j := by omega
    have sub : j+d.val-j = d.val := by omega
    have src : joinRanks park big lifted = big d := by simp [joinRanks,lifted,high,sub]
    have step : Legal (joinRanks park big) (lifted,dst) := by
      refine ⟨src ▸ legal.1.1,?_⟩
      intro i lt
      change i.val < j+d.val at lt
      change joinRanks park big i ≠ joinRanks park big lifted ∧ joinRanks park big i ≠ dst
      rw [src]
      by_cases low : i.val < j
      · simpa [joinRanks,low] using free.1 ⟨i.val,low⟩
      · let a : Fin k := ⟨i.val-j,by omega⟩
        have less : a < d := by change i.val-j < d.val; omega
        simpa [joinRanks,low,a] using legal.1.2 a less
    have update : place (joinRanks park big) lifted dst = joinRanks park (place big d dst) := by
      funext i
      by_cases low : i.val < j
      · have ne : i ≠ lifted := by intro e; have := congrArg Fin.val e; dsimp [lifted] at this; omega
        simp [place,joinRanks,low,ne]
      · by_cases eq : i = lifted
        · subst i; simp [place,joinRanks,lifted,high,sub,Fin.ext_iff]
        · have different : i.val-j ≠ d.val := by intro h; apply eq; apply Fin.ext; change i.val=j+d.val; omega
          simp [place,joinRanks,low,eq,Fin.ext_iff,different,lifted,show i.val ≠ j+d.val by omega]
    obtain ⟨ys,ly,ey,len⟩ := ih (place big d dst) legal.2 free.2
    rw [← update] at ly ey
    exact ⟨(lifted,dst)::ys,⟨step,ly⟩,ey,Nat.succ_le_succ len⟩

/-- Insert an arbitrary number of new smallest disks. They stay on a
set of untouched pegs through the first part of the large path, then
gather above a peg that has finished all its large moves. -/
theorem evacuation_reflected_parking {A X V : Fin p} (good : V ≠ A ∧ V ≠ X)
    (park : Board j p) (off : ∀ i, park i ≠ A ∧ park i ≠ V)
    {price : Nat} (prepare : Reach (fun _ => A) park price)
    (pre post : List (Move k p)) (legal : LegalPath (fun _ => A) (pre++post))
    (before : EveryStep (ClearsPark park) (fun _ => A) pre)
    (after : EveryStep (ClearsPark (j := j) (fun _ => V)) (run (fun _ => A) pre) post)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) (pre++post))) :
    evacuationDistance (j+k) A X ≤ pre.length + post.length + 2*price := by
  obtain ⟨lp,ls⟩ := (legalPath_append ..).mp legal
  have first := prepare.above_fixed (k := k) (fun _ => A)
  have follow := replay_below_fixed park (fun _ => A) pre lp before
  have shift := (prepare.reflect_to off).above_fixed (run (fun _ => A) pre)
  have close := replay_below_fixed (j := j) (fun _ => V) _ post ls after
  obtain ⟨ms,lm,em,len⟩ := ((first.trans follow).trans shift).trans close
  have start : joinRanks (j := j) (k := k) (fun _ => A) (fun _ => A) = fun _ => A := by
    funext i; simp [joinRanks]
  rw [start] at lm em
  have ev : EvacuationLength (j+k) A X ms.length := by
    refine ⟨ms,lm,?_,rfl⟩
    rw [em]; intro i
    unfold joinRanks; split
    · exact good
    · rw [run_append] at ends; exact ends _
  have lower := (evacuationDistance_spec ev).2
  omega

end Hanoi
