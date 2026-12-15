import HanoiReplayCornerBridge

/-! Preserve the actual opening through the cut. The upper words agree
for every threshold, including a threshold chosen after the cut. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n z p t : Nat} {b c d : Board n p} {xs ys us vs : List (Move n p)}

structure Reversed (b : Board n p) (xs : List (Move n p)) (c : Board n p)
    (ys : List (Move n p)) : Prop where
  forward : LegalPath b xs
  back : LegalPath c ys
  last : run b xs = c
  first : run c ys = b
  letters : word c ys = (word b xs).reverse
  seen : ∀ i, Visits ys i ↔ Visits xs i
  upper : ∀ r, high r c ys = (high r b xs).reverse

theorem Reversed.symm (h : Reversed b xs c ys) : Reversed c ys b xs := by
  refine ⟨h.back,h.forward,h.first,h.last,by simp [h.letters],fun i => (h.seen i).symm,?_⟩
  intro r
  simp [h.upper]

theorem Reversed.length (h : Reversed b xs c ys) : ys.length = xs.length := by
  simpa using congrArg List.length h.letters

theorem Reversed.join (h : Reversed b xs c ys) (k : Reversed c us d vs) :
    Reversed b (xs++us) d (vs++ys) := by
  refine ⟨(legalPath_append ..).mpr ⟨h.forward, by rw [h.last]; exact k.forward⟩,
    (legalPath_append ..).mpr ⟨k.back,by rw [k.first]; exact h.back⟩,?_,?_,?_,?_,?_⟩
  · rw [run_append,h.last,k.last]
  · rw [run_append,k.first,h.first]
  · rw [word_append,word_append,k.first,h.last,List.reverse_append,h.letters,k.letters]
  · intro i
    rw [visits_append,visits_append,h.seen,k.seen,or_comm]
  · intro r
    rw [high_append,high_append,k.first,h.last,List.reverse_append,h.upper,k.upper]

theorem reverse_exact (l : LegalPath b xs) : ∃ ys, Reversed b xs (run b xs) ys := by
  induction xs generalizing b with
  | nil => exact ⟨[],trivial,trivial,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,k⟩ := ih l.2
    obtain ⟨leg,undo⟩ := undo b a l.1
    have h : Reversed b [a] (place b a.1 a.2) [(a.1,b a.1)] := by
      refine ⟨⟨l.1,trivial⟩,⟨leg,trivial⟩,rfl,undo,?_,fun _ => by simp [Visits],?_⟩
      · simp [word,place,edge_symm (b a.1) a.2]
      · intro r
        by_cases low : a.1.val < r <;> simp [high,low,place,edge_symm (b a.1) a.2]
    exact ⟨_,h.join k⟩

theorem Triangle.outside {S : List (Fin 4)} (s : Triangle S) : ∃ P, P ∉ S := by
  apply Classical.byContradiction
  intro fail
  have l := Grosu.distinct_count [0,1,2,3] S (by decide)
    (fun i _ => Classical.byContradiction (fun no => fail ⟨i,no⟩))
  rw [s.size] at l
  exact (by decide : ¬ [0,1,2,3].length ≤ 3) l


/-- A cut in the remainder of a prescribed initial segment. The left
arm in the forward orientation still starts with that exact segment. -/
structure Reserved (b : Board n p) (xs ys : List (Move n p)) where
  fork : Fork n (word b xs ++ word (run b xs) ys)
  middle : List (Move n p)
  exactLeft : Reversed b (xs++middle) fork.u fork.xs
  suffix : word fork.v fork.ys <:+ word (run b xs) ys

theorem Reserved.cost (h : Reserved b xs ys) :
    (xs++h.middle).length + h.fork.ys.length ≤ xs.length + ys.length + 1 := by
  have l := h.fork.len
  rwa [List.length_append,length_word,length_word,h.exactLeft.length] at l

theorem reserve {P : Fin p} (hp : 2 ≤ p) (l : LegalPath b (xs++ys))
    (all : ∀ i, Visits (xs++ys) i) (away : Avoids P (word b xs)) :
    Nonempty (Reserved b xs ys) := by
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp l
  obtain ⟨bs,h⟩ := reverse_exact lx
  obtain ⟨vs,k⟩ := reverse_exact ly
  have rev := h.join k
  let L : EndBlock n p := ⟨run b xs,bs⟩
  have mark : L.Marks _ (vs++bs) := ⟨vs,rfl,k.first⟩
  have eq := rev.letters
  rw [word_append b xs ys] at eq
  obtain ⟨f,small,pre,split,cut⟩ := fork_reserved hp rev.back
    (fun i => (rev.seen i).mpr (all i)) eq away mark
    (show bs.length ≤ (word b xs).length by simp [h.length])
  have left := f.left
  change f.xs = pre ++ bs at split
  change run f.u pre = run b xs at cut
  rw [split] at left
  obtain ⟨us,m⟩ := reverse_exact ((legalPath_append ..).mp left).1
  rw [cut] at m
  exact ⟨⟨f,us,by rw [split]; exact h.join m.symm,
    suffix_trim f.suf (by rwa [length_word])⟩⟩

theorem Opening.reserve {S : List (Fin 4)} {A : Fin 4} {w : Board n 4} {D : Board z 4}
    {F : Fin z → Fin n} {a : Move n 4} {ms rs : List (Move n 4)}
    (h : Opening S A D F w a ms) (l : LegalPath w ((a::ms)++rs))
    (all : ∀ i, Visits ((a::ms)++rs) i) : Nonempty (Reserved w (a::ms) rs) := by
  obtain ⟨P,miss⟩ := h.tri.outside
  exact Switch.reserve (by decide) l all (h.inside P miss)

end Hanoi.Replay.Switch
