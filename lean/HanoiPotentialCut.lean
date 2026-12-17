import HanoiIntervalChain

/-! Static prices for an interval. We store upper bounds on the replay
gains rather than construct a maximizing replay. A nonempty middle is
exactly the run of letters covered from both sides. An empty middle
specifies one admissible gap. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness.Potential
open Essential Gates Prepared
variable {p t : Nat} {x y z i j : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u g h c d : Int} {k : Nat}

/-- Every required peg has appeared. Both tests include the cut letter. -/
def Covered (S L R : Mask p) (P : Request p) (M : Mask p) (Q : Request p) : Prop :=
  ¬ Pin S L (P++[M]) ∧ ¬ Pin S R (M::Q)

def Center (S L R : Mask p) (A B C : Request p) : Prop :=
  ∀ P M Q, B = P++M::Q → Covered S L R (A++P) M (Q++C)

/-- Minimize the width of a certificate, leaving its price unchanged.
This minimization is local. It does not depend on a disk or its walk. -/
theorem focus (z : Zone t S L R W u) :
    ∃ A B C, W = A++B++C ∧ Pin S L A ∧ Pin S R C ∧
      Window t L R A B C u ∧ Center S L R A B C := by
  let ok (n : Nat) := ∃ A B C, W = A++B++C ∧ Pin S L A ∧ Pin S R C ∧
      Window t L R A B C u ∧ B.length = n
  have ex : ∃ n, ok n := by
    obtain ⟨A,B,C,e,l,r,f⟩ := z
    exact ⟨_,A,B,C,e,l,r,f,rfl⟩
  obtain ⟨_,⟨A,B,C,e,l,r,f,rfl⟩,best⟩ := least_witness ex
  refine ⟨A,B,C,e,l,r,f,?_⟩
  intro P M Q eq
  subst B
  constructor
  · intro pin
    have w : Window t L R (A++P++[M]) Q C u := by
      rw [List.append_assoc A]
      apply Window.trim
      simpa [List.append_assoc] using f
    have := best Q.length ⟨_,_,_,by simpa [List.append_assoc] using e,pin,r,w,rfl⟩
    simp only [List.length_append,List.length_cons] at this
    omega
  · intro pin
    have w : Window t L R A P (M::(Q++C)) u := by
      have w' : Window t R L (C.reverse++(Q.reverse++[M])) P.reverse A.reverse u := by
        apply Window.trim
        simpa [List.append_assoc] using f.rev
      simpa [List.append_assoc] using w'.rev
    have := best P.length ⟨_,_,_,by simpa [List.append_assoc] using e,l,pin,w,rfl⟩
    simp only [List.length_append,List.length_cons] at this
    omega

/-- Prices at the letters alone suffice. Each adjacent gap drops one
copy of the cut letter. If there are no letters, the gap needs its own bill. -/
theorem price_window
    (moves : ∀ P M Q, B = P++M::Q → Bill t L R (A++P++[M]) (M::(Q++C)) u)
    (gap : B = [] → Bill t L R A C (u+1)) : Window t L R A B C u := by
  refine ⟨?_,moves⟩
  intro P Q eq
  subst B
  cases Q with
  | cons M Q =>
    obtain ⟨a,b,l,r,le⟩ := moves P M Q rfl
    exact ⟨a,b,weaken l (List.sublist_append_left ..),r,by omega⟩
  | nil =>
    rw [List.append_nil] at *
    cases e : P.reverse with
    | nil =>
      have h : P = [] := by simpa using congrArg List.reverse e
      subst P
      simpa using gap rfl
    | cons M Q =>
      have h : P = Q.reverse++[M] := by simpa using congrArg List.reverse e
      subst P
      obtain ⟨a,b,l,r,le⟩ := moves Q.reverse M [] rfl
      refine ⟨a,b,by simpa [List.append_assoc] using l,?_,by omega⟩
      exact weaken r (List.Sublist.reverse (List.sublist_cons_self _ _))

/-- A credited endpoint outside the preparation set must move by the
time all private pegs have appeared. -/
theorem paid (w : Walk x A X i) (sx : S x) (pay : Credit t L x g)
    (full : ¬Pin S L A) : Paid g A X := by
  rcases pay with eq|⟨no,_⟩
  · exact .inl eq
  right
  apply Nat.lt_of_not_ge
  intro le
  exact full ⟨x,sx,no,(w.fixed (Nat.le_antisymm w.size le)).2.2⟩

/-- Compare the old and new prices at the *same* letter. The new interval
may have lost all its covered letters. If the entire middle disappears,
the old letter is counted twice and the new gap gets precisely one slack. -/
theorem project_center (f : Window t L R A B C u) (mid : Center S L R A B C)
    (ne : B ≠ []) (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (sx : S x) (sy : S y) (lc : Credit t L x g) (rc : Credit t R y h) :
    Window t L R X Y Z (debit u g h (A++B++C) (X++Y++Z)) := by
  have back {a : Fin p} {T V : Request p} (w : Walk a T V y)
      (full : ¬Pin S R T) : Paid h T V := by
    have := paid w.rev sy rc (fun pin => full (by simpa using pin.rev))
    simpa [Paid] using this
  apply price_window
  · intro P M Q eq
    subst Y
    obtain ⟨a,U,V,rfl,left,off,right⟩ := m.kept
    have one : Walk a [M] [M] a := .see off (.nil _)
    have wl := (l.append left).append one
    have wr : Walk a (M::(V++C)) (M::(Q++Z)) y := .see off (right.append r)
    have cover := mid U M V rfl
    apply (f.atMove U M V rfl).delete wl wr lc rc (paid wl sx lc cover.1) (back wr cover.2)
    simp only [debit,List.length_append,List.length_cons,List.length_nil]
    omega
  · intro eq
    subst Y
    cases m with
    | nil => exact False.elim (ne rfl)
    | @go _ z _ T _ diff rest =>
      have wl : Walk x (A++[]++[ends i z]) X z := by
        simpa using l.append (Walk.go diff (.nil z))
      have wr : Walk i (ends i z::(T++C)) Z y := .go diff (rest.append r)
      have cover := mid [] _ T rfl
      apply (f.atMove [] _ T rfl).delete wl wr lc rc (paid wl sx lc cover.1) (back wr cover.2)
      simp only [debit,List.length_append,List.length_cons,List.length_nil]
      omega

end Hanoi.Replay.AllPegWitness.Potential
end
