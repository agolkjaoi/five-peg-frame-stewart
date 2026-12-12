import HanoiOutsideIntervals

/-! Preparing prescribed peg arrangements, including targets on the source. -/
namespace Hanoi.CornerPreparation

/-- One peg outside the source and the image of the selected ranks. -/
theorem unused {p k : Nat} (room : k+1 < p) (A : Fin p) (v : Board k p) :
    ∃ R, A ≠ R ∧ ∀ i, v i ≠ R := by
  classical
  let occupied := A :: (List.finRange k).map v
  by_cases missing : ∃ R : Fin p, R ∉ occupied
  · obtain ⟨R,out⟩ := missing
    refine ⟨R,fun e => out (e ▸ List.mem_cons_self),?_⟩
    intro i e
    exact out (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,EvacuationCredits.fin_mem i,e⟩))
  · have bound := Grosu.distinct_count (List.finRange p) occupied
        ((Grosu.ranks_sorted p).imp Fin.ne_of_lt) (fun d _ =>
          Classical.byContradiction (fun no => missing ⟨d,no⟩))
    simp [occupied] at bound
    omega

private theorem one (p : Nat) : CornerUpper 1 p 1 := by
  intro A c
  by_cases done : A=c 0
  · have eq : (fun _ : Fin 1 => A)=c := by
      funext i; rw [Subsingleton.elim i 0]; exact done
    rw [eq]; exact (Reach.refl c).weaken (by decide)
  · refine ⟨[(0,c 0)],⟨⟨done,fun i h => False.elim (Nat.not_lt_zero _ h)⟩,trivial⟩,?_,Nat.le_refl 1⟩
    funext i; rw [Subsingleton.elim i 0]; simp [run,place]

/-- Fewer disks than pegs admit arbitrary target arrangements at the
linear tower cost. The parked disk occupies a peg outside the larger targets. -/
theorem linear (j p : Nat) (room : j < p) : CornerUpper j p (2*j-1) := by
  induction j generalizing p with
  | zero =>
    intro A c
    have eq : (fun _ : Fin 0 => A)=c := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl c
  | succ n ih =>
    cases n with
    | zero => exact one p
    | succ n =>
      cases p with
      | zero => omega
      | succ p =>
        have prep := prepare_split (j := 1) (fun a b => one (p+1) a (fun _ => b))
          (ih p (by omega)) (one (p+1)) (unused (by omega))
        rw [show 1+(n+1)=n+2 by omega,
            show 1+(2*(n+1)-1)+1=2*(n+2)-1 by omega] at prep
        exact prep

/-- The next range follows by parking all but p-2 larger disks.
The bound holds for every target, not only a tower. -/
theorem second_range (j p : Nat) (pegs : 3 ≤ p) (lo : p ≤ j) (hi : j ≤ 2*p-3) :
    CornerUpper j p (4*j-2*p+1) := by
  cases p with
  | zero => omega
  | succ p =>
    let k := p-1
    let t := j-k
    have tk : t+k=j := by dsimp [t,k]; omega
    have sml := linear t (p+1) (by dsimp [t,k]; omega)
    have lrg := linear k p (by dsimp [k]; omega)
    have prep := prepare_split (fun a b => sml a (fun _ => b)) lrg sml
      (unused (by dsimp [k]; omega))
    rw [tk] at prep
    have cost : 2*t-1+(2*k-1)+(2*t-1) = 4*j-2*(p+1)+1 := by dsimp [t,k]; omega
    rwa [cost] at prep

end Hanoi.CornerPreparation
