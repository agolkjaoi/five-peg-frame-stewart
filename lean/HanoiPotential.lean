import HanoiPotentialMin

/-! Static potential proof of the dyadic step. The only two payments
are at the first and last active blocks, possibly the same block. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness.Potential
open Essential Gates Prepared
variable {p t : Nat} {x y z i j : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u g h c d : Int} {k : Nat}

theorem project_block (bag : Bag t L R S W u) (reg : Regular t L R S W u)
    (w : Walk x W U y) (act : U.length < W.length)
    (lc : Credit t L x g) (rc : Credit t R y h) :
    Bag t L R S U (debit u g h W U) := by
  have big := w.two_pegs act bag.inside
  have sx := w.source act bag.inside
  have sy := w.rev.source (S:=S) (by simpa using act) (by simpa [Within] using bag.inside)
  refine ⟨bag.left,bag.right,fun M mem => bag.inside M (w.sub.subset mem),?_,by omega⟩
  rcases reg with tiny|⟨A,B,C,rfl,left,right,f,mid,ne⟩
  · omega
  obtain ⟨j,P,Z,rfl,ab,r⟩ := w.cut
  obtain ⟨i,X,Y,rfl,l,m⟩ := ab.cut
  exact ⟨X,Y,Z,rfl,left.shrink l.sub,right.shrink r.sub,
    project_center f mid ne l m r sx sy lc rc⟩

theorem carry_credit (test : L x ↔ R x) (pay : Credit t L x g) : Credit t R x g := by
  simpa only [Credit,← test] using pay

/-- Charge g on the first active interval and h on the last. If an
entire side of a join is idle, its interface test can be carried across.
The output is an ordinary partition. It need not be optimal or regular. -/
theorem Solid.project (net : Solid t L R W k c) (w : Walk x W U y)
    (act : U.length < W.length) (lc : Credit t L x g) (rc : Credit t R y h) :
    ∃ d, Chain t L R U k d ∧ (U.length : Int)+d+g+h ≤ W.length+c := by
  induction net generalizing x y U g h with
  | single bag reg =>
    exact ⟨_,.single (project_block bag reg w act lc rc),by unfold costOf debit; omega⟩
  | @glue L D R A B a b c d left right ihl ihr =>
    obtain ⟨z,X,Y,rfl,l,r⟩ := w.cut
    simp only [List.length_append] at act
    by_cases moveL : X.length < A.length
    · by_cases moveR : Y.length < B.length
      · obtain ⟨_,nl,pl⟩ := ihl l moveL lc (h:=0) (.inl rfl)
        obtain ⟨_,nr,pr⟩ := ihr r moveR (g:=0) (.inl rfl) rc
        exact ⟨_,nl.glue nr,by simp only [List.length_append]; omega⟩
      · obtain ⟨rfl,rfl,free⟩ := r.fixed (by have := r.size; omega)
        obtain ⟨_,nl,pl⟩ := ihl l moveL lc (carry_credit (right.carry free).symm rc)
        exact ⟨_,nl.glue right.forget,by simp only [List.length_append]; omega⟩
    · obtain ⟨rfl,rfl,free⟩ := l.fixed (by have := l.size; omega)
      obtain ⟨_,nr,pr⟩ := ihr r (by omega) (carry_credit (left.carry free) lc) rc
      exact ⟨_,left.forget.glue nr,by simp only [List.length_append]; omega⟩

theorem first_chain (old : Old t p) (x : Fin p) (W : Request p) :
    Chain t blank blank W (rankOf (whole (p:=p))) (cap (t+1) p) := by
  let S : Mask p := whole
  have f : Pin S blank [] := ⟨x,trivial,fun h => h,by simp [Free]⟩
  have introL (A : Request p) : Limit t blank A (low t S) :=
    limit_here old (x:=x) (S:=S) trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have bag : Bag t blank blank S W (low t S + low t S) := by
    refine ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ _ => trivial,
      Zone.start f f ⟨_,_,introL _,introL _,by omega⟩,?_⟩
    intro _
    have : 0 ≤ low t S := Int.ofNat_nonneg _
    omega
  have eq : costOf t S (low t S+low t S) = cap (t+1) p := by
    unfold costOf link
    rw [show num S = p from num_whole]
    omega
  rw [← eq]
  exact .single bag

theorem phi_upper (old : Old t p) (x : Fin p) (W : Request p) :
    phi t W ≤ (W.length : Int) + cap (t+1) p :=
  Int.add_le_add_left (minimal (first_chain old x W)) _

/-- Delete all moves of one moving smallest disk. Only the partition
of W is optimized before the deletion. -/
theorem phi_drop (old : Old t p) (w : Walk x W U y) (act : U.length < W.length) :
    phi t U + 2 * unitCredit t ≤ phi t W := by
  obtain ⟨_,net⟩ := optimum old ⟨_,admissible (first_chain old x W)⟩
  have free (a : Fin p) : Credit t blank a (unitCredit t) := .inr ⟨fun h => h,rfl⟩
  obtain ⟨_,next,le⟩ := net.project w act (free x) (free y)
  have := minimal next
  unfold phi
  omega

theorem peel {n length : Nat} (emit : Emits (1+n) [] W length) :
    ∃ x y U, Walk x W U y ∧ U.length < W.length ∧ Emits n [] U U.length := by
  obtain ⟨c,zs,rd,all,_⟩ := emit
  rw [← stack_lower_upper (r:=1) (m:=n) c] at rd
  obtain ⟨xs,ys,U,l,r,⟨_,hit,hit'⟩,_⟩ := Gates.splitAt rd
  have seen : Visits xs 0 := (hit 0).mp (all _)
  obtain ⟨_,mem,_⟩ := seen
  have pos := List.length_pos_of_mem mem
  refine ⟨_,_,_,Walk.of_reads l,?_,_,ys,r,fun i => (hit' i).mp (all _),?_⟩
  · have := l.length; omega
  · simpa using r.length.symm

/-- Now the induction is on disk count alone. -/
theorem phi_lower (old : Old t p) (n : Nat) (emit : Emits n [] W W.length) :
    2 * unitCredit t * n ≤ phi t W := by
  induction n generalizing W with
  | zero => simpa using phi_nonneg t W
  | succ n ih =>
    rw [Nat.add_comm n 1] at emit
    obtain ⟨_,_,U,w,act,tail⟩ := peel emit
    have := ih tail
    have := phi_drop old w act
    rw [Int.ofNat_succ,Int.mul_add,Int.mul_one]
    omega

/-- An independent proof of the dyadic supporting line. -/
theorem upgrade : Upgrade := by
  intro t ih p n c xs leg all
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨W,rd⟩ := (no_requests c xs).mpr leg
    have len : W.length = xs.length := by simpa using rd.length
    have old : Old t p := fun a _ => ih a
    have paid := Int.le_trans (phi_lower old (n+1) ⟨c,xs,rd,all,len.symm⟩)
      (phi_upper old (c 0) W)
    rw [len] at paid
    rw [Nat.pow_succ,Nat.mul_comm _ 2]
    have eq : 2*unitCredit t*((n+1 : Nat) : Int) =
        ((2*2^t*(n+1) : Nat) : Int) := by simp [unitCredit]
    rw [eq] at paid
    omega

end Hanoi.Replay.AllPegWitness.Potential
end
