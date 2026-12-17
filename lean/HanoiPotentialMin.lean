import HanoiPotentialCut

/-! Minimize the correction of a closed chain, then its rank. The rank
is used only to select a partition of the original word. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness.Potential
open Essential Gates Prepared
variable {p t : Nat} {x y z i j : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u g h c d : Int} {k : Nat}

/-- A block pays for its outgoing interface even for a nonempty word. -/
theorem block_floor (b : Bag t L R S W u) : link t R ≤ costOf t S u := by
  obtain ⟨A,B,C,_,_,⟨x,s,no,_⟩,win⟩ := b.zone
  obtain ⟨_,_,l,r,ineq⟩ := win.gap [] B rfl
  have lb := limit_nil l
  have rb := limit_nil r
  have sz := num_sub s
  have sm := part_size (S:=minus S x) (D:=R)
    (fun y hy => ⟨b.right _ hy,fun eq => no (eq ▸ hy)⟩)
  have m := mono_cap (t+1) sm
  unfold costOf link low
  rw [← sz,rise]
  by_cases pos : num (minus S x) = 0
  · rw [pos,one]
    rw [pos] at m
    have := b.tiny (by omega)
    omega
  · omega

theorem chain_floor (net : Chain t L R W k c) : link t R ≤ c := by
  induction net with
  | single b => exact block_floor b
  | glue _ _ l r => omega

/-- One admissible correction for this word, with no prescribed rank. -/
def Price (t : Nat) (W : Request p) (a : Nat) :=
  ∃ k, Chain t blank blank W k (a : Int)

/-- Total extension to words with no certificate. Under the previous
supporting line, every word on a nonempty board has a certificate. -/
def correction (t : Nat) (W : Request p) : Nat :=
  if h : ∃ a, Price t W a then (least_witness h).choose else 0

/-- Φ takes only the exponent and the current word as inputs. -/
def phi (t : Nat) (W : Request p) : Int := (W.length : Int) + correction t W

theorem phi_nonneg (t : Nat) (W : Request p) : 0 ≤ phi t W := by
  unfold phi
  omega

theorem spec (ex : ∃ a, Price t W a) :
    Price t W (correction t W) ∧ ∀ a, Price t W a → correction t W ≤ a := by
  rw [correction,dif_pos ex]
  exact (least_witness ex).choose_spec

theorem admissible (net : Chain t blank blank W k c) : Price t W c.toNat := by
  have h := chain_floor net
  rw [link_blank] at h
  exact ⟨k,by rwa [Int.toNat_of_nonneg h]⟩

theorem minimal (net : Chain t blank blank W k c) : (correction t W : Int) ≤ c := by
  have h := chain_floor net
  rw [link_blank] at h
  have a := admissible net
  have := (spec ⟨_,a⟩).2 _ a
  omega

/-- A block missing a peg throughout can replace its support by a
smaller nonempty board. Full interfaces are absorbed by their neighbors. -/
theorem shrink (old : Old t p) (l : Part L E) (r : Part R E) (inside : Within E W)
    (nz : 0 < num E) (lt : rankOf E < k) (le : link t E ≤ c) :
    Reduce t L R W k c := by
  intro P Q a b s d pre post
  rcases full_or_pin l with eq|left
  · subst L
    rcases pre with net|⟨_,eq,_⟩
    · exact ⟨_,_,post.before (net.extendR r inside),by omega,by omega⟩
    · rw [eq,num_blank] at nz; omega
  rcases full_or_pin r with eq|right
  · subst R
    rcases post with net|⟨eq,_⟩
    · have rest := (net.turn.extendR l (P:=W.reverse) (by simpa [Within] using inside)).turn
      have rest' : Chain t L blank (W++Q) b d := by simpa using rest
      exact ⟨_,_,by rw [List.append_assoc]; exact pre.join rest',by omega,by omega⟩
    · rw [eq,num_blank] at nz; omega
  obtain ⟨x,sx,off,free⟩ := left
  have lo := limit_here old sx l inside
  have hi := limit_here old sx r (W:=W.reverse) (by simpa [Within] using inside)
  have bag : Bag t L R E W (low t E+low t E) := by
    refine ⟨l,r,inside,Zone.start ⟨x,sx,off,free⟩ right ⟨_,_,lo,hi,?_⟩,?_⟩
    · unfold low; omega
    · intro _; unfold low; omega
  exact ⟨_,_,post.before (pre.join (.single bag)),by omega,by unfold costOf; omega⟩

/-- A gap omitting distinct pegs splits by the Pascal identity. When
they coincide, simply forget that peg. -/
theorem gap_reduces (old : Old t p) (bag : Bag t L R S (A++C) u)
    (big : num S ≠ 1) (left : Pin S L A) (right : Pin S R C)
    (bill : Bill t L R A C (u+1)) :
    Reduce t L R (A++C) (rankOf S) (costOf t S u) := by
  obtain ⟨x,sx,nl,fa⟩ := left
  obtain ⟨y,sy,nr,fc⟩ := right
  by_cases same : x=y
  · subst y
    have sz := num_sub sx
    have nz : 0 < num (minus S x) := by omega
    refine shrink old (E:=minus S x) (fun i h => ⟨bag.left _ h,fun e => nl (e ▸ h)⟩)
      (fun i h => ⟨bag.right _ h,fun e => nr (e ▸ h)⟩) ?_ nz ?_ ?_
    · intro M mem i hi
      exact ⟨bag.inside _ mem _ hi,fun e => (fa.append fc) _ mem (e ▸ hi)⟩
    · unfold rankOf
      rw [← sz,Nat.pow_succ]
      have := Nat.pow_pos (show 0 < 3 by decide) (n:=num (minus S x))
      omega
    · obtain ⟨a,b,l,r,h⟩ := bill
      have := limit_nil l
      have := limit_nil r
      unfold costOf link low
      rw [← sz,rise]
      omega
  · exact Divide.reduce ⟨x,y,A,C,rfl,sx,nl,sy,nr,same,fa,fc,bill⟩ bag old

/-- In a minimal partition a nontrivial block has a covered letter. -/
def Regular (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop :=
  num S = 1 ∨ ∃ A B C, W = A++B++C ∧ Pin S L A ∧ Pin S R C ∧
    Window t L R A B C u ∧ Center S L R A B C ∧ B ≠ []

inductive Solid (t : Nat) : Mask p → Mask p → Request p → Nat → Int → Prop
  | single {L R S W u} (b : Bag t L R S W u) (reg : Regular t L R S W u) :
      Solid t L R W (rankOf S) (costOf t S u)
  | glue {L D R A B i j c d} (l : Solid t L D A i c) (r : Solid t D R B j d) :
      Solid t L R (A++B) (i+j) (c+d-link t D)

theorem Solid.forget (net : Solid t L R W k c) : Chain t L R W k c := by
  induction net with
  | single b _ => exact .single b
  | glue _ _ l r => exact .glue l r

theorem normalize (old : Old t p) (net : Chain t L R W k c) :
    Solid t L R W k c ∨ Reduce t L R W k c := by
  induction net with
  | @single L R S W u bag =>
    by_cases tiny : num S = 1
    · exact .inl (.single bag (.inl tiny))
    obtain ⟨A,B,C,rfl,l,r,f,mid⟩ := focus bag.zone
    by_cases empty : B = []
    · subst B
      rw [List.append_nil] at bag ⊢
      exact .inr (gap_reduces old bag tiny l r (by simpa using f.gap [] [] rfl))
    exact .inl (.single bag (.inr ⟨_,_,_,rfl,l,r,f,mid,empty⟩))
  | glue l r ihl ihr =>
    rcases ihl with a|cut
    · rcases ihr with b|cut
      · exact .inl (.glue a b)
      · exact .inr (cut.right l)
    · exact .inr (cut.left r)

/-- Minimize the rank only among minimizers of the price. -/
theorem optimum (old : Old t p) (ex : ∃ a, Price t W a) :
    ∃ k, Solid t blank blank W k (correction t W) := by
  obtain ⟨k,net,rank⟩ := least_witness (spec ex).1
  rcases normalize old net with good|cut
  · exact ⟨k,good⟩
  have emp : Side t (blank (p:=p)) blank [] 0 0 := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨j,b,smaller,lt,le⟩ : ∃ j b, Chain t blank blank W j b ∧
      j < k ∧ b ≤ (correction t W : Int) := by simpa using cut emp emp
  have eq := Int.le_antisymm le (minimal smaller)
  subst b
  exact False.elim ((Nat.not_le_of_lt lt) (rank _ smaller))

/-- Stationary stretches transport a membership test all the way to
the next moving block. There is no numerical boundary potential. -/
theorem Solid.carry (net : Solid t L R W k c) (free : Free x W) : L x ↔ R x := by
  induction net with
  | @single L R S W u b reg =>
    rcases reg with tiny|⟨A,B,C,rfl,_,_,_,mid,ne⟩
    · obtain ⟨_,_,_,_,⟨a,sa,la,_⟩,⟨d,sd,rd,_⟩,_⟩ := b.zone
      have uniq (z : Fin p) (sz : S z) (sx : S x) : x = z := by
        apply Classical.byContradiction
        intro diff
        have mem : minus S z x := ⟨sx,diff⟩
        have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
        have := num_sub sz
        omega
      constructor
      · intro h; exact False.elim (la (uniq a sa (b.left _ h) ▸ h))
      · intro h; exact False.elim (rd (uniq d sd (b.right _ h) ▸ h))
    · cases B with
      | nil => contradiction
      | cons M Q =>
        have hit := mid [] M Q rfl
        constructor
        · intro h
          apply Classical.byContradiction
          intro no
          exact hit.2 ⟨x,b.left _ h,no,fun m hm => free _ (by
            simp only [List.append_assoc,List.cons_append]
            exact List.mem_append_right _ hm)⟩
        · intro h
          apply Classical.byContradiction
          intro no
          exact hit.1 ⟨x,b.right _ h,no,fun m hm => free _ (by
            simp only [List.append_nil,List.mem_append,List.mem_singleton] at hm
            simp only [List.mem_append,List.mem_cons]
            rcases hm with a|a
            · exact .inl (.inl a)
            · exact .inl (.inr (.inl a)))⟩
  | glue _ _ l r =>
    exact (l (fun m hm => free _ (List.mem_append_left _ hm))).trans
      (r (fun m hm => free _ (List.mem_append_right _ hm)))

end Hanoi.Replay.AllPegWitness.Potential
end
