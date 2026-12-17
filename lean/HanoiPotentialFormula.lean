import HanoiPotential

/-! Correspondence with the explicit max-over-moves / min-over-gaps
definition. This module is a check on the definition of Φ. Its lemmas
are not needed to prove the dyadic step. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness.Potential
open Essential Gates Prepared
variable {p t : Nat} {x y z i j : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u g h c d : Int} {k : Nat}

/-- No covered letter can lie outside the pinned ends of any certificate. -/
theorem locate (l : Pin S L A) (r : Pin S R C) (eq : A++B++C = P++M::Q)
    (hit : Covered S L R P M Q) :
    ∃ X Y, B = X++M::Y ∧ P = A++X ∧ Q = Y++C := by
  rw [List.append_assoc] at eq
  have pre : ∃ X, P = A++X ∧ B++C = X++M::Q := by
    rcases List.append_eq_append_iff.mp eq with yes|⟨X,e,h⟩
    · exact yes
    cases X with
    | nil => exact ⟨[],by simpa using e.symm,h.symm⟩
    | cons m X =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      exact False.elim (hit.1 (l.shrink (by rw [e]; simp)))
  obtain ⟨X,rfl,f⟩ := pre
  rcases List.append_eq_append_iff.mp f with ⟨Y,_,h⟩|⟨Y,e,h⟩
  · exact False.elim (hit.2 (r.shrink (by rw [h]; exact List.sublist_append_right ..)))
  cases Y with
  | nil => exact False.elim (hit.2 (by rw [h]; exact r))
  | cons m Y =>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨X,Y,e,rfl,h⟩

def Hit (S L R : Mask p) (W : Request p) :=
  ∃ P M Q, W = P++M::Q ∧ Covered S L R P M Q

/-- For a covered cut, bound *every* sum of the two replay gains by u.
If there is no covered cut, it suffices to find *one* eligible gap
with sum at most u+1. Lengths are added just once in phi. -/
def Rated (t : Nat) (S L R : Mask p) (W : Request p) (u : Int) :=
  (∀ P M Q, W = P++M::Q → Covered S L R P M Q → Bill t L R (P++[M]) (M::Q) u) ∧
  (¬Hit S L R W → ∃ A C, W = A++C ∧ Pin S L A ∧ Pin S R C ∧ Bill t L R A C (u+1))

theorem zone_iff_rated (old : Old t p) (left : Part L S) (right : Part R S)
    (inside : Within S W) (l0 : Pin S L []) (r0 : Pin S R []) :
    Zone t S L R W u ↔ Rated t S L R W u := by
  constructor
  · intro z
    obtain ⟨A,B,C,rfl,l,r,f,mid⟩ := focus z
    constructor
    · intro P M Q eq hit
      obtain ⟨X,Y,e,rfl,rfl⟩ := locate l r eq hit
      exact f.atMove X M Y e
    · intro no
      cases B with
      | nil => exact ⟨A,C,by simp,l,r,by simpa using f.gap [] [] rfl⟩
      | cons M B =>
        exact False.elim (no ⟨_,M,_,by simp [List.append_assoc],mid [] M B rfl⟩)
  · rintro ⟨moves,gaps⟩
    by_cases yes : Hit S L R W
    · obtain ⟨P,M,Q,eq,hit⟩ := yes
      obtain ⟨x,sx,nx,fr⟩ := l0
      have lo := limit_here old sx left inside
      have hi := limit_here old sx right (W:=W.reverse) (by simpa [Within] using inside)
      have z := Zone.start ⟨x,sx,nx,fr⟩ r0 (W:=W) (t:=t)
        (u:=low t S+low t S) ⟨_,_,lo,hi,Int.le_refl _⟩
      obtain ⟨A,B,C,rfl,l,r,_,mid⟩ := focus z
      obtain ⟨X,Y,e,_,_⟩ := locate l r eq hit
      refine ⟨A,B,C,rfl,l,r,price_window ?_ ?_⟩
      · intro U m V h
        exact moves _ m _ (by simp [h,List.append_assoc]) (mid U m V h)
      · intro empty; simp [empty] at e
    · obtain ⟨A,C,rfl,l,r,bill⟩ := gaps yes
      exact ⟨A,[],C,by simp,l,r,Window.empty bill⟩

/-- Exactly the two ordinary cases of the hand formula, with the
one-peg exception. A bill is an upper bound. Minimization removes slack. -/
theorem proper_price (old : Old t p) (left : Part L S) (right : Part R S)
    (inside : Within S W) (l0 : Pin S L []) (r0 : Pin S R []) :
    Bag t L R S W u ↔
      if num S = 1 then 0 ≤ u else Rated t S L R W u := by
  split
  · rename_i single
    constructor
    · intro b; exact b.tiny single
    · intro le
      obtain ⟨x,sx,nx,fr⟩ := l0
      have lo := limit_here old sx left inside
      have hi := limit_here old sx right (W:=W.reverse) (by simpa [Within] using inside)
      refine ⟨left,right,inside,Zone.start ⟨x,sx,nx,fr⟩ r0 ⟨_,_,lo,hi,?_⟩,fun _ => le⟩
      rw [single,one]
      omega
  · rename_i big
    rw [← zone_iff_rated old left right inside l0 r0]
    exact ⟨fun b => b.zone,fun z => ⟨left,right,inside,z,fun e => False.elim (big e)⟩⟩

/-- The change of variables for an ordinary block. A move appears
in both sides, a gap in neither. -/
theorem constants (n t : Nat) (u : Int) :
    (cap (t+1) (n+2) : Int) - 2*cap t (n+2) + u =
      (cap (t+1) (n+1) : Int) + n + (u+1) := by
  rw [show n+2 = n+1+1 from rfl,rise]
  omega

/-- Layout also permits the full-interface exceptions of the hand
definition. The closed minimum below is unchanged by allowing them. -/
inductive Layout (t : Nat) : Mask p → Mask p → Request p → Nat → Int → Prop
  | ordinary {L R S W u} (b : Bag t L R S W u) :
      Layout t L R W (rankOf S) (costOf t S u)
  | full {L R S W} (nz : ∃ x, S x) (l : Part L S) (r : Part R S) (ins : Within S W)
      (edge : L=S ∨ R=S) : Layout t L R W (rankOf S) (link t S)
  | glue {L D R A B i j c d} (l : Layout t L D A i c) (r : Layout t D R B j d) :
      Layout t L R (A++B) (i+j) (c+d-link t D)

theorem as_layout (net : Chain t L R W k c) : Layout t L R W k c := by
  induction net with
  | single b => exact .ordinary b
  | glue _ _ l r => exact .glue l r

theorem Layout.flat (old : Old t p) (nz : ∃ x, S x) (l : Part L S) (r : Part R S)
    (ins : Within S W) : Layout t L R W (rankOf S) (link t S) := by
  rcases full_or_pin l with a|a
  · exact .full nz l r ins (.inl a)
  rcases full_or_pin r with b|b
  · exact .full nz l r ins (.inr b)
  obtain ⟨x,sx⟩ := nz
  have lo := limit_here old sx l ins
  have hi := limit_here old sx r (W:=W.reverse) (by simpa [Within] using ins)
  have bag : Bag t L R S W (low t S+low t S) :=
    ⟨l,r,ins,Zone.start a b ⟨_,_,lo,hi,Int.le_refl _⟩,by unfold low; omega⟩
  rw [show link t S = costOf t S (low t S+low t S) by unfold costOf; omega]
  exact .ordinary bag

theorem Layout.turn (net : Layout t L R W k c) : Layout t R L W.reverse k c := by
  induction net with
  | ordinary b => exact .ordinary b.turn
  | full nz l r ins edge => exact .full nz r l (by simpa [Within] using ins) edge.symm
  | @glue _ _ _ _ _ i j a b _ _ l r =>
    rw [List.reverse_append,Nat.add_comm i j,Int.add_comm a b]
    exact .glue r l

theorem Layout.extend (net : Layout t L R W k c) (old : Old t p)
    (sub : Part E R) (prep : Within R P) : Layout t L E (W++P) k c := by
  induction net with
  | ordinary b => exact .ordinary (b.extendR sub prep)
  | full nz l r ins _ =>
    apply Layout.flat old nz l (fun i h => r i (sub i h))
    intro M m x h
    rcases List.mem_append.mp m with a|a
    · exact ins _ a _ h
    · exact r _ (prep _ a _ h)
  | glue l _ _ ih =>
    rw [List.append_assoc]
    exact .glue l (ih sub prep)

/-- A missing neighbor is possible only at a free end. -/
private def Outside (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) :=
  Layout t L R W k c ∨ (L=blank ∧ R=blank ∧ W=[] ∧ k=0 ∧ c=0)

private theorem before {a : Nat} (pre : Outside t L D A a c) (net : Layout t D R B k d) :
    Layout t L R (A++B) (a+k) (c+d-link t D) := by
  rcases pre with s|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact s.glue net
  · simpa using net

private theorem after {b : Nat} (net : Layout t L D A k c) (post : Outside t D R B b d) :
    Layout t L R (A++B) (k+b) (c+d-link t D) := by
  rcases post with s|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact net.glue s
  · simpa using net

/-- Any full interface in a closed layout can be absorbed on the
corresponding side, strictly lowering rank at exactly the same price. -/
private theorem clean (old : Old t p) (net : Layout t L R W k c) :
    Chain t L R W k c ∨
    ∀ {P Q a b s d}, Outside t blank L P a s → Outside t R blank Q b d →
      ∃ j, j < a+k+b ∧ Layout t blank blank (P++W++Q) j (s+c+d-link t L-link t R) := by
  induction net with
  | ordinary bag => exact .inl (.single bag)
  | @full L R S W nz l r ins edge =>
    right
    intro P Q a b s d pre post
    have pos : 0 < rankOf S := Nat.pow_pos (by decide)
    rcases edge with eq|eq
    · subst L
      rcases pre with left|⟨_,eq,_⟩
      · exact ⟨a+b,by omega,by
          rw [show s+link t S+d-link t S-link t R = s+d-link t R by omega]
          exact after (left.extend old r ins) post⟩
      · obtain ⟨x,sx⟩ := nz
        rw [eq] at sx
        exact False.elim sx
    · subst R
      rcases post with right|⟨eq,_⟩
      · have rest : Layout t L blank (W++Q) b d := by
          simpa using (right.turn.extend old l (P:=W.reverse) (by simpa [Within] using ins)).turn
        exact ⟨a+b,by omega,by
          rw [show s+link t S+d-link t L-link t S = s+d-link t L by omega,List.append_assoc]
          exact before pre rest⟩
      · obtain ⟨x,sx⟩ := nz
        rw [eq] at sx
        exact False.elim sx
  | @glue L D R A B i j c e left right ihl ihr =>
    rcases ihl with cl|shortcut
    · rcases ihr with cr|shortcut
      · exact .inl (cl.glue cr)
      · right
        intro P Q a b s d pre post
        obtain ⟨k,lt,new⟩ := shortcut (.inl (before pre left)) post
        refine ⟨k,by omega,?_⟩
        rw [show s+(c+e-link t D)+d-link t L-link t R =
          s+c-link t L+e+d-link t D-link t R by omega]
        simpa [List.append_assoc] using new
    · right
      intro P Q a b s d pre post
      obtain ⟨k,lt,new⟩ := shortcut pre (.inl (after right post))
      refine ⟨k,by omega,?_⟩
      rw [show s+(c+e-link t D)+d-link t L-link t R =
        s+c+(e+d-link t R)-link t L-link t D by omega]
      simpa [List.append_assoc] using new

theorem proper_layout (old : Old t p) (net : Layout t blank blank W k c) :
    ∃ j, Chain t blank blank W j c := by
  obtain ⟨j,opt,best⟩ := least_witness (A:=fun a => Layout t blank blank W a c) ⟨k,net⟩
  rcases clean old opt with chain|shorter
  · exact ⟨j,chain⟩
  have empty : Outside t (blank (p:=p)) blank [] 0 0 := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨i,lt,next⟩ : ∃ i, i < j ∧ Layout t blank blank W i c := by
    simpa using shorter empty empty
  exact False.elim ((Nat.not_le_of_lt lt) (best i next))

/-- The same Φ is the attained minimum over *all* layouts, including
empty intervals, one-peg boards and full left or right interfaces. -/
theorem phi_formula (old : Old t p) (x : Fin p) (W : Request p) :
    (∃ k c, Layout t blank blank W k c ∧ phi t W = (W.length : Int)+c) ∧
    (∀ k c, Layout t blank blank W k c → phi t W ≤ (W.length : Int)+c) := by
  obtain ⟨k,q⟩ := (spec ⟨_,admissible (first_chain old x W)⟩).1
  refine ⟨⟨k,_,as_layout q,rfl⟩,?_⟩
  intro j c net
  obtain ⟨_,real⟩ := proper_layout old net
  exact Int.add_le_add_left (minimal real) _

/-- The numerical prepared replay gain and P_D(W) of the short proof. -/
def gain (t : Nat) (D : Mask p) (W : Request p) : Nat :=
  if ex : ∃ a : Nat, Limit t D W (a : Int) then (least_witness ex).choose else 0

def replayValue (t : Nat) (D : Mask p) (W : Request p) : Int :=
  (W.length : Int) + gain t D W

theorem gain_spec (old : Old t p) (x : Fin p) (D : Mask p) (W : Request p) :
    Limit t D W (gain t D W) ∧ ∀ b : Int, Limit t D W b → (gain t D W : Int) ≤ b := by
  have ex : ∃ a : Nat, Limit t D W (a : Int) :=
    ⟨_,limit_here old (x:=x) (S:=whole) trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)⟩
  rw [gain,dif_pos ex]
  obtain ⟨lim,best⟩ := (least_witness ex).choose_spec
  refine ⟨lim,?_⟩
  intro b capB
  have := best b.toNat (by rwa [Int.toNat_of_nonneg (limit_nil capB)])
  have := limit_nil capB
  omega

/-- The least bound is attained by a legal replay, preparation included. -/
theorem gain_attained (old : Old t p) (x : Fin p) (D : Mask p) (W : Request p) :
    ∃ A U n l, Within D A ∧ U.Sublist (A++W) ∧ Emits n [] U l ∧
      (gain t D W : Int) = ((2^t*n : Nat) : Int) - l := by
  obtain ⟨lim,best⟩ := gain_spec old x D W
  apply Classical.byContradiction
  intro no
  have smaller : Limit t D W ((gain t D W : Int)-1) := by
    intro A ok U sub n l path
    have h := lim A ok U sub n l path
    have ne : (gain t D W : Int) ≠ ((2^t*n : Nat) : Int) - l :=
      fun e => no ⟨A,U,n,l,ok,sub,path,e⟩
    omega
  have := best _ smaller
  omega

theorem bill_iff (old : Old t p) (x : Fin p) :
    Bill t L R A C u ↔ replayValue t L A + replayValue t R C.reverse ≤
      (A.length : Int) + C.length + u := by
  obtain ⟨lo,lb⟩ := gain_spec old x L A
  obtain ⟨hi,rb⟩ := gain_spec old x R C.reverse
  simp only [replayValue,List.length_reverse]
  constructor
  · rintro ⟨a,b,l,r,le⟩
    have := lb _ l
    have := rb _ r
    omega
  · intro le; exact ⟨_,_,lo,hi,by omega⟩

/-- C ≤ b in the two ordinary cases, written in terms of P_D.
Here n = s-2. The same constant applies to a move and to a gap. -/
def LocalBound (t n : Nat) (S L R : Mask p) (W : Request p) (b : Int) :=
  (∀ P M Q, W = P++M::Q → Covered S L R P M Q →
    (cap (t+1) (n+1) : Int) + n +
      (replayValue t L (P++[M]) + replayValue t R (M::Q).reverse) ≤ b) ∧
  (¬Hit S L R W → ∃ A C, W = A++C ∧ Pin S L A ∧ Pin S R C ∧
    (cap (t+1) (n+1) : Int) + n + (replayValue t L A + replayValue t R C.reverse) ≤ b)

theorem block_formula {n : Nat} (old : Old t p) (size : num S = n+2)
    (left : Part L S) (right : Part R S) (inside : Within S W)
    (l0 : Pin S L []) (r0 : Pin S R []) :
    Bag t L R S W u ↔ LocalBound t n S L R W ((W.length : Int) + costOf t S u) := by
  have ex : ∃ x, S x := by obtain ⟨x,sx,_⟩ := l0; exact ⟨x,sx⟩
  obtain ⟨x,_⟩ := ex
  rw [proper_price old left right inside l0 r0,if_neg (by omega)]
  unfold LocalBound Rated costOf link low
  rw [size,constants]
  simp only [bill_iff old x]
  constructor
  · rintro ⟨moves,gaps⟩
    constructor
    · intro P M Q e hit
      have := moves P M Q e hit
      simp only [e,List.length_append,List.length_cons,List.length_nil] at this ⊢
      omega
    · intro no
      obtain ⟨A,C,e,l,r,b⟩ := gaps no
      exact ⟨A,C,e,l,r,by rw [e,List.length_append]; omega⟩
  · rintro ⟨moves,gaps⟩
    constructor
    · intro P M Q e hit
      have := moves P M Q e hit
      simp only [e,List.length_append,List.length_cons,List.length_nil] at this ⊢
      omega
    · intro no
      obtain ⟨A,C,e,l,r,b⟩ := gaps no
      rw [e,List.length_append] at b
      exact ⟨A,C,e,l,r,by omega⟩

end Hanoi.Replay.AllPegWitness.Potential
end
