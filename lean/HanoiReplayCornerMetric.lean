import HanoiReplayMount

/-! The exact distance from an arbitrary three-peg board to a corner.
All disks may be named in any ambient peg type. -/
namespace Hanoi.Replay.Switch
open Essential General.Virtual

variable {p n r m : Nat} {S : List (Fin p)} {A B C D : Fin p}
  {c : Board n p} {xs : List (Move n p)}

structure Triangle (S : List (Fin p)) : Prop where
  nd : S.Nodup
  size : S.length = 3

def Resident (S : List (Fin p)) (c : Board n p) := ∀ i, c i ∈ S

/-- Only used with two distinct members of a three-element set. -/
noncomputable def third (S : List (Fin p)) (A B : Fin p) : Fin p := by
  classical
  exact if h : ∃ C ∈ S, A ≠ C ∧ B ≠ C then h.choose else A

theorem Triangle.other (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ne : A ≠ B) :
    third S A B ∈ S ∧ A ≠ third S A B ∧ B ≠ third S A B := by
  have ex := spare s.nd s.size a b ne
  rw [third,dif_pos ex]
  exact ex.choose_spec

theorem Triangle.unique (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ne : A ≠ B)
    (d : D ∈ S) (ad : A ≠ D) (bd : B ≠ D) : third S A B = D := by
  obtain ⟨u,au,bu⟩ := s.other a b ne
  have m : B ∈ S.erase A := s.nd.mem_erase_iff.mpr ⟨ne.symm,b⟩
  have len : ((S.erase A).erase B).length = 1 := by
    rw [List.length_erase_of_mem m,List.length_erase_of_mem a,s.size]
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp len
  have id {y} (h : y ∈ S) (ay : A ≠ y) (by' : B ≠ y) : y = x := by
    have hit := (s.nd.erase _).mem_erase_iff.mpr
      ⟨by'.symm,s.nd.mem_erase_iff.mpr ⟨ay.symm,h⟩⟩
    rwa [e,List.mem_singleton] at hit
  exact (id u au bu).trans (id d ad bd).symm

def above (c : Board (n+1) p) : Board n p := fun i => c i.castSucc

theorem base_above (c : Board (n+1) p) :
    withBase (above c) (c (Fin.last n)) = c := by
  funext i
  induction i using Fin.lastCases <;> simp [above,withBase]

theorem Resident.above {c : Board (n+1) p} (h : Resident S c) : Resident S (Switch.above c) :=
  fun _ => h _

noncomputable def cornerDist (S : List (Fin p)) : {n : Nat} → Board n p → Fin p → Nat
  | 0, _, _ => 0
  | n+1, c, A =>
    if A = c (Fin.last n) then cornerDist S (above c) A
    else cornerDist S (above c) (third S A (c (Fin.last n))) + 2^n

theorem dist_base (S : List (Fin p)) (c : Board n p) (A B : Fin p) :
    cornerDist S (withBase c B) A =
      if A = B then cornerDist S c A else cornerDist S c (third S A B) + 2^n := by
  have top : above (withBase c B) = c := by funext i; simp [above,withBase]
  rw [cornerDist,top]
  simp [withBase]

theorem dist_self (S : List (Fin p)) (A : Fin p) (n : Nat) :
    cornerDist S (fun _ : Fin n => A) A = 0 := by
  induction n with
  | zero => rw [cornerDist]
  | succ n ih => rw [← base_same n A,dist_base,if_pos rfl,ih]

theorem Triangle.dist_other (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (n : Nat) : cornerDist S (fun _ : Fin n => B) A + 1 = 2^n := by
  induction n generalizing A with
  | zero => rw [cornerDist]
  | succ n ih =>
    obtain ⟨u,_,bu⟩ := s.other a b ab
    have e := ih u bu.symm
    rw [← base_same n B,dist_base,if_neg ab,Nat.pow_succ]
    omega

theorem dist_bound (S : List (Fin p)) (c : Board n p) (A : Fin p) :
    cornerDist S c A + 1 ≤ 2^n := by
  induction n generalizing A with
  | zero => rw [cornerDist]; exact Nat.le_refl _
  | succ n ih =>
    rw [cornerDist,Nat.pow_succ]
    split
    · have := ih (above c) A; omega
    · have := ih (above c) (third S A (c (Fin.last n))); omega

theorem Triangle.land (s : Triangle S) (resident : Resident S c) (a : A ∈ S) :
    ∃ xs, Land S c A xs ∧ xs.length = cornerDist S c A := by
  induction n generalizing A with
  | zero => exact ⟨[],⟨trivial,by funext i; exact Fin.elim0 i,
      fun _ _ => by simp [word,Avoids]⟩,by rw [cornerDist]; rfl⟩
  | succ n ih =>
    let B := c (Fin.last n)
    have b : B ∈ S := resident _
    have eq : c = withBase (above c) B := (base_above c).symm
    rw [eq,dist_base]
    by_cases ab : A = B
    · rw [if_pos ab,← ab]
      obtain ⟨us,u,len⟩ := ih resident.above a
      obtain ⟨leg,last,w,_⟩ := liftPath A u.legal
      exact ⟨_,⟨leg,by rw [last,u.last,base_same],by rw [w]; exact u.inside⟩,
        by rw [liftMoves,List.length_map,len]⟩
    rw [if_neg ab]
    obtain ⟨x,ax,bx⟩ := s.other a b ab
    obtain ⟨us,u,len⟩ := ih resident.above x
    obtain ⟨vs,v,cost⟩ := full_three s.nd s.size x a ax.symm n
    refine ⟨_,u.extend b a bx (Ne.symm ab) ax.symm v,?_⟩
    simp only [bottom,liftMoves,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

theorem Triangle.base_change (s : Triangle S) (a : A ∈ S) (b : B ∈ S)
    (d : D ∈ S) (bd : B ≠ D) (resident : Resident S c)
    (free : ∀ i, c i ≠ B ∧ c i ≠ D) :
    cornerDist S (withBase c B) A + (if A = B then 1 else 0) =
    cornerDist S (withBase c D) A + (if A = D then 1 else 0) := by
  have e : c = fun _ => third S B D := by
    funext i
    exact (s.unique b d bd (resident i) (free i).1.symm (free i).2.symm).symm
  obtain ⟨x,bx,dx⟩ := s.other b d bd
  rw [dist_base,dist_base,e]
  by_cases ab : A = B
  · subst A
    simp only [ite_true,if_neg bd,dist_self]
    have := s.dist_other b x bx n
    omega
  by_cases ad : A = D
  · subst A
    simp only [if_neg ab,ite_true,s.unique d b bd.symm x dx bx,dist_self]
    have := s.dist_other d x dx n
    omega
  have eq := s.unique b d bd a (Ne.symm ab) (Ne.symm ad)
  simp only [if_neg ab,if_neg ad,eq,s.unique a b ab d ad bd,s.unique a d ad b ab bd.symm]
  have h := s.dist_other b a (Ne.symm ab) n
  have j := s.dist_other d a (Ne.symm ad) n
  omega

theorem Triangle.base_step (s : Triangle S) (a : A ∈ S)
    (b : B ∈ S) (d : D ∈ S) (bd : B ≠ D) (r : Resident S c)
    (free : ∀ i, c i ≠ B ∧ c i ≠ D) :
    cornerDist S (withBase c B) A ≤ cornerDist S (withBase c D) A + 1 := by
  have := s.base_change a b d bd r free
  split at this <;> split at this <;> omega

theorem Triangle.step (s : Triangle S) (a : A ∈ S) (r : Resident S c)
    (i : Fin n) (d : D ∈ S) (leg : Legal c (i,D)) :
    cornerDist S c A ≤ cornerDist S (place c i D) A + 1 := by
  induction n generalizing A with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      have low (j : Fin n) : above c j ≠ c (Fin.last n) ∧ above c j ≠ D :=
        leg.2 j.castSucc (Fin.castSucc_lt_last j)
      have eq : place c (Fin.last n) D = withBase (above c) D := by
        funext j
        induction j using Fin.lastCases with
        | last => simp [place,withBase]
        | cast j => simp [place,withBase,above,Fin.ne_of_lt (Fin.castSucc_lt_last j)]
      have h := s.base_step a (r _) d leg.1 r.above low
      rw [eq]
      simpa only [base_above] using h
    | cast i =>
      have e : above (place c i.castSucc D) = place (above c) i D := by
        funext j; simp [place,above,Fin.castSucc_inj]
      have u : place c i.castSucc D (Fin.last n) = c (Fin.last n) := by
        simp [place,Fin.ne_of_gt (Fin.castSucc_lt_last i)]
      have small : Legal (above c) (i,D) :=
        ⟨leg.1,fun j lt => leg.2 j.castSucc lt⟩
      rw [cornerDist,cornerDist,e,u]
      split
      · exact ih a r.above i small
      · rename_i ne
        have := ih (s.other a (r _) ne).1 r.above i small
        omega

theorem Inside.dest {a : Move n p} (inside : Inside S (word c (a::xs))) : a.2 ∈ S :=
  Classical.byContradiction (fun no => (inside _ no).step.1.2 rfl)

theorem Triangle.distance (s : Triangle S) (r : Resident S c) (a : A ∈ S)
    (l : LegalPath c xs) (inside : Inside S (word c xs)) :
    cornerDist S c A ≤ cornerDist S (run c xs) A + xs.length := by
  induction xs generalizing c with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    have d := Inside.dest inside
    have h := s.step a r _ d l.1
    have rest := ih (c := place c m.1 m.2) (by
      intro i
      by_cases e : i = m.1
      · simpa [place,e] using d
      simpa [place,e] using r i) l.2 (fun _ no => (inside _ no).step.2)
    rw [run,List.length_cons]
    omega

theorem Triangle.shortest (s : Triangle S) (r : Resident S c) (a : A ∈ S)
    (l : Land S c A xs) : cornerDist S c A ≤ xs.length := by
  have h := s.distance r a l.legal l.inside
  rwa [l.last,dist_self,Nat.zero_add] at h

theorem Triangle.apart (s : Triangle S) (r : Resident S c) (a : A ∈ S) (b : B ∈ S)
    (ab : A ≠ B) : 2^n ≤ cornerDist S c A + cornerDist S c B + 1 := by
  obtain ⟨us,l,len⟩ := s.land r b
  obtain ⟨vs,back,last,w,_⟩ := backwards _ _ l.legal
  have endR : Resident S (run c us) := by rw [l.last]; exact fun _ => b
  have dist := s.distance endR a back (by rw [w]; exact fun _ no => (l.inside _ no).reverse)
  have size := congrArg List.length w
  simp only [length_word,List.length_reverse,len] at size
  rw [last,l.last] at dist
  have := s.dist_other a b ab n
  omega

noncomputable def nearCost (S : List (Fin p)) (c : Board n p) (A : Fin p) : Nat := by
  classical
  exact if h : ∃ k, ∃ B ∈ S, A ≠ B ∧ cornerDist S c B = k then
    (least_witness h).choose else 0

noncomputable def saved (S : List (Fin p)) (c : Board n p) (A : Fin p) :=
  2^n - (nearCost S c A + 1)

noncomputable def excess (S : List (Fin p)) (c : Board n p) (A : Fin p) :=
  cornerDist S c A - saved S c A

theorem Triangle.near (s : Triangle S) (a : A ∈ S) (c : Board n p) :
    (∃ B ∈ S, A ≠ B ∧ cornerDist S c B = nearCost S c A) ∧
    ∀ B ∈ S, A ≠ B → nearCost S c A ≤ cornerDist S c B := by
  have ex : ∃ k, ∃ B ∈ S, A ≠ B ∧ cornerDist S c B = k := by
    have len : (S.erase A).length = 2 := by rw [List.length_erase_of_mem a,s.size]
    have nonempty : ∃ b, b ∈ S.erase A := by
      cases eq : S.erase A with
      | nil => rw [eq] at len; contradiction
      | cons b rest => exact ⟨b,List.mem_cons_self⟩
    obtain ⟨B,b⟩ := nonempty
    obtain ⟨ba,bs⟩ := s.nd.mem_erase_iff.mp b
    exact ⟨_,B,bs,ba.symm,rfl⟩
  rw [nearCost,dif_pos ex]
  obtain ⟨hit,lo⟩ := (least_witness ex).choose_spec
  exact ⟨hit,fun B b ab => lo _ ⟨B,b,ab,rfl⟩⟩

theorem Triangle.saved_eq (s : Triangle S) (a : A ∈ S) (c : Board n p) :
    saved S c A + nearCost S c A + 1 = 2^n := by
  obtain ⟨B,_,_,e⟩ := (s.near a c).1
  have := dist_bound S c B
  unfold saved; omega

theorem Triangle.excess_eq (s : Triangle S) (a : A ∈ S) (r : Resident S c) :
    excess S c A + saved S c A = cornerDist S c A := by
  obtain ⟨B,b,ab,e⟩ := (s.near a c).1
  have := s.apart r a b ab
  have := s.saved_eq a c
  unfold excess; omega

theorem Triangle.excess_cost (s : Triangle S) (a : A ∈ S) (r : Resident S c) :
    2^n + excess S c A = cornerDist S c A + nearCost S c A + 1 := by
  have := s.saved_eq a c
  have := s.excess_eq a r
  omega

theorem Triangle.near_bottom (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (c : Board n p) : nearCost S (withBase c B) A = cornerDist S c B := by
  obtain ⟨⟨X,_,_,e⟩,least⟩ := s.near a (withBase c B)
  have h := least B b ab
  rw [dist_base,if_pos rfl] at h
  rw [dist_base] at e
  split at e
  · rename_i eq; rw [eq] at e; exact e.symm
  have := dist_bound S c B
  omega

theorem Triangle.saved_half (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (c : Board n p) : 2^n ≤ saved S (withBase c B) A := by
  have h := s.saved_eq a (withBase c B)
  rw [s.near_bottom a b ab,Nat.pow_succ] at h
  have := dist_bound S c B
  omega

theorem Triangle.trim (s : Triangle S) (a : A ∈ S) (c : Board n p) :
    nearCost S (withBase c A) A = nearCost S c A + 2^n ∧
    saved S (withBase c A) A = saved S c A ∧
    excess S (withBase c A) A = excess S c A := by
  obtain ⟨⟨X,x,ax,left⟩,low⟩ := s.near a c
  obtain ⟨⟨Y,y,ay,right⟩,high⟩ := s.near a (withBase c A)
  obtain ⟨z,xz,az⟩ := s.other x a ax.symm
  have h := high _ z az
  rw [dist_base,if_neg az.symm,s.unique z a az.symm x xz.symm ax,left] at h
  obtain ⟨w,_,aw⟩ := s.other y a ay.symm
  have l := low _ w aw
  rw [dist_base,if_neg ay.symm] at right
  have j := s.saved_eq a c
  have k := s.saved_eq a (withBase c A)
  rw [Nat.pow_succ] at k
  unfold excess
  rw [dist_base,if_pos rfl]
  omega

theorem stack_withBase (lo : Board r p) (hi : Board m p) (B : Fin p) :
    stack lo (withBase hi B) = withBase (stack lo hi) B := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    change stack lo (withBase hi B) (Fin.natAdd r (Fin.last m)) = _
    rw [stack_right]; simp [withBase]
  | cast i =>
    simp only [withBase,Fin.lastCases_castSucc]
    induction i using Fin.addCases with
    | left j =>
      rw [show (j.castAdd m).castSucc = j.castAdd (m+1) from Fin.ext rfl,stack_left,stack_left]
    | right j =>
      rw [show (Fin.natAdd r j).castSucc = Fin.natAdd r j.castSucc from Fin.ext rfl,
        stack_right,stack_right]
      simp

/-- Removing the r smallest disks is exactly division of the distance
by 2^r with a remainder given by a corner of the smaller board. -/
theorem Triangle.dist_stack (s : Triangle S) (a : A ∈ S)
    (lo : Board r p) {hi : Board m p} (h : Resident S hi) :
    ∃ B ∈ S, cornerDist S (stack lo hi) A =
      2^r * cornerDist S hi A + cornerDist S lo B := by
  induction m generalizing A with
  | zero =>
    have e : stack lo hi = lo := by funext i; exact stack_left lo hi i
    refine ⟨A,a,?_⟩
    rw [e,cornerDist,Nat.mul_zero,Nat.zero_add]
  | succ m ih =>
    have eq := base_above hi
    generalize b : hi (Fin.last m) = B at eq
    have bs := h (Fin.last m)
    rw [b] at bs
    have step : stack lo hi = withBase (stack lo (above hi)) B :=
      (congrArg (stack lo) eq.symm).trans (stack_withBase ..)
    rw [step,dist_base,cornerDist,b]
    by_cases same : A = B
    · rw [if_pos same,if_pos same]
      exact ih a h.above
    rw [if_neg same,if_neg same]
    obtain ⟨Y,y,e⟩ := ih (s.other a bs same).1 h.above
    refine ⟨Y,y,?_⟩
    rw [e,Nat.mul_add,Nat.pow_add]; omega

theorem Triangle.scale (s : Triangle S) (a : A ∈ S)
    (lo : Board r p) {hi : Board m p} (h : Resident S hi) :
    2^r * saved S hi A ≤ saved S (stack lo hi) A := by
  obtain ⟨X,x,ax,eq⟩ := (s.near a hi).1
  have low := (s.near a (stack lo hi)).2 X x ax
  obtain ⟨B,_,e⟩ := s.dist_stack x lo h
  have bound := dist_bound S lo B
  have full := s.saved_eq a (stack lo hi)
  have upper := congrArg (fun k => 2^r*k) (s.saved_eq a hi)
  simp only [Nat.mul_add,Nat.mul_one] at upper
  rw [Nat.pow_add] at full
  rw [e,eq] at low
  omega

/-- The cost of passing through a prescribed board on the way from A
to either other corner includes the full excess. -/
theorem Triangle.through (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (r : Resident S c) {us : List (Move n p)} (l : Land S c A us) (v : Land S c B xs) :
    2^n + excess S c A ≤ us.length + xs.length + 1 := by
  have e := s.excess_cost a r
  have left := s.shortest r a l
  have right := s.shortest r b v
  have least := (s.near a c).2 _ b ab
  omega

end Hanoi.Replay.Switch
