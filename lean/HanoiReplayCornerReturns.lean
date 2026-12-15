import HanoiReplayCornerMetric
import HanoiReplayDetour

/-! Rank-destination pairs that are new during the forbidden prefix.
Counting them gives the strict slope-two line by the return bound. -/
namespace Hanoi.Replay.Switch
open Essential ShortTrips Detour General.Virtual

variable {p n z : Nat} {c : Board n p} {xs ys L : List (Move n p)} {i : Fin n}
  {S : List (Fin p)} {A B : Fin p}

/-- L is an upper bound on the new rank-destination pairs. It need
not be a path, and pairs may occur repeatedly in the actual path. -/
def Listed (c : Board n p) (xs L : List (Move n p)) :=
  ∀ a ∈ xs, a.2 ≠ c a.1 → a ∈ L

private theorem destination {i : Fin n} {X : Fin p} (h : AtPeg c xs i X)
    (ne : X ≠ c i) : (i,X) ∈ xs := by
  induction xs generalizing c with
  | nil =>
    have := h.start_of_idle (by simp [Visits])
    exact False.elim (ne this.symm)
  | cons m ms ih =>
    have visit := (atPeg_cons.mp h).resolve_left ne.symm
    by_cases e : (i,X) = m
    · exact List.mem_cons.mpr (.inl e)
    refine List.mem_cons_of_mem _ (ih visit ?_)
    intro eq
    by_cases u : i = m.1
    · exact e (Prod.ext u (by simpa [place,u] using eq))
    exact ne (by simpa [place,u] using eq)

private theorem itinerary_at_peg {X : Fin p} (leg : LegalPath c xs)
    (h : X ∈ itinerary i c xs) : AtPeg c xs i X := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  have within : j < (itinerary i c xs).length := by
    apply Nat.lt_of_not_ge
    intro le
    rw [List.getElem?_eq_none le] at hj
    contradiction
  rw [itinerary_length] at within
  have att : ∃ t, spent xs i t = j := by
    cases j with
    | zero => exact ⟨0,by simp [spent,movesOf]⟩
    | succ j =>
      obtain ⟨t,a,b,e,ev⟩ := event_at c xs leg i j (by omega)
      exact ⟨t+1,by rw [ev.cost,e]⟩
  obtain ⟨t,e⟩ := att
  have look : (itinerary i c xs)[spent xs i t]? = some (pos c xs t i) := at_time ..
  rw [e,hj] at look
  exact ⟨_,_,(List.take_append_drop t xs).symm,(Option.some.inj look).symm⟩

private theorem support_le (leg : LegalPath c xs) (h : Listed c xs L) (i : Fin n) :
    (support c xs i).length ≤ movesOf [i] L + 1 := by
  let ds := (L.filter fun a => decide (a.1 ∈ [i])).map Prod.snd
  have cover (X) (mem : X ∈ support c xs i) : X ∈ c i :: ds := by
    by_cases ne : X = c i
    · exact List.mem_cons.mpr (.inl ne)
    have v := itinerary_at_peg leg ((support_mem X).mp mem)
    have m := h (i,X) (destination v ne) ne
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i,X),List.mem_filter.mpr
      ⟨m,by simp⟩,rfl⟩)
  have nd : (support c xs i).Nodup := ((Grosu.ranks_sorted p).filter _).imp Fin.ne_of_lt
  have b := Grosu.distinct_count _ _ nd cover
  simpa only [ds,List.length_cons,List.length_map,movesOf,List.countP_eq_length_filter] using b

theorem Listed.returns (h : Listed c xs L) (leg : LegalPath c (xs++ys)) :
    xs.length ≤ L.length + total c (xs++ys) := by
  have bigger : Listed c (xs++ys) (L++ys) := by
    intro a ha ne
    exact List.mem_append.mpr ((List.mem_append.mp ha).imp (fun v => h a v ne) id)
  have cost (ds : List (Fin n)) (nd : ds.Nodup) :
      movesOf ds xs ≤ movesOf ds L + (ds.map (Detour.returns c (xs++ys))).sum := by
    induction ds with
    | nil => simp [movesOf]
    | cons i ds ih =>
      have tail := ih (List.nodup_cons.mp nd).2
      have size := support_le leg bigger i
      have e := itinerary_length i c (xs++ys)
      rw [movesOf_append] at size e
      rw [movesOf_cons xs _ _ nd,movesOf_cons L _ _ nd,List.map_cons,List.sum_cons]
      unfold Detour.returns at *
      omega
  have eq : movesOf (List.finRange n) xs = xs.length := by
    have all (a : Move n p) : a.1 ∈ List.finRange n :=
      List.mem_iff_get.mpr ⟨⟨a.1.val,by simp⟩,by simp⟩
    exact List.countP_eq_length.mpr (fun a _ => by simp [all a])
  have v := cost (List.finRange n) ((Grosu.ranks_sorted n).imp Fin.ne_of_lt)
  rw [eq] at v
  have len : movesOf (List.finRange n) L ≤ L.length := List.countP_le_length
  unfold total; omega

theorem Listed.slope_two {c : Board n 4} {xs ys L : List (Move n 4)}
    (h : Listed c xs L) (leg : LegalPath c (xs++ys)) (all : ∀ j, Visits (xs++ys) j) :
    2*n ≤ ys.length + L.length + 6 := by
  have a := h.returns leg
  have b := return_bound 3 c (xs++ys) leg all
  rw [List.length_append,show IntervalBound.tri 3 = 6 by decide] at b
  omega

def Packed (c : Board n p) (xs : List (Move n p)) (A : Fin p) (L : List (Move n p)) :=
  ∀ i D, c i = D ∨ (i,D) ∈ xs → D ≠ A → (i,D) ∈ L

theorem mem_lift {b : Fin (n+1)} {Y : Fin p} (v : (b,Y) ∈ liftMoves xs) :
    ∃ j : Fin n, b = j.castSucc ∧ (j,Y) ∈ xs := by
  obtain ⟨⟨j,X⟩,mem,e⟩ := List.mem_map.mp v
  simp only [Prod.mk.injEq] at e
  exact ⟨j,e.1.symm,e.2 ▸ mem⟩

theorem lift_mem {Y : Fin p} (v : (i,Y) ∈ xs) : (i.castSucc,Y) ∈ liftMoves xs :=
  List.mem_map.mpr ⟨_,v,rfl⟩

def ToBase {n : Nat} (us : List (Move (n+1) p)) (A : Fin p) :=
  ∀ D, (Fin.last n,D) ∈ us → D = A

theorem lift_to_base (xs : List (Move n p)) (A : Fin p) : ToBase (liftMoves xs) A := by
  intro D v
  obtain ⟨j,e,_⟩ := mem_lift v
  exact False.elim ((Fin.ne_of_gt (Fin.castSucc_lt_last j)) e)

theorem bottom_to_base (xs ys : List (Move n p)) (A : Fin p) :
    ToBase (bottom xs A ++ liftMoves ys) A := by
  intro D v
  rcases List.mem_append.mp v with v|v
  · rcases List.mem_append.mp v with v|v
    · exact lift_to_base xs A D v
    simpa using v
  exact lift_to_base ys A D v

theorem Triangle.land_last (s : Triangle S) {d : Board (n+1) p}
    (resident : Resident S d) (a : A ∈ S) :
    ∃ us, Land S d A us ∧ us.length = cornerDist S d A ∧ ToBase us A := by
  let B := d (Fin.last n)
  have b : B ∈ S := resident _
  have eq : d = withBase (above d) B := (base_above d).symm
  rw [eq,dist_base]
  by_cases ab : A = B
  · rw [if_pos ab,← ab]
    obtain ⟨us,u,len⟩ := s.land resident.above a
    obtain ⟨leg,last,w,_⟩ := liftPath A u.legal
    exact ⟨_,⟨leg,by rw [last,u.last,base_same],by rw [w]; exact u.inside⟩,
      by rw [liftMoves,List.length_map,len],lift_to_base us A⟩
  rw [if_neg ab]
  obtain ⟨x,ax,bx⟩ := s.other a b ab
  obtain ⟨us,u,len⟩ := s.land resident.above x
  obtain ⟨vs,v,cost⟩ := full_three s.nd s.size x a ax.symm n
  refine ⟨_,u.extend b a bx (Ne.symm ab) ax.symm v,?_,bottom_to_base us vs A⟩
  simp only [bottom,liftMoves,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

def pairs (n : Nat) (T : List (Fin p)) : List (Move n p) :=
  (List.finRange n).flatMap fun i => T.map (fun D => (i,D))

theorem pairs_mem {T : List (Fin p)} {D : Fin p} (i : Fin n) (d : D ∈ T) :
    (i,D) ∈ pairs n T :=
  List.mem_flatMap.mpr ⟨i,List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩,
    List.mem_map.mpr ⟨D,d,rfl⟩⟩

@[simp] theorem pairs_size (n : Nat) (T : List (Fin p)) : (pairs n T).length = n * T.length := by
  have aux (ds : List (Fin n)) :
      (ds.flatMap fun i => T.map (fun D => (i,D))).length = ds.length*T.length := by
    induction ds with
    | nil => simp
    | cons i ds ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      omega
  simpa [pairs] using aux (List.finRange n)

private theorem destination_in {D : Fin p} (h : Inside S (word c xs)) (m : (i,D) ∈ xs) :
    D ∈ S := Classical.byContradiction (fun no => (h _ no).dests _ m rfl)

private theorem linear_pow (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    rw [Nat.pow_succ]; omega

private theorem second_saved (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    (d : Board (n+1) p) (same : d (Fin.last n) = B) :
    2*(n+1)+1 ≤ saved S (withBase d B) A := by
  have eq := s.saved_eq a (withBase d B)
  rw [s.near_bottom a b ab,Nat.pow_succ,Nat.pow_succ] at eq
  have top := dist_bound S (above d) B
  rw [cornerDist,if_pos same.symm] at eq
  have ge := linear_pow n
  have := Nat.two_pow_pos n
  omega

private theorem add_base_cover {u v T : List (Move n p)}
    (h : ∀ i D, c i = D ∨ (i,D) ∈ u ∨ (i,D) ∈ v → D ≠ A → (i,D) ∈ T) :
    Packed (withBase c B) (bottom u A ++ liftMoves v) A
      ((Fin.last n,B)::liftMoves T) := by
  intro i D hit ne
  rcases hit with init|hit
  · induction i using Fin.lastCases with
    | last =>
      have e : B = D := by simpa [withBase] using init
      exact List.mem_cons.mpr (.inl (by rw [e]))
    | cast i =>
      have e : c i = D := by simpa [withBase] using init
      exact List.mem_cons_of_mem _ (lift_mem (h i D (.inl e) ne))
  rcases List.mem_append.mp hit with hit|hit
  · rcases List.mem_append.mp hit with hit|hit
    · obtain ⟨j,rfl,v⟩ := mem_lift hit
      exact List.mem_cons_of_mem _ (lift_mem (h j D (.inr (.inl v)) ne))
    exact False.elim (ne (congrArg Prod.snd (List.mem_singleton.mp hit)))
  obtain ⟨j,rfl,v⟩ := mem_lift hit
  exact List.mem_cons_of_mem _ (lift_mem (h j D (.inr (.inr v)) ne))

private theorem top_cover (s : Triangle S) (a : A ∈ S) (b : B ∈ S) (ab : A ≠ B)
    {d : Board (n+1) p} (r : Resident S d) {u v : List (Move (n+1) p)}
    (left : Land S d (third S A B) u) (first : ToBase u (third S A B))
    (right : Land S (fun _ : Fin (n+1) => third S A B) A v) (last : ToBase v A) :
    ∃ T : List (Move (n+1) p), T.length + 1 ≤ saved S (withBase d B) A ∧
      ∀ i D, d i = D ∨ (i,D) ∈ u ∨ (i,D) ∈ v → D ≠ A → (i,D) ∈ T := by
  have any (i : Fin (n+1)) (D : Fin p)
      (seen : d i = D ∨ (i,D) ∈ u ∨ (i,D) ∈ v) (da : D ≠ A) : D ∈ S.erase A := by
    apply s.nd.mem_erase_iff.mpr
    refine ⟨da,?_⟩
    rcases seen with e|e|e
    · exact e ▸ r i
    · exact destination_in left.inside e
    · exact destination_in right.inside e
  have sz : (S.erase A).length = 2 := by rw [List.length_erase_of_mem a,s.size]
  by_cases same : d (Fin.last n) = B
  · refine ⟨pairs (n+1) (S.erase A),?_,fun i D hit da => pairs_mem _ (any i D hit da)⟩
    rw [pairs_size,sz,Nat.mul_comm]
    exact second_saved s a b ab d same
  refine ⟨(Fin.last n,third S A B)::liftMoves (pairs n (S.erase A)),?_,?_⟩
  · have j := linear_pow (n+1)
    have e := s.saved_half a b ab d
    rw [List.length_cons,liftMoves,List.length_map,pairs_size,sz]
    omega
  intro i D hit da
  induction i using Fin.lastCases with
  | last =>
    have e : D = third S A B := by
      rcases hit with init|m|m
      · subst D
        exact (s.unique a b ab (r _) da.symm (Ne.symm same)).symm
      · exact first _ m
      · exact False.elim (da (last _ m))
    exact List.mem_cons.mpr (.inl (by rw [e]))
  | cast i =>
    exact List.mem_cons_of_mem _ (lift_mem (pairs_mem i (any _ _ hit da)))

/-- All boards and all packet sizes. If the second-largest disk ends
on the moved bottom's peg the landing is cheap. Otherwise that disk
never visits the bottom's other peg. This avoids any small-board table. -/
theorem Triangle.packed_land (s : Triangle S) (r : Resident S c) (a : A ∈ S) :
    ∃ us L, Land S c A us ∧ us.length = cornerDist S c A ∧
      Packed c us A L ∧ L.length ≤ saved S c A := by
  induction n with
  | zero =>
    refine ⟨[],[],⟨trivial,by funext i; exact Fin.elim0 i,fun _ _ => by simp [word,Avoids]⟩,
      by rw [cornerDist]; rfl,fun i => Fin.elim0 i,Nat.zero_le _⟩
  | succ n ih =>
    let B := c (Fin.last n)
    have b : B ∈ S := r _
    have eq : c = withBase (above c) B := (base_above c).symm
    by_cases ab : A = B
    · obtain ⟨us,L,u,len,cap,pay⟩ := ih r.above
      rw [eq,← ab,dist_base,if_pos rfl,(s.trim a _).2.1]
      obtain ⟨leg,last,w,_⟩ := liftPath A u.legal
      refine ⟨_,liftMoves L,⟨leg,by rw [last,u.last,base_same],by rw [w]; exact u.inside⟩,
        by rw [liftMoves,List.length_map,len],?_,by rwa [liftMoves,List.length_map]⟩
      intro i D m ne
      rcases m with init|m
      · induction i using Fin.lastCases with
        | last => exact False.elim (ne (by simpa [withBase] using init.symm))
        | cast j => exact lift_mem (cap j D (.inl (by simpa [withBase] using init)) ne)
      obtain ⟨j,rfl,v⟩ := mem_lift m
      exact lift_mem (cap j D (.inr v) ne)
    obtain ⟨x,ax,bx⟩ := s.other a b ab
    rw [eq,dist_base,if_neg ab]
    cases n with
    | zero =>
      have u : Land S (above c) (third S A B) [] :=
        ⟨trivial,by funext i; exact Fin.elim0 i,fun _ _ => by simp [word,Avoids]⟩
      have v : Land S (fun _ : Fin 0 => third S A B) A [] :=
        ⟨trivial,by funext i; exact Fin.elim0 i,fun _ _ => by simp [word,Avoids]⟩
      exact ⟨_,_,u.extend b a bx (Ne.symm ab) ax.symm v,by rw [cornerDist]; rfl,
        add_base_cover (T := []) (fun i => Fin.elim0 i),s.saved_half a b ab (above c)⟩
    | succ n =>
      obtain ⟨us,u,len,first⟩ := s.land_last r.above x
      have res : Resident S (fun _ : Fin (n+1) => third S A B) := fun _ => x
      obtain ⟨vs,v,cost,last⟩ := s.land_last res a
      obtain ⟨T,bound,cap⟩ := top_cover s a b ab r.above u first v last
      refine ⟨_,_,u.extend b a bx (Ne.symm ab) ax.symm v,?_,add_base_cover cap,?_⟩
      · have e := s.dist_other a x ax (n+1)
        simp only [bottom,liftMoves,List.length_append,List.length_map,List.length_cons,List.length_nil]
        omega
      rwa [List.length_cons,liftMoves,List.length_map]

end Hanoi.Replay.Switch
