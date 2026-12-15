import HanoiReplayCornerGuard

/-! Projection of a shortest three-peg path to a corner. The signed
change in distance at every retained move is exactly unchanged. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n r m z : Nat} {S : List (Fin p)} {A B D : Fin p}
  {c : Board n p} {lo : Board r p} {hi : Board m p}


theorem Triangle.change_stack (s : Triangle S) (a : A ∈ S) (d : D ∈ S)
    (l : Resident S lo) (h : Resident S hi) (i : Fin m)
    (leg : Legal hi (i,D)) (free : ∀ t, lo t ≠ hi i ∧ lo t ≠ D) :
    cornerDist S (stack lo hi) A + cornerDist S (place hi i D) A =
      cornerDist S (stack lo (place hi i D)) A + cornerDist S hi A := by
  induction m generalizing A with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have e : stack lo hi = withBase (stack lo (above hi)) (hi (Fin.last m)) :=
      (congrArg (stack lo) (base_above hi).symm).trans (stack_withBase ..)
    induction i using Fin.lastCases with
    | last =>
      have clear (j : Fin m) : above hi j ≠ hi (Fin.last m) ∧ above hi j ≠ D :=
        leg.2 j.castSucc (Fin.castSucc_lt_last j)
      have endB : place hi (Fin.last m) D = withBase (above hi) D := by
        funext j
        induction j using Fin.lastCases with
        | last => simp [place,withBase]
        | cast j => simp [place,withBase,above,Fin.ne_of_lt (Fin.castSucc_lt_last j)]
      have res : Resident S (stack lo (above hi)) := by
        intro j
        induction j using Fin.addCases with
        | left j => rw [stack_left];exact l j
        | right j => rw [stack_right];exact h.above j
      have short := s.base_change a (h _) d leg.1 h.above clear
      have long := s.base_change a (h _) d leg.1 res (by
        intro j
        induction j using Fin.addCases with
        | left j => rw [stack_left];exact free j
        | right j => rw [stack_right];exact clear j)
      dsimp only at short long
      rw [base_above] at short
      rw [e,endB,stack_withBase]
      omega
    | cast i =>
      have same : place hi i.castSucc D (Fin.last m) = hi (Fin.last m) := by
        simp [place,Fin.ne_of_gt (Fin.castSucc_lt_last i)]
      have top : above (place hi i.castSucc D) = place (above hi) i D := by
        funext j; simp [place,above,Fin.castSucc_inj]
      have e' : stack lo (place hi i.castSucc D) =
          withBase (stack lo (place (above hi) i D)) (hi (Fin.last m)) := by
        have k := (congrArg (stack lo) (base_above (place hi i.castSucc D)).symm).trans
          (stack_withBase ..)
        rwa [same,top] at k
      have small : Legal (above hi) (i,D) := ⟨leg.1,fun j lt => leg.2 j.castSucc lt⟩
      rw [e,e',dist_base,dist_base,cornerDist,cornerDist,top,same]
      by_cases eq : A = hi (Fin.last m)
      · simp only [if_pos eq]
        exact ih a h.above i small free
      simp only [if_neg eq]
      have := ih (s.other a (h _) eq).1 h.above i small free
      omega


theorem Triangle.tight_projection (s : Triangle S) (a : A ∈ S)
    {xs : List (Move (r+m) p)} (resident : Resident S (stack lo hi))
    (leg : LegalPath (stack lo hi) xs) (inside : Inside S (word (stack lo hi) xs))
    (tight : cornerDist S (stack lo hi) A = cornerDist S (run (stack lo hi) xs) A + xs.length) :
    cornerDist S hi A = cornerDist S (upper (r := r) (run (stack lo hi) xs)) A +
      (high r (stack lo hi) xs).length := by
  induction xs generalizing lo hi with
  | nil =>
    have eq : upper (r := r) (stack lo hi) = hi := by funext i; simp [upper]
    rw [run,eq,high,List.length_nil,Nat.add_zero]
  | cons b xs ih =>
    have dest := Inside.dest inside
    have tail : Resident S (place (stack lo hi) b.1 b.2) := by
      intro i
      by_cases e : i = b.1
      · simpa [place,e] using dest
      simpa [place,e] using resident i
    have letters : Inside S (word (place (stack lo hi) b.1 b.2) xs) :=
      fun _ no => (inside _ no).step.2
    have h := s.distance tail a leg.2 letters
    have head := s.step a resident b.1 dest leg.1
    rw [run,List.length_cons] at tight
    have next : cornerDist S (place (stack lo hi) b.1 b.2) A =
        cornerDist S (run (place (stack lo hi) b.1 b.2) xs) A + xs.length := by omega
    have step : cornerDist S (stack lo hi) A =
        cornerDist S (place (stack lo hi) b.1 b.2) A + 1 := by omega
    obtain ⟨i,D⟩ := b
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      simp only [place_left] at leg tail next letters
      simp only [run,high,place_left,if_pos (show (i.castAdd m).val < r from i.isLt)]
      exact ih tail leg.2 letters next
    | right i =>
      rw [legal_right] at leg
      have change := s.change_stack a dest
        (lo := lo) (hi := hi)
        (fun j => by simpa using resident (j.castAdd m))
        (fun j => by simpa using resident (Fin.natAdd r j)) i leg.1.1 leg.1.2
      simp only [place_right] at leg tail next letters step
      dsimp only at change
      have eq := ih tail leg.2 letters next
      simp only [run,high,place_right,if_neg (show ¬ (Fin.natAdd r i).val < r by simp),
        List.length_cons]
      omega

theorem Triangle.from_tower {xs : List (Move (r+m) p)} {d : Board (r+m) p}
    (s : Triangle S) (a : A ∈ S) (resident : Resident S d)
    (leg : LegalPath (fun _ => A) xs) (inside : Inside S (word (fun _ => A) xs))
    (last : run (fun _ => A) xs = d) (len : xs.length = cornerDist S d A) :
    (high r (fun _ => A) xs).length = cornerDist S (upper (r := r) d) A := by
  obtain ⟨ys,rev⟩ := reverse_exact leg
  rw [last] at rev
  have cost : cornerDist S d A = cornerDist S (run d ys) A + ys.length := by
    rw [rev.first,dist_self,rev.length,len,Nat.zero_add]
  have l : LegalPath (stack (lower (m := m) d) (upper d)) ys := by
    rw [stack_lower_upper];exact rev.back
  have projected := s.tight_projection a (by rw [stack_lower_upper];exact resident) l
    (by rw [stack_lower_upper,rev.letters];exact fun _ no => (inside _ no).reverse)
    (by rwa [stack_lower_upper])
  rw [stack_lower_upper,rev.first,rev.upper,List.length_reverse] at projected
  have rest : cornerDist S (upper (r := r) (fun _ : Fin (r+m) => A)) A = 0 :=
    dist_self _ _ _
  rw [rest,Nat.zero_add] at projected
  exact projected.symm


section Projection
variable {T : Fin n → Prop} {G : Fin z → Fin n} {R : Fin n → Fin z} {xs : List (Move n p)}

theorem Compression.high {q : Nat} (h : Compression T G R)
    (live : ∀ b ∈ xs, T b.1) (cut : ∀ i, q ≤ i.val ↔ r ≤ (G i).val) :
    Replay.high q (c ∘ G) (xs.map (renumber R)) = Replay.high r c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons b xs ih =>
    have back := h.back _ (live b List.mem_cons_self)
    have eq : place (c ∘ G) (R b.1) b.2 = place c b.1 b.2 ∘ G := by
      funext i
      by_cases same : i = R b.1
      · simp [place,same,back]
      have ne : G i ≠ b.1 := fun e => same (h.inj (e.trans back.symm))
      simp [place,ne,same]
    have rest := ih (c := place c b.1 b.2) (fun m v => live m (List.mem_cons_of_mem _ v))
    have test := cut (R b.1)
    rw [back] at test
    have cond : (R b.1).val < q ↔ b.1.val < r := by omega
    simp only [List.map_cons,renumber,Replay.high,eq,Function.comp_apply,back,rest,cond]

theorem ordered_split (ord : ∀ i j, i < j → G i < G j) (hit : ∃ i, r ≤ (G i).val) :
    ∃ q, q < z ∧ ∀ i, q ≤ i.val ↔ r ≤ (G i).val := by
  obtain ⟨i,hi⟩ := hit
  have ex : ∃ q, ∃ i, q = i.val ∧ r ≤ (G i).val := ⟨i.val,i,rfl,hi⟩
  obtain ⟨_,⟨k,rfl,v⟩,low⟩ := least_witness ex
  refine ⟨k.val,k.isLt,fun j => ⟨?_,fun h => low _ ⟨j,rfl,h⟩⟩⟩
  intro le
  by_cases e : k = j
  · subst j; exact v
  have := ord k j (by omega)
  omega

theorem Opening.project {q : Nat} {A : Fin p} {d : Board z p} {a : Move n p}
    (o : Opening S A d G c a xs) (hit : ∃ i, r ≤ (G i).val)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (G i).val) :
    ∃ ms, LegalPath (fun _ => A) ms ∧ Inside S (word (fun _ => A) ms) ∧
      run (fun _ => A) ms = d ∧ ms.length = cornerDist S d A ∧
      high q (fun _ => A) ms = high r (place c a.1 a.2) xs ∧
      (∀ i, Visits xs (G i) → Visits ms i) := by
  classical
  let J : Fin n → Prop := fun j => ∃ i, G i = j
  obtain ⟨i,_⟩ := hit
  let R : Fin n → Fin z := fun j => if h : J j then Classical.choose h else i
  have h : Compression J G R := by
    refine ⟨o.ranks.order,fun i => ⟨i,rfl⟩,?_⟩
    intro j e
    simp only [R,dif_pos e]
    exact Classical.choose_spec e
  have moves (b) (hb : b ∈ xs) : J b.1 := o.packet b hb
  obtain ⟨leg,last,letters⟩ := h.path o.legal.2 moves
  have highEq := h.high (c := place c a.1 a.2) moves cut
  have init : place c a.1 a.2 ∘ G = fun _ => A := by
    funext j
    simp [place,Fin.ne_of_lt (o.larger j),o.tower]
  rw [init] at leg last letters highEq
  refine ⟨_,leg,?_,last.trans o.finish,by rw [List.length_map,o.length],highEq,?_⟩
  · rw [letters]; exact fun _ no => (o.inside _ no).step.2
  rintro j ⟨b,hb,e⟩
  exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,h.inj ((h.back _ (moves _ hb)).trans e)⟩

end Projection


/-- The upper packet may be interspersed with inactive ranks. Its
part of the opening is a shortest corner word, and the guard supplies
one additional high letter. -/
theorem Opening.cut_length {q : Nat} {d : Board (q+m) p} {a : Move n p}
    {F : Fin (q+m) → Fin n} {xs : List (Move n p)}
    (o : Opening S A d F c a xs) (pos : 0 < m)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) :
    (high r (place c a.1 a.2) xs).length = cornerDist S (upper (r := q) d) A ∧
    (high r c (a::xs)).length = cornerDist S (upper (r := q) d) A + 1 := by
  let k : Fin (q+m) := ⟨q,by omega⟩
  have live := (cut k).mp (Nat.le_refl _)
  have ge := Nat.le_trans live (Nat.le_of_lt (o.larger k))
  obtain ⟨ms,l,inside,last,len,eq,_⟩ := o.project ⟨k,live⟩ cut
  have h := o.tri.from_tower (r := q) o.origin o.resident l inside last len
  rw [eq] at h
  exact ⟨h,by rw [high,if_neg (Nat.not_lt_of_le ge),List.length_cons,h]⟩

/-- The low part of the original opening can be replaced by any
construction that spends at most the scaled saving on the upper packet.
The rest of the correction is charged to the high replay. -/
theorem Opening.replacement_budget {q cost : Nat} {d : Board (q+m) p} {a : Move n p}
    {F : Fin (q+m) → Fin n} {xs : List (Move n p)}
    (o : Opening S A d F c a xs) (pos : 0 < m)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val)
    (cheap : cost + saved S (upper (r := q) d) A ≤ 2^q * saved S (upper (r := q) d) A) :
    cost + excess S d A ≤
      work (fun i => i.val < r) (a::xs) + excess S (upper (r := q) d) A := by
  have len := (o.cut_length pos cut).2
  have live : Resident S (upper (r := q) d) := fun i => o.resident _
  have scale := o.tri.scale o.origin (lower d) live
  rw [stack_lower_upper] at scale
  have low := split_cost r c (a::xs)
  rw [len,List.length_cons,o.length] at low
  have full := o.tri.excess_eq o.origin o.resident
  have projected := o.tri.excess_eq o.origin live
  omega

end Hanoi.Replay.Switch
