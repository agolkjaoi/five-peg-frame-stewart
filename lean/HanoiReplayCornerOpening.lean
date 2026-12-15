import HanoiReplayCornerReturns

/-! The actual four-peg opening with a prescribed three-peg packet.
A single price step from a corrected line suffices for every slope. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n p z t : Nat}

/-- Reversing a path preserves the rank of each visited position,
including visits to the initial board. -/
theorem backtrack (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (run c xs) ys ∧ run (run c xs) ys = c ∧
      word (run c xs) ys = (word c xs).reverse ∧
      ∀ m ∈ ys, Visits xs m.1 ∧ (c m.1 = m.2 ∨ m ∈ xs) := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,ly,last,letters,seen⟩ := ih _ leg.2
    obtain ⟨back,restore⟩ := undo c a leg.1
    refine ⟨ys ++ [(a.1,c a.1)],(legalPath_append ..).mpr ⟨ly,?_⟩,?_,?_,?_⟩
    · rw [run,last]; exact ⟨back,trivial⟩
    · simpa only [run_append,run,last] using restore
    · simp only [word_append,run,word,letters,last,List.reverse_cons]
      simp [place,edge_symm (c a.1) a.2]
    intro m hit
    rcases List.mem_append.mp hit with hit|hit
    · obtain ⟨visit,e⟩ := seen _ hit
      refine ⟨(visits_cons ..).mpr (.inr visit),?_⟩
      rcases e with e|e
      · by_cases eq : m.1 = a.1
        · exact .inr (List.mem_cons.mpr (.inl (Prod.ext eq (by simpa [place,eq] using e.symm))))
        exact .inl (by simpa [place,eq] using e)
      exact .inr (List.mem_cons_of_mem _ e)
    rw [List.mem_singleton.mp hit]
    exact ⟨⟨a,List.mem_cons_self,rfl⟩,.inl rfl⟩

variable {c : Board n p} {S : List (Fin p)} {A : Fin p} {F : Fin z → Fin n}

/-- The small ranks may have private disks between them. -/
structure Placed (S : List (Fin p)) (c : Board n p) (F : Fin z → Fin n) : Prop where
  resident : Resident S (c ∘ F)
  order : ∀ i j, i < j → F i < F j
  clean : ∀ i j, j < F i → c j ∈ S → ∃ k, F k = j

theorem Placed.prepare (pr : Placed S c F) (s : Triangle S) (a : A ∈ S) :
    ∃ (u : Board n p) (xs L : List (Move n p)),
      (∀ i, u (F i) = A) ∧ (∀ j, (∀ i, F i ≠ j) → u j = c j) ∧
      LegalPath u xs ∧ run u xs = c ∧ Inside S (word u xs) ∧
      (∀ m ∈ xs, ∃ i, F i = m.1) ∧ xs.length = cornerDist S (c ∘ F) A ∧
      Listed u xs L ∧ L.length ≤ saved S (c ∘ F) A := by
  obtain ⟨us,L,l,len,cap,budget⟩ := s.packed_land pr.resident a
  obtain ⟨vs,lv,w,_,last,still,trace⟩ :=
    mount_path_traced F pr.order (d := c) (u := c ∘ F) (fun _ => rfl) pr.clean l.legal l.inside
  obtain ⟨xs,legal,endX,eq,seen⟩ := backtrack c vs lv
  have tower (i) : run c vs (F i) = A := by rw [last,l.last]
  let allow := L.map fun m => (F m.1,m.2)
  refine ⟨_,xs,allow,tower,still,legal,endX,?_,?_,?_,?_,by simpa [allow] using budget⟩
  · rw [eq,w]
    exact fun _ no => (l.inside _ no).reverse
  · intro m hm
    obtain ⟨u,h,e⟩ := (seen m hm).1
    obtain ⟨i,f,_⟩ := trace u h
    exact ⟨i,f.trans e⟩
  · have h := congrArg List.length eq
    rw [w] at h
    simpa only [List.length_reverse,length_word,len] using h
  intro m hm ne
  obtain ⟨u,h,q⟩ := (seen m hm).1
  obtain ⟨i,f,_⟩ := trace u h
  have e := f.trans q
  have da : m.2 ≠ A := fun h => ne (h.trans ((congrArg (run c vs) e.symm).trans (tower i)).symm)
  rcases (seen _ hm).2 with init|mem
  · have start : (c ∘ F) i = m.2 := by simp [e,init]
    exact List.mem_map.mpr ⟨(i,m.2),cap i _ (.inl start) da,Prod.ext e rfl⟩
  obtain ⟨j,f,mv⟩ := trace _ mem
  exact List.mem_map.mpr ⟨(j,m.2),cap j _ (.inr mv) da,Prod.ext f rfl⟩

/-- At time zero the packet is a tower on A. A larger disk takes
the opposite edge. Only the selected ranks then move, along a corner
geodesic. The packet's final configuration is d. -/
structure Opening (S : List (Fin p)) (A : Fin p) (d : Board z p) (F : Fin z → Fin n)
    (w : Board n p) (a : Move n p) (xs : List (Move n p)) : Prop where
  tri : Triangle S
  origin : A ∈ S
  ranks : Placed S w F
  tower : ∀ i, w (F i) = A
  larger : ∀ i, F i < a.1
  fromPeg : w a.1 ∈ S
  toPeg : a.2 ∈ S
  away : A ≠ w a.1 ∧ A ≠ a.2
  legal : LegalPath w (a::xs)
  inside : Inside S (word w (a::xs))
  packet : ∀ m ∈ xs, ∃ i, F i = m.1
  finish : run w (a::xs) ∘ F = d
  resident : Resident S d
  length : xs.length = cornerDist S d A
  cover : ∃ L, Listed w (a::xs) L ∧ L.length ≤ saved S d A + 1

/-- Build an opening ending at the actual board c and put it before
the right path. The guard f is the extra activation. -/
theorem Placed.opening {f : Fin n} (pr : Placed S c F) (s : Triangle S) (a : A ∈ S)
    (tgt : c f ∈ S) (diff : A ≠ c f) (low : ∀ i, F i < f)
    (rest : ∀ j, j < f → c j ∈ S → c j ≠ A → ∃ i, F i = j) :
    ∃ w xs, Opening S A (c ∘ F) F w (f,c f) xs ∧ run w ((f,c f)::xs) = c := by
  obtain ⟨u,xs,L,init,still,l,last,inside,moved,len,listed,budget⟩ := pr.prepare s a
  obtain ⟨Y,y,ay,fy⟩ := spare s.nd s.size a tgt diff
  have fixed := still f (fun i => Fin.ne_of_lt (low i))
  have step : Legal u (f,Y) := by
    change u f ≠ Y ∧ ∀ j, j < f → u j ≠ u f ∧ u j ≠ Y
    rw [fixed]
    refine ⟨fy,?_⟩
    intro j lt
    by_cases ex : ∃ i, F i = j
    · obtain ⟨i,rfl⟩ := ex
      rw [init]; exact ⟨diff,ay⟩
    rw [still j (fun i e => ex ⟨i,e⟩)]
    have no : ∀ D ∈ S, A ≠ D → c j ≠ D := by
      intro D ds ad eq
      exact ex (rest j lt (eq.symm ▸ ds) (eq.symm ▸ ad.symm))
    exact ⟨no _ tgt diff,no _ y ay⟩
  obtain ⟨back,restore⟩ := undo u (f,Y) step
  let w := place u f Y
  have eq : place w f (c f) = u := by rw [← fixed]; exact restore
  have wF (i) : w (F i) = A := by simp [w,place,Fin.ne_of_lt (low i),init]
  have wf : w f = Y := by simp [w,place]
  have done : run w ((f,c f)::xs) = c := by rw [run,eq,last]
  have ranks : Placed S w F := by
    refine ⟨fun i => by simpa [wF] using a,pr.order,?_⟩
    intro i j lt mem
    by_cases ex : ∃ k, F k = j
    · exact ex
    have ne := Fin.ne_of_lt (Nat.lt_trans lt (low i))
    have stay := still j (fun k e => ex ⟨k,e⟩)
    exact pr.clean i j lt (by simpa [w,place,ne,stay] using mem)
  refine ⟨w,xs,⟨s,a,ranks,wF,low,by rw [wf]; exact y,tgt,
    ⟨by rw [wf]; exact ay,diff⟩,?_,?_,moved,by rw [done],pr.resident,len,?_⟩,done⟩
  · refine ⟨?_,by rwa [eq]⟩
    change Legal w (f,c f)
    rw [← fixed]; exact back
  · rw [word,eq,wf]
    intro P no
    exact (Avoids.single (A := Y) (B := c f) (C := P)
      (fun e => no (e ▸ y)) (fun e => no (e ▸ tgt))).append (inside _ no)
  refine ⟨(f,c f)::L,?_,by rw [List.length_cons]; omega⟩
  intro m hit ne
  rcases List.mem_cons.mp hit with e|v
  · exact List.mem_cons.mpr (.inl e)
  obtain ⟨i,e⟩ := moved _ v
  have small : m.1 ≠ f := e ▸ Fin.ne_of_lt (low i)
  exact List.mem_cons_of_mem _ (listed _ v (by simpa [w,place,small] using ne))

section Price
variable {S : List (Fin 4)} {A : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
  {w : Board n 4} {a : Move n 4} {xs ys : List (Move n 4)}

def CorrectedLine (t : Nat) :=
  ∀ {n z} {S : List (Fin 4)} {A : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
    {w : Board n 4} {a : Move n 4} {xs ys : List (Move n 4)},
    Opening S A d F w a xs → LegalPath w ((a::xs)++ys) →
    (∀ j, Visits ((a::xs)++ys) j) →
    2^(t+1)*n + excess S d A ≤ ((a::xs)++ys).length + General.K 1 t

def CorrectedPrice (t : Nat) :=
  ∀ {n z} {S : List (Fin 4)} {A : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
    {w : Board n 4} {a : Move n 4} {xs ys : List (Move n 4)},
    Opening S A d F w a xs → LegalPath w ((a::xs)++ys) →
    (∀ j, Visits ((a::xs)++ys) j) →
    Score (2^(t+1)) (word (run w (a::xs)) ys)
      (2*2^(t+1)*n + excess S d A) (General.A 1 t + (a::xs).length)

theorem corrected_base : CorrectedLine 0 := by
  intro n z S A d F w a xs ys h leg all
  obtain ⟨L,listed,budget⟩ := h.cover
  have pay := listed.slope_two leg all
  have cost := h.tri.excess_eq h.origin h.resident
  rw [List.length_append,List.length_cons,h.length,
    show General.K 1 0 = 6 by simp [General.K,IntervalBound.tri]]
  omega

theorem CorrectedPrice.double (price : CorrectedPrice t) : CorrectedLine (t+1) := by
  intro n z S A d F w a xs ys h leg all
  obtain ⟨j,U,play,_,cost⟩ := price h leg all
  have lower : Support 4 (2^(t+1)) (General.K 1 t) := line 1 t (fun k _ => four k)
  have l := lower.play play
  rw [length_word,General.A] at cost
  rw [step,List.length_append,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2]
  omega

def CornerStep (t : Nat) := CorrectedLine t → CorrectedPrice t

theorem corrected_induction (step : ∀ j, j ≤ t → CornerStep j) :
    CorrectedLine t ∧ CorrectedPrice t := by
  induction t with
  | zero => exact ⟨corrected_base,step 0 (by decide) corrected_base⟩
  | succ t ih =>
    have prev : CorrectedLine (t+1) :=
      CorrectedPrice.double (ih (fun j le => step j (by omega))).2
    exact ⟨prev,step _ (Nat.le_refl _) prev⟩

end Price

end Hanoi.Replay.Switch
