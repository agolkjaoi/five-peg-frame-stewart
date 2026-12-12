import HanoiDirectSchedule

/-! Reorder disjoint large moves so a final peg settles as early as its
dependencies permit. The recorded source is checked at every move. -/
namespace Hanoi.PegOrder

variable {n p : Nat}

structure Route (n p : Nat) where
  disk : Fin n
  src : Fin p
  dst : Fin p

def Route.move (e : Route n p) : Move n p := (e.disk,e.dst)
def Valid (c : Board n p) (e : Route n p) := c e.disk = e.src ∧ Legal c e.move

def Follows (c : Board n p) : List (Route n p) → Prop
  | [] => True
  | e::xs => Valid c e ∧ Follows (place c e.disk e.dst) xs

def record (c : Board n p) : List (Move n p) → List (Route n p)
  | [] => []
  | (d,z)::ms => ⟨d,c d,z⟩ :: record (place c d z) ms

theorem record_spec (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    Follows c (record c ms) ∧ (record c ms).map Route.move = ms := by
  induction ms generalizing c with
  | nil => exact ⟨trivial,rfl⟩
  | cons m ms ih =>
    obtain ⟨d,z⟩ := m
    obtain ⟨f,eq⟩ := ih _ legal.2
    exact ⟨⟨⟨rfl,legal.1⟩,f⟩,by simp [record,Route.move,eq]⟩

theorem Follows.legal {c : Board n p} {xs : List (Route n p)} (f : Follows c xs) :
    LegalPath c (xs.map Route.move) := by
  induction xs generalizing c with
  | nil => trivial
  | cons e xs ih => exact ⟨f.1.2,ih f.2⟩

def Independent (x y : Route n p) : Prop :=
  x.src ≠ y.src ∧ x.src ≠ y.dst ∧ x.dst ≠ y.src ∧ x.dst ≠ y.dst

instance (x y : Route n p) : Decidable (Independent x y) := by unfold Independent; infer_instance

private theorem adjacent {c : Board n p} {x y : Route n p} (free : Independent x y)
    (hx : Valid c x) (hy : Valid (place c x.disk x.dst) y) :
    Valid c y ∧ Valid (place c y.disk y.dst) x ∧
      place (place c x.disk x.dst) y.disk y.dst = place (place c y.disk y.dst) x.disk x.dst := by
  have ne : y.disk ≠ x.disk := by
    intro eq; exact free.2.2.1 (by simpa [place,eq] using hy.1)
  have ys : c y.disk = y.src := by simpa [place,ne] using hy.1
  have xs : place c y.disk y.dst x.disk = x.src := by simpa [place,Ne.symm ne] using hx.1
  refine ⟨⟨ys,?_,?_⟩,⟨xs,?_,?_⟩,?_⟩
  · simpa [Route.move,place,ne] using hy.2.1
  · intro i lt
    by_cases e : i = x.disk
    · simpa [Route.move,e,hx.1,ys] using And.intro free.1 free.2.1
    · simpa [Route.move,place,e,ne] using hy.2.2 i lt
  · simpa [Route.move,place,Ne.symm ne] using hx.2.1
  · intro i lt
    by_cases e : i = y.disk
    · simpa [Route.move,e,place,Ne.symm ne,hx.1] using And.intro free.2.1.symm free.2.2.2.symm
    · simpa [Route.move,place,e,Ne.symm ne] using hx.2.2 i lt
  · funext i; by_cases e : i=x.disk <;> by_cases f : i=y.disk <;>
      simp_all [place]

/-- Kept events can be placed before all deferred events. Only an
earlier deferred event and a later kept event need to commute. -/
inductive Cut : List (Route n p) → List (Route n p) → List (Route n p) → Prop where
  | nil : Cut [] [] []
  | take (e) {xs front back} : Cut xs front back → Cut (e::xs) (e::front) back
  | defer (e) {xs front back} : Cut xs front back → (∀ y ∈ front, Independent e y) →
      Cut (e::xs) front (e::back)

private theorem move_right (e : Route n p) (front back : List (Route n p)) (c : Board n p)
    (f : Follows c (e::(front++back))) (free : ∀ y ∈ front, Independent e y) :
    Follows c (front++e::back) ∧
    run c ((front++e::back).map Route.move) = run c ((e::(front++back)).map Route.move) := by
  induction front generalizing c with
  | nil => exact ⟨f,rfl⟩
  | cons y ys ih =>
    obtain ⟨hy,he,eq⟩ := adjacent (free y (by simp)) f.1 f.2.1
    have tail := f.2.2
    rw [eq] at tail
    obtain ⟨out,last⟩ := ih (place c y.disk y.dst) ⟨he,tail⟩
      (fun z mem => free z (List.mem_cons_of_mem y mem))
    refine ⟨⟨hy,out⟩,?_⟩
    change run (place c y.disk y.dst) ((ys++e::back).map Route.move) = _
    rw [last]
    change run (place (place c y.disk y.dst) e.disk e.dst) _ =
      run (place (place c e.disk e.dst) y.disk y.dst) _
    rw [eq]; rfl

theorem Cut.reorder {xs front back : List (Route n p)} (cut : Cut xs front back)
    (c : Board n p) (f : Follows c xs) : Follows c (front++back) ∧
      run c ((front++back).map Route.move) = run c (xs.map Route.move) ∧
      front.length+back.length = xs.length := by
  induction cut generalizing c with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | take e _ ih =>
    obtain ⟨leg,eq,len⟩ := ih _ f.2
    exact ⟨⟨f.1,leg⟩,eq,by simp only [List.length_cons]; omega⟩
  | defer e _ free ih =>
    obtain ⟨leg,eq,len⟩ := ih _ f.2
    obtain ⟨out,last⟩ := move_right e _ _ c ⟨f.1,leg⟩ free
    exact ⟨out,last.trans eq,by simp only [List.length_cons]; omega⟩

/-- Keep every event touching V and every earlier event sharing an
endpoint with one already kept. The result is computed backwards. -/
def ancestors (V : Fin p) : List (Route n p) → List (Route n p) × List (Route n p)
  | [] => ([],[])
  | e::xs =>
    let (front,back) := ancestors V xs
    if e.src = V ∨ e.dst = V ∨ front.any (fun y => decide (¬Independent e y)) then
      (e::front,back)
    else (front,e::back)

theorem ancestors_spec (V : Fin p) (xs : List (Route n p)) :
    Cut xs (ancestors V xs).1 (ancestors V xs).2 ∧
    ∀ e ∈ (ancestors V xs).2, e.src ≠ V ∧ e.dst ≠ V := by
  induction xs with
  | nil => exact ⟨.nil,by simp [ancestors]⟩
  | cons e xs ih =>
    obtain ⟨front,back,out⟩ : ∃ a b, ancestors V xs = (a,b) := ⟨_,_,rfl⟩
    rw [out] at ih
    simp only [ancestors,out]
    split
    · exact ⟨.take e ih.1,ih.2⟩
    · rename_i skip
      have free : ∀ y ∈ front, Independent e y := by
        intro y mem; apply Classical.byContradiction; intro conflict
        exact skip (.inr (.inr (List.any_eq_true.mpr ⟨y,mem,by simpa using conflict⟩)))
      refine ⟨.defer e ih.1 free,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst y; exact ⟨fun same => skip (.inl same), fun same => skip (.inr (.inl same))⟩
      · exact ih.2 y tail

private theorem free_of_endpoints {xs : List (Route n p)} {c : Board n p}
    (f : Follows c xs) {j : Nat} (park : Board j p)
    (free : ∀ e ∈ xs, ∀ i, park i ≠ e.src ∧ park i ≠ e.dst) :
    EveryStep (ClearsPark park) c (xs.map Route.move) := by
  induction xs generalizing c with
  | nil => trivial
  | cons e xs ih =>
    refine ⟨?_,ih f.2 (fun y mem => free y (List.mem_cons_of_mem e mem))⟩
    intro i
    simpa [Route.move,f.1.1] using free e (by simp) i

private theorem follows_append (c : Board n p) (xs ys : List (Route n p))
    (f : Follows c (xs++ys)) : Follows c xs ∧ Follows (run c (xs.map Route.move)) ys := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,f⟩
  | cons e xs ih =>
    obtain ⟨early,late⟩ := ih _ f.2
    exact ⟨⟨f.1,early⟩,late⟩

/-- The parking bound with sources already recorded in the large trace. -/
theorem evacuation_from_routes {j : Nat} {A X V : Fin p} (good : V ≠ A ∧ V ≠ X)
    (park : Board j p) (off : ∀ i, park i ≠ A ∧ park i ≠ V)
    {price : Nat} (prepare : Reach (fun _ => A) park price)
    (xs : List (Route n p)) (actual : Follows (fun _ => A) xs)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) (xs.map Route.move)))
    (untouched : ∀ e ∈ (ancestors V xs).1,
      ∀ i, park i ≠ e.src ∧ park i ≠ e.dst) :
    evacuationDistance (j+n) A X ≤ xs.length + 2*price := by
  obtain ⟨split,late⟩ := ancestors_spec V xs
  obtain ⟨f,eq,len⟩ := split.reorder _ actual
  obtain ⟨fp,fs⟩ := follows_append _ _ _ f
  have leg := f.legal
  rw [List.map_append] at leg eq
  have after := free_of_endpoints fs (j := j) (fun _ => V)
    (fun e mem _ => ⟨(late e mem).1.symm,(late e mem).2.symm⟩)
  have bound := evacuation_reflected_parking good park off prepare _ _ leg
    (free_of_endpoints fp park untouched) after (eq ▸ ends)
  simp only [List.length_map] at bound
  omega

/-- Only pegs in the dependency history of V have to be unavailable
for parking. Unrelated large moves are postponed without cost. -/
theorem evacuation_from_ancestors {j : Nat} {A X V : Fin p} (good : V ≠ A ∧ V ≠ X)
    (park : Board j p) (off : ∀ i, park i ≠ A ∧ park i ≠ V)
    {price : Nat} (prepare : Reach (fun _ => A) park price)
    (ms : List (Move n p)) (legal : LegalPath (fun _ => A) ms)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) ms))
    (untouched : ∀ e ∈ (ancestors V (record (fun _ => A) ms)).1,
      ∀ i, park i ≠ e.src ∧ park i ≠ e.dst) :
    evacuationDistance (j+n) A X ≤ ms.length + 2*price := by
  obtain ⟨actual,orig⟩ := record_spec (fun _ => A) ms legal
  have b := evacuation_from_routes good park off prepare _ actual (by rw [orig]; exact ends) untouched
  have len := congrArg List.length orig
  simp only [List.length_map] at len
  omega

/-- Keep both physical endpoints when selecting large disks by rank. -/
def selectRoutes {k : Nat} (tag : Fin n → Option (Fin k)) (xs : List (Route n p)) :
    List (Route k p) := xs.filterMap (fun e => (tag e.disk).map (fun i => ⟨i,e.src,e.dst⟩))

/-- Projection preserves the recorded endpoints and charges exactly
the moves of the deleted disks. -/
theorem select_spec {k : Nat} (idx : Fin k → Fin n) (tag : Fin n → Option (Fin k))
    (ord : ∀ i d, i < d → idx i < idx d) (tags : ∀ d i, tag d = some i ↔ idx i = d)
    (c : Board n p) (xs : List (Route n p)) (f : Follows c xs) :
    Follows (c ∘ idx) (selectRoutes tag xs) ∧
    run (c ∘ idx) ((selectRoutes tag xs).map Route.move) = run c (xs.map Route.move) ∘ idx ∧
    (selectRoutes tag xs).length + xs.countP (fun e => (tag e.disk).isNone) = xs.length := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨out,last,len⟩ := ih _ f.2
    cases select : tag e.disk with
    | none =>
      have update : place c e.disk e.dst ∘ idx = c ∘ idx := by
        funext i
        have ne : idx i ≠ e.disk := fun eq => by simpa [select] using (tags _ i).mpr eq
        simp [Function.comp_apply,place,ne]
      rw [update] at out last
      simpa [selectRoutes,select,List.countP_cons,Route.move,run] using And.intro out
        (And.intro last (show (selectRoutes tag xs).length+(xs.countP (fun e => (tag e.disk).isNone)+1)
          = xs.length+1 by omega))
    | some i =>
      have idisk := (tags _ i).mp select
      have update : place c e.disk e.dst ∘ idx = place (c ∘ idx) i e.dst := by
        funext a
        by_cases same : a = i
        · simp [same,place,idisk]
        · have ne : idx a ≠ e.disk := fun eq => same (Option.some.inj ((tags _ a).mpr eq |>.symm.trans select))
          simp [Function.comp_apply,place,same,ne]
      rw [update] at out last
      have step : Valid (c ∘ idx) (⟨i,e.src,e.dst⟩ : Route k p) := by
        refine ⟨by simpa [Function.comp_def,idisk] using f.1.1,?_,?_⟩
        · simpa [Route.move,Function.comp_def,idisk] using f.1.2.1
        · intro a lt
          have less : idx a < e.disk := idisk ▸ ord a i lt
          simpa [Route.move,Function.comp_def,idisk] using f.1.2.2 (idx a) less
      have kept : selectRoutes tag (e::xs) = ⟨i,e.src,e.dst⟩ :: selectRoutes tag xs := by
        simp [selectRoutes,select]
      rw [kept]
      refine ⟨⟨step,out⟩,last,?_⟩
      simp only [List.length_cons,List.countP_cons,select]
      simpa [Nat.add_right_comm] using congrArg Nat.succ len

/-- Erase any chosen large disks first. A move of an erased disk is
charged in full, and its event cannot create a dependency at V. -/
theorem evacuation_after_deletions {j k : Nat} {A X V : Fin p} (good : V ≠ A ∧ V ≠ X)
    (park : Board j p) (off : ∀ i, park i ≠ A ∧ park i ≠ V)
    {price : Nat} (prepare : Reach (fun _ => A) park price)
    (ms : List (Move n p)) (legal : LegalPath (fun _ => A) ms)
    (ends : Evacuated (fun a => a ≠ A ∧ a ≠ X) (run (fun _ => A) ms))
    (idx : Fin k → Fin n) (tag : Fin n → Option (Fin k)) (ord : ∀ i d, i < d → idx i < idx d)
    (tags : ∀ d i, tag d = some i ↔ idx i = d)
    (untouched : ∀ e ∈ (ancestors V (selectRoutes tag (record (fun _ => A) ms))).1,
      ∀ i, park i ≠ e.src ∧ park i ≠ e.dst) :
    evacuationDistance (j+k) A X + ms.countP (fun m => (tag m.1).isNone) ≤ ms.length+2*price := by
  obtain ⟨f,orig⟩ := record_spec (fun _ => A) ms legal
  obtain ⟨projected,last,counts⟩ := select_spec idx tag ord tags _ _ f
  rw [orig] at last
  have endProj : Evacuated (fun a => a ≠ A ∧ a ≠ X)
      (run (fun _ => A) ((selectRoutes tag (record (fun _ => A) ms)).map Route.move)) := by
    rw [show (fun _ : Fin k => A) = (fun _ : Fin n => A) ∘ idx from rfl,last]
    exact fun i => ends (idx i)
  have bound := evacuation_from_routes good park off prepare _ projected endProj untouched
  have len := congrArg List.length orig
  have cost := congrArg (List.countP (fun m : Move n p => (tag m.1).isNone)) orig
  simp only [List.length_map] at len
  simp only [List.countP_map,Function.comp_def,Route.move] at cost
  omega

private def sixPark (i : Fin 6) : Fin 5 := if i.val < 4 then 2 else 3

private theorem prepare_six : Reach (fun _ : Fin 6 => (0 : Fin 5)) sixPark 10 := by
  let xs : List (Move 6 5) := [(0,1),(1,3),(2,4),(3,2),(2,2),(1,2),(0,2),(4,1),(5,3),(4,3)]
  refine ⟨xs,?_,?_,by decide⟩
  · simp only [xs,LegalPath,Legal]; repeat' apply And.intro
    all_goals decide +revert
  · funext i; revert i; decide

/-- The five-peg 25-disk evacuation lower bound is the finite input.
Pegs 2 and 3 may have been visited in the original chronological prefix. -/
theorem nineteen_large {X : Fin 5} (vx : 1 ≠ X) (child : 103 ≤ evacuationDistance 25 0 X)
    (ms : List (Move 19 5)) (legal : LegalPath (fun _ => 0) ms)
    (ends : Evacuated (fun a => a ≠ 0 ∧ a ≠ X) (run (fun _ => 0) ms))
    (miss : ∀ e ∈ (ancestors 1 (record (fun _ => 0) ms)).1,
      (2 ≠ e.src ∧ 2 ≠ e.dst) ∧ (3 ≠ e.src ∧ 3 ≠ e.dst)) : 83 ≤ ms.length := by
  have bound := evacuation_from_ancestors (V := 1) ⟨by decide,vx⟩ sixPark
    (by decide : ∀ i, sixPark i ≠ 0 ∧ sixPark i ≠ 1) prepare_six ms legal ends (by
      intro e mem i
      by_cases low : i.val < 4
      · simpa [sixPark,low] using (miss e mem).1
      · simpa [sixPark,low] using (miss e mem).2)
  change evacuationDistance 25 0 X ≤ ms.length+20 at bound
  omega

end Hanoi.PegOrder
