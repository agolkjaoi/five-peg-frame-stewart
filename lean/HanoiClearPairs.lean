import HanoiReplayDetour
import HanoiSlotCapacity

/-! A finite clearance test on 11 disks and 5 pegs suffices for the
fourth cell on 7 pegs. The test itself is external (checks/clear-pairs.c).
All the projections below retain moments of simultaneous clearance. -/

namespace Hanoi.ClearPairs
open ShortTrips ShortTrips.Middle Essential EssentialShadows Propagation Replay

variable {n p q k : Nat}

def Cross (c : Board n p) (ms : List (Move n p)) (d : Fin n) (a b : Fin p) :=
  ∃ xs ys, ms = xs ++ (d,b)::ys ∧ run c xs d = a

/-- At each edge used by a disk, some board of the path clears both
endpoints of that disk and of every smaller disk. The board may vary. -/
def Clears (c : Board n p) (ms : List (Move n p)) :=
  ∀ d a b, Cross c ms d a b → ∃ t, ∀ i, i ≤ d → pos c ms t i ≠ a ∧ pos c ms t i ≠ b

def FiveTest : Prop :=
  ∀ (c : Board 11 5) (ms : List (Move 11 5)), LegalPath c ms →
    (∀ d, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3) → Clears c ms → False

private theorem clear_of_cross {c : Board n p} {ms : List (Move n p)}
    (leg : LegalPath c ms) {d : Fin n} {a b : Fin p} (free : ¬HasPair c ms d)
    (cross : Cross c ms d a b) :
    ∃ t, ∀ i, i ≤ d → pos c ms t i ≠ a ∧ pos c ms t i ≠ b := by
  obtain ⟨xs,ys,rfl,rfl⟩ := cross
  have before : (xs ++ (d,b)::ys).take xs.length = xs := by simp
  have afterMove : (xs ++ (d,b)::ys).take (xs.length+1) = xs ++ [(d,b)] := by
    simp [List.take_append]
  apply witness free (t := xs.length)
  refine ⟨?_,?_,?_,?_⟩
  · simp [pos,before]
  · simpa [pos,before] using ((legalPath_append ..).mp leg).2.1
  · simp [pos,afterMove,run_append,run,place]
  · simp [spent,before,afterMove,movesOf_append,movesOf]

private theorem cross_cons {c : Board n p} {ms : List (Move n p)} {m : Move n p}
    {d : Fin n} {a b : Fin p} :
    Cross c (m::ms) d a b ↔
      (m=(d,b) ∧ c d=a) ∨ Cross (place c m.1 m.2) ms d a b := by
  constructor
  · rintro ⟨xs,ys,h,e⟩
    cases xs with
    | nil => exact .inl ⟨(List.cons.inj h).1,e⟩
    | cons x xs =>
      have f := (List.cons.inj h).1
      subst x
      exact .inr ⟨xs,ys,(List.cons.inj h).2,e⟩
  · rintro (⟨rfl,h⟩|⟨xs,ys,h,e⟩)
    · exact ⟨[],ms,rfl,h⟩
    · exact ⟨m::xs,ys,by rw [h]; rfl,e⟩

/-- A projection keeping the order of the selected disks. Every projected
edge has its original source and destination, and every original board
projects to some board on the new path, even when moves are deleted. -/
private theorem project (f : Fin k → Fin n) (order : ∀ i j, i < j → f i < f j)
    (B : List (Fin p)) (σ : Fin p → Fin q)
    (inj : ∀ a b, a ∈ B → b ∈ B → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (leg : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, u (f i) ∈ B) c ms) :
    ∃ zs, LegalPath (σ ∘ c ∘ f) zs ∧
      (∀ i, movesOf [i] zs = movesOf [f i] ms) ∧
      (∀ t, ∃ s, pos (σ ∘ c ∘ f) zs s = σ ∘ pos c ms t ∘ f) ∧
      (∀ i a b, Cross (σ ∘ c ∘ f) zs i a b →
        ∃ x y, σ x = a ∧ σ y = b ∧ Cross c ms (f i) x y) := by
  induction ms generalizing c with
  | nil =>
    refine ⟨[],trivial,fun _ => rfl,fun _ => ⟨0, by simp [pos,run]⟩,?_⟩
    simp [Cross]
  | cons m ms ih =>
    obtain ⟨zs,hz,freq,boards,edges⟩ := ih _ leg.2 valid.2
    by_cases hit : ∃ i, m.1 = f i
    · obtain ⟨i,hi⟩ := hit
      have unique (j : Fin k) (eq : f j = f i) : j = i := by
        by_cases lt : i < j
        · have := order i j lt; omega
        by_cases gt : j < i
        · have := order j i gt; omega
        omega
      have dst : m.2 ∈ B := by
        have h : place c m.1 m.2 (f i) ∈ B := by
          cases ms with | nil => exact valid.2 i | cons _ _ => exact valid.2.1 i
        simpa [place,hi] using h
      have update : σ ∘ place c m.1 m.2 ∘ f = place (σ ∘ c ∘ f) i (σ m.2) := by
        funext j
        by_cases hj : j = i
        · simp [hj,hi,place]
        · have ne : f j ≠ f i := fun h => hj (unique j h)
          simp [place,hi,hj,ne]
      have step : Legal (σ ∘ c ∘ f) (i,σ m.2) := by
        refine ⟨fun eq => leg.1.1 (hi ▸ inj _ _ (valid.1 i) dst eq), ?_⟩
        intro j hj
        have cleared := leg.1.2 (f j) (hi ▸ order j i hj)
        rw [hi] at cleared
        exact ⟨fun eq => cleared.1 (inj _ _ (valid.1 j) (valid.1 i) eq),
          fun eq => cleared.2 (inj _ _ (valid.1 j) dst eq)⟩
      rw [update] at hz boards edges
      refine ⟨(i,σ m.2)::zs,⟨step,hz⟩,?_,?_,?_⟩
      · intro j
        by_cases eq : j=i
        · subst j; simpa [movesOf,List.countP_cons,hi] using freq i
        · have ne : f i ≠ f j := fun e => eq (unique j e.symm)
          simpa [movesOf,List.countP_cons,hi,ne,Ne.symm eq] using freq j
      · rintro (_|t)
        · exact ⟨0,rfl⟩
        · obtain ⟨s,h⟩ := boards t
          exact ⟨s+1,h⟩
      · intro j a b g
        rcases cross_cons.mp g with ⟨eq,src⟩|later
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨c (f i),m.2,src,rfl,cross_cons.mpr (.inl ⟨by rw [←hi],rfl⟩)⟩
        · obtain ⟨x,y,l,r,h⟩ := edges j a b later
          exact ⟨x,y,l,r,cross_cons.mpr (.inr h)⟩
    · have update : σ ∘ place c m.1 m.2 ∘ f = σ ∘ c ∘ f := by
        funext i
        have ne : f i ≠ m.1 := fun e => hit ⟨i,e.symm⟩
        simp [place,ne]
      rw [update] at hz boards edges
      refine ⟨zs,hz,?_,?_,?_⟩
      · intro i
        have off : m.1 ≠ f i := fun e => hit ⟨i,e⟩
        simpa [movesOf,List.countP_cons,off] using freq i
      · rintro (_|t)
        · exact ⟨0,rfl⟩
        · exact boards t
      · intro j a b g
        obtain ⟨x,y,l,r,h⟩ := edges j a b g
        exact ⟨x,y,l,r,cross_cons.mpr (.inr h)⟩

private theorem rename_five (B : List (Fin p)) (size : B.length = 5) :
    ∃ σ : Fin p → Fin 5, ∀ a b, a ∈ B → b ∈ B → σ a = σ b → a = b := by
  classical
  let index (a : Fin p) (h : a ∈ B) := (List.mem_iff_get.mp h).choose
  let σ (a : Fin p) := if h : a ∈ B then Fin.cast size (index a h) else (0 : Fin 5)
  refine ⟨σ,?_⟩
  intro a b ha hb eq
  have val := congrArg Fin.val eq
  simp [σ,ha,hb] at val
  have same : index a ha = index b hb := Fin.ext val
  have src : B.get (index a ha) = a := (List.mem_iff_get.mp ha).choose_spec
  have dst : B.get (index b hb) = b := (List.mem_iff_get.mp hb).choose_spec
  exact src.symm.trans ((congrArg B.get same).trans dst)

variable {c : Board n p} {ms : List (Move n p)}

private def Eligible (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ ¬HasPair c ms d

theorem local_five (test : FiveTest) (leg : LegalPath c ms)
    (B : List (Fin p)) (size : B.length = 5)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (free : ∀ d ∈ ds, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ ¬HasPair c ms d)
    (within : ∀ d ∈ ds, ∀ a ∈ itinerary d c ms, a ∈ B) :
    ds.length ≤ 10 := by
  by_cases ok : ds.length ≤ 10
  · exact ok
  exfalso
  let xs := ds.take 11
  have len : xs.length = 11 := List.length_take_of_le (by omega)
  let f (i : Fin 11) := xs.get (Fin.cast len.symm i)
  have ord : ∀ i j, i < j → f i < f j :=
    fun _ _ h => Essential.order_get xs sorted.take _ _ h
  have mem (i : Fin 11) : f i ∈ ds := List.mem_of_mem_take (List.get_mem _ _)
  obtain ⟨σ,inj⟩ := rename_five B size
  have valid : Throughout (fun u => ∀ i, u (f i) ∈ B) c ms := by
    apply throughout_of_prefixes
    intro as bs h i
    exact within _ (mem i) _ (h ▸ at_cut_mem _ c as bs)
  obtain ⟨zs,legal,counts,boards,edges⟩ := project f ord B σ inj c ms leg valid
  apply test _ zs legal
  · intro i
    rw [counts]
    exact ⟨(free _ (mem i)).1,(free _ (mem i)).2.1⟩
  intro i a b e
  obtain ⟨x,y,rfl,rfl,cross⟩ := edges i a b e
  obtain ⟨t,h⟩ := clear_of_cross leg (free _ (mem i)).2.2 cross
  obtain ⟨s,eq⟩ := boards t
  have src : x ∈ B := by
    obtain ⟨as,bs,hm,hx⟩ := cross
    exact within _ (mem i) _ (by rw [hm,←hx]; exact at_cut_mem _ c as _)
  have dst : y ∈ B := by
    obtain ⟨as,bs,hm,hx⟩ := cross
    have hy := at_cut_mem (f i) c (as ++ [(f i,y)]) bs
    simp [run_append,run,place] at hy
    exact within _ (mem i) _ (by rw [hm]; exact hy)
  refine ⟨s,fun j le => ?_⟩
  rw [eq]
  have atPeg : pos c ms t (f j) ∈ B :=
    within _ (mem j) _ (List.mem_of_getElem? (look c ms (f j) t))
  have small : f j ≤ f i := by
    rcases Nat.eq_or_lt_of_le le with same | lt
    · exact Nat.le_of_eq (congrArg (fun x => (f x).val) (Fin.ext same))
    · exact Nat.le_of_lt (ord j i lt)
  exact ⟨fun bad => (h _ small).1 (inj _ _ atPeg src bad),
         fun bad => (h _ small).2 (inj _ _ atPeg dst bad)⟩

private def Local (c : Board n p) (ms : List (Move n p)) (r : Nat)
    (w : Nat → Nat) (K : Nat) :=
  ∀ (B : List (Fin p)), B.Nodup → B.length = r →
    ∀ (ds : List (Fin n)), ds.Pairwise (· < ·) →
      (∀ d ∈ ds, Eligible c ms d) →
      (∀ d ∈ ds, ∀ a ∈ itinerary d c ms, a ∈ B) →
      (ds.map (fun d => w (movesOf [d] ms))).sum ≤ K

private theorem omit_one {r K : Nat} {w : Nat → Nat} (h : Local c ms r w K) :
    Local c ms (r+1) (fun m => (r-m) * w m) ((r+1)*K) := by
  intro B nd size ds sorted good safe
  have cut : ∀ a ∈ B, ((ds.filter (fun d => decide (a ∉ itinerary d c ms))).map
      (fun d => w (movesOf [d] ms))).sum ≤ K := by
    intro a ha
    refine h (B.erase a) (nd.erase a) (by rw [List.length_erase_of_mem ha,size]; omega)
      _ (sorted.filter _) (fun d hd => good _ (List.mem_filter.mp hd).1) ?_
    intro d hd b hb
    obtain ⟨mem,absent⟩ := List.mem_filter.mp hd
    exact nd.mem_erase_iff.mpr ⟨fun eq => (of_decide_eq_true absent) (eq ▸ hb),
      safe _ mem _ hb⟩
  have high := sum_omit_in_place c ms B nd ds (fun d => w (movesOf [d] ms)) K cut
  simpa only [size,Nat.add_sub_add_right] using high

/-- After two omissions each two-move disk is counted at least 12 times
and each three-move disk at least 6 times. -/
theorem seven_nonowners (test : FiveTest) {c : Board n 7} {ms : List (Move n 7)}
    (leg : LegalPath c ms) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (good : ∀ d ∈ ds, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ ¬HasPair c ms d) :
    (ds.map (fun d => 4 - movesOf [d] ms)).sum ≤ 70 := by
  have h : Local c ms 5 (fun _ => 1) 10 := by
    intro B _ size xs ord free safe
    have eq : (xs.map (fun _ => 1)).sum = xs.length := by
      clear ord free safe
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih,Nat.add_comm]
    exact eq ▸ local_five test leg B size xs ord free safe
  have high := omit_one (omit_one h) (List.finRange 7)
    ((Grosu.ranks_sorted 7).imp (fun h => Fin.ne_of_lt h)) (by simp) ds sorted good
    (fun _ _ a _ => List.mem_iff_get.mpr ⟨a.cast (by simp),by simp⟩)
  have eq (xs : List (Fin n)) (ok : ∀ d ∈ xs, Eligible c ms d) :
      (xs.map (fun d => (6 - movesOf [d] ms) * ((5 - movesOf [d] ms) * 1))).sum =
        6 * (xs.map (fun d => 4 - movesOf [d] ms)).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      obtain ⟨lo,hi,_⟩ := ok d List.mem_cons_self
      have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.sum_cons,tail,Nat.mul_add]
      rcases (show movesOf [d] ms = 2 ∨ movesOf [d] ms = 3 by omega) with e|e <;> rw [e] <;> omega
  rw [eq _ good] at high
  omega

theorem seven_weight (test : FiveTest) : WeightBound 7 (fun m => 4-m) 133 := by
  classical
  intro n c ms leg live
  let own (d : Fin n) := decide (HasPair c ms d)
  let rest (d : Fin n) := decide (movesOf [d] ms ≤ 3 ∧ ¬HasPair c ms d)
  let ds := List.finRange n
  have pairs := Detour.owner_count (c:=c) (ms:=ms) (p:=6) (ds.filter own)
    ((Grosu.ranks_sorted n).filter own) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [show IntervalBound.tri 6 = 21 by decide] at pairs
  have non := seven_nonowners test leg (ds.filter rest) ((Grosu.ranks_sorted n).filter rest)
    (fun d hd => by
      have a : movesOf [d] ms ≤ 3 ∧ ¬HasPair c ms d := of_decide_eq_true (List.mem_filter.mp hd).2
      exact ⟨two_of_no_pair leg a.2 (live d) a.1,a⟩)
  have account (xs : List (Fin n)) :
      (xs.map (fun d => 4-movesOf [d] ms)).sum ≤ 3*(xs.filter own).length +
        ((xs.filter rest).map (fun d => 4-movesOf [d] ms)).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      have := live d
      by_cases a : HasPair c ms d <;> by_cases b : movesOf [d] ms ≤ 3 <;>
        simp [List.filter_cons,own,rest,a,b] at ih ⊢ <;> omega
  exact Nat.le_trans (account ds) (by omega)

theorem seven_line (test : FiveTest) (n : Nat) :
    EssentialLowerBound n 7 (4*n-133) :=
  line_of_weight (seven_weight test) n

theorem seven_cell (test : FiveTest) (e : Nat) (room : e ≤ 70) :
    EssentialLowerBound (56+e) 7 (91+4*e) ∧ ChangingPath (56+e) 7 (91+4*e) ∧
    distance 4 (56+e) = 351+16*e := by
  have low := seven_line test (56+e)
  rw [show 4*(56+e)-133=91+4*e by omega] at low
  have fit : e ≤ width 4 4 := by simpa [width] using room
  refine ⟨low,?_,?_⟩
  · have up := offset_upper 3 e fit
    change ChangingPath (56+e) 7 (112+4*e-21) at up
    rwa [show 112+4*e-21 = 91+4*e by omega] at up
  · have eq := same_cell 4 4 e (91+4*e) fit (by simpa [start] using low)
      (by simp [cost,base]; omega)
    simpa [start,cost,base] using eq

theorem seven_through_126 (test : FiveTest) (n : Nat) (room : n ≤ 126) :
    Plan 4 n (distance 4 n) ∧ (∀ f, Plan 4 n f → distance 4 n ≤ f) ∧
    TowerLowerBound n 7 (distance 4 n) := by
  refine ⟨?_,fun f plan => (distance_spec 4 n).2 _ plan.transfer,tower_lower 4 n⟩
  by_cases h : n ≤ 56
  · obtain ⟨l,e,rfl,fit,eq⟩ := optimal_through_cubic 4 n h
    rw [eq]
    exact cell_plan 4 l e fit
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 56 ≤ n by omega)
  rw [(seven_cell test e (by omega)).2.2]
  simpa [start,cost,base] using cell_plan 4 4 e (by simp [width]; omega)

end Hanoi.ClearPairs
