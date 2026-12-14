import HanoiSlotCapacity

/-! A transfer below any fixed arrangement of small disks.
A lower bound for a tower on m+w disks pays for a partial evacuation
of m disks if w disks can be transferred on the free pegs. -/
namespace Hanoi.ParkingExtension
open Replay Propagation EssentialShadows SlotCapacity

variable {p q m w L g : Nat}

private theorem join_eq (c : Board m p) (v : Board w p) :
    stack c v = joinRanks c v := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [joinRanks]
  | right i =>
    simp [joinRanks,Nat.not_lt_of_ge (Nat.le_add_right m i.val)]
    congr 1
    apply Fin.ext
    simp
    omega

/-- Replay a smaller board on any embedded set of free pegs. -/
theorem below {u v : Board w q} (mid : Reach u v g)
    (f : Fin q → Fin p) (inj : ∀ a b, f a = f b → a = b)
    (c : Board m p) (free : ∀ i a, c i ≠ f a) :
    Reach (stack c (f ∘ u)) (stack c (f ∘ v)) g := by
  obtain ⟨ms,leg,rfl,h⟩ := mid
  suffices path : Reach (stack c (f ∘ u)) (stack c (f ∘ run u ms)) ms.length from
    path.weaken h
  clear h
  induction ms generalizing u with
  | nil => exact Reach.refl _
  | cons a ms ih =>
    obtain ⟨d,b⟩ := a
    have good : Legal (f ∘ u) (d,f b) := by
      refine ⟨fun e => leg.1.1 (inj _ _ e),fun i lt => ?_⟩
      have pair := leg.1.2 i lt
      exact ⟨fun e => pair.1 (inj _ _ e),fun e => pair.2 (inj _ _ e)⟩
    have step : Reach (stack c (f ∘ u)) (stack c (f ∘ place u d b)) 1 := by
      refine ⟨[(Fin.natAdd m d,f b)],⟨(legal_right ..).mpr
        ⟨good,fun i => ⟨free _ _,free _ _⟩⟩,trivial⟩,?_,by simp⟩
      have eq : place (f ∘ u) d (f b) = f ∘ place u d b := by
        funext i
        by_cases h : i = d <;> simp [place,h]
      simp [run,place_right,eq]
    exact (step.trans (ih (u := place u d b) leg.2)).weaken (by simp; omega)

/-- The first and last stages are mirror images. The intervening tower
uses the free pegs including the original source and a second free peg. -/
theorem extend (f : Fin q → Fin p) (inj : ∀ a b, f a = f b → a = b)
    {a b : Fin q} (ne : a ≠ b) {c : Board m p}
    (prep : Reach (fun _ => f a) c L) (free : ∀ i j, c i ≠ f j)
    (mid : Reach (n := w) (fun _ => a) (fun _ => b) g)
    {H : Nat} (low : TowerLowerBound (m+w) p H) : H ≤ 2*L+g := by
  have first := prep.above_fixed (k := w) (fun _ => f a)
  have last := (prep.reflect_to (V := f b)
    (fun i => ⟨free i a,free i b⟩)).above_fixed (k := w) (fun _ => f b)
  have middle := below mid f inj c free
  rw [join_eq,join_eq] at middle
  have eq (t : Fin p) :
      joinRanks (j := m) (k := w) (fun _ => t) (fun _ => t) = fun _ => t := by
    funext i
    simp [joinRanks]
  rw [eq] at first last
  obtain ⟨xs,leg,finish,count⟩ := (first.trans middle).trans last
  have := low _ _ (fun e => ne (inj _ _ e)) xs leg finish
  omega

/-- Remove the known middle transfer from any supporting line for the
tower distance. Here i+3 is the total peg count and j+3 is the free count. -/
theorem support {i j d K : Nat} (low : ∀ n, d*n ≤ distance i n + K)
    (f : Fin (j+3) → Fin (i+3)) (inj : ∀ a b, f a = f b → a = b)
    {a : Fin (j+3)} {c : Board m (i+3)}
    (prep : Reach (fun _ => f a) c L) (free : ∀ t b, c t ≠ f b) (l : Nat) :
    d*m + d*start j l ≤ 2*L + base j l + K := by
  let b : Fin (j+3) := if a = 0 then 1 else 0
  have ne : a ≠ b := by
    by_cases h : a = 0
    · simp [b,h]
    · simp [b,h]
  have mid : Towers j (start j l) (base j l) := by
    simpa [cost] using (cell_plan j l 0 (Nat.zero_le _)).transfer
  have step := extend f inj ne prep free (mid a b) (tower_lower i _)
  have bound := low (m+start j l)
  rw [Nat.mul_add] at bound
  omega

/-- For six pegs the externally checked cap gives a line at every size. -/
theorem six_line (cap : FiveCap) (n : Nat) : 16*n ≤ distance 3 n + 351 := by
  have weight : WeightBound 6 (fun m => 4-m) 85 := fourth_weight_of_cap 1 cap
  have h := same_size 3 (line_of_weight (a := 4) weight n)
  omega

/-- Park the smaller disks on two pegs. Ten larger disks suffice to
get the sharp slope-eight line on the interval from 25 to 55. -/
theorem six_two (cap : FiveCap)
    (f : Fin 4 → Fin 6) (inj : ∀ a b, f a = f b → a = b)
    {a : Fin 4} {c : Board m 6}
    (prep : Reach (fun _ => f a) c L) (free : ∀ t b, c t ≠ f b) :
    8*m ≤ L+120 := by
  have hit := support (j := 1) (six_line cap) f inj prep free 4
  simp [start,base] at hit
  omega

/-- Sum a function over the parking stages on j+4 through j+q+3 pegs. -/
def stages (j : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | q+1 => stages j h q + h (j+q+1)

private theorem split_stages (j q l : Nat) :
    start (j+q) (l+1) = stages j (fun i => start i l) q + start j (l+1) ∧
    base (j+q) (l+1) = 2*stages j (fun i => base i l) q + base j (l+1) := by
  induction q with
  | zero => simp [stages]
  | succ q ih =>
    rw [← Nat.add_assoc, start, base, stages, stages]
    constructor <;> omega

/-- Only one tower size needs to be optimal to obtain this line.
The shifted size adds the lower endpoint on the free pegs. -/
theorem aligned {j q : Nat} (l : Nat)
    (f : Fin (j+3) → Fin (j+q+3)) (inj : ∀ a b, f a = f b → a = b)
    {a : Fin (j+3)} {c : Board m (j+q+3)}
    (prep : Reach (fun _ => f a) c L) (free : ∀ t b, c t ≠ f b)
    (opt : Plan (j+q) (m+start j (l+1)) (distance (j+q) (m+start j (l+1)))) :
    stages j (fun i => base i l) q + 2^l*m ≤ L + 2^l*stages j (fun i => start i l) q := by
  let b : Fin (j+3) := if a = 0 then 1 else 0
  have ne : a ≠ b := by
    by_cases h : a = 0 <;> simp [b,h]
  have mid : Towers j (start j (l+1)) (base j (l+1)) := by
    simpa [cost] using (cell_plan j (l+1) 0 (Nat.zero_le _)).transfer
  have step := extend f inj ne prep free (mid a b) (tower_lower (j+q) _)
  have pay := plan_support _ (l+1) opt
  obtain ⟨s,v⟩ := split_stages j q l
  rw [s,v,Nat.mul_add,Nat.mul_add,Nat.pow_succ] at pay
  simp only [Nat.mul_right_comm (2^l) 2] at pay
  omega

/-- Five pegs, two allowed destinations. All slopes are unconditional. -/
theorem five_two (l : Nat)
    (f : Fin 3 → Fin 5) (inj : ∀ a b, f a = f b → a = b)
    {a : Fin 3} {c : Board m 5}
    (prep : Reach (fun _ => f a) c L) (free : ∀ t b, c t ≠ f b) :
    base 1 l + base 2 l + 2^l*m ≤ L + 2^l*(start 1 l + start 2 l) := by
  simpa only [stages,Nat.zero_add] using aligned (j := 0) (q := 2) l f inj prep free
    (General.frame_stewart 2 _ General.five).1

/-- Two prescribed destinations are named explicitly. The other three
pegs are used to transfer a large tower in the lower bound. -/
def Park (m : Nat) (A B C : Fin 5) (L : Nat) : Prop :=
  ∃ v : Board m 5, Reach (fun _ => A) v L ∧ ∀ i, v i = B ∨ v i = C

private theorem two_cells (m : Nat) :
    ∃ l x y, x ≤ width 2 l ∧ y ≤ width 1 l ∧
      m = (start 2 l+x) + (start 1 l+y) := by
  induction m with
  | zero => exact ⟨0,0,0,Nat.zero_le _,Nat.zero_le _,by simp [start]⟩
  | succ m ih =>
    obtain ⟨l,x,y,hx,hy,size⟩ := ih
    by_cases h : x < width 2 l
    · exact ⟨l,x+1,y,h,hy,by omega⟩
    by_cases k : y < width 1 l
    · exact ⟨l,x,y+1,hx,k,by omega⟩
    refine ⟨l+1,1,0,width_pos _ _,Nat.zero_le _,?_⟩
    rw [next_start,next_start]
    omega

/-- Park two consecutive blocks, fixing the first on B while moving the second to C. -/
theorem two_plan {u v s t : Nat}
    (f : Fin 3 → Fin 5) (inj : ∀ a b, f a = f b → a = b)
    (a : Fin 3) (B C : Fin 5) (ne : B ≠ C) (off : ∀ i, B ≠ f i ∧ C ≠ f i)
    (first : Plan 2 u s) (second : Plan 1 v t) :
    Park (u+v) (f a) B C (s+t) := by
  let g : Fin 4 → Fin 5 := Fin.cases C f
  have embed : ∀ i j, g i = g j → i = j := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · intro h
      exact False.elim ((off _).2 h)
    · intro h
      exact False.elim ((off _).2 h.symm)
    · intro h
      exact congrArg Fin.succ (inj _ _ h)
  have free : ∀ j, B ≠ g j := by
    intro j
    induction j using Fin.cases with
    | zero => exact ne
    | succ j => exact (off j).1
  have pre := (first.transfer (f a) B).above_fixed (k := v) (fun _ => f a)
  have mid := below (second.transfer a.succ 0) g embed
    (fun _ : Fin u => B) (fun _ => free)
  rw [join_eq,join_eq] at mid
  have eq : joinRanks (j := u) (k := v) (fun _ => f a) (fun _ => f a) =
      fun _ => f a := by funext i; simp [joinRanks]
  rw [eq] at pre
  refine ⟨joinRanks (j := u) (k := v) (fun _ => B) (fun _ => C),
    pre.trans mid,fun i => ?_⟩
  simp only [joinRanks]
  split <;> simp

/-- Exact distance for parking a five-peg tower on two designated pegs.
The minimum is attained by two consecutive FS transfers, first on five
pegs and then on four. Both the construction and lower bound are legal
path statements. No externally checked cap is required. -/
theorem five_parking_exact (m : Nat)
    (f : Fin 3 → Fin 5) (inj : ∀ a b, f a = f b → a = b)
    (a : Fin 3) (B C : Fin 5) (ne : B ≠ C) (off : ∀ i, B ≠ f i ∧ C ≠ f i) :
    ∃ u v s t, m = u+v ∧ Plan 2 u s ∧ Plan 1 v t ∧
      Park m (f a) B C (s+t) ∧ ∀ L, Park m (f a) B C L → s+t ≤ L := by
  obtain ⟨l,x,y,hx,hy,rfl⟩ := two_cells m
  have p := cell_plan 2 l x hx
  have q := cell_plan 1 l y hy
  refine ⟨_,_,_,_,rfl,p,q,two_plan f inj a B C ne off p q,?_⟩
  rintro L ⟨v,reach,last⟩
  have h := five_two l f inj reach (by
    intro i j
    rcases last i with eq|eq
    · rw [eq]; exact (off j).1
    · rw [eq]; exact (off j).2)
  simp only [Nat.mul_add] at h
  unfold cost
  omega

end Hanoi.ParkingExtension
