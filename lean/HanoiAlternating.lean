import HanoiParkingExtension

/-! Repeated clearings with three outer pegs. The other i pegs are fixed.
An observation allows only one outer peg. All pegs can be used in a leg.
The direction of each leg can be freely renamed. -/
namespace Hanoi.Alternating
open Replay Propagation SlotCapacity

abbrev State (i n : Nat) := Fin n → Option (Fin i)
variable {i n m s t L : Nat}

def outer (i : Nat) (x : Fin 3) : Fin (i+3) := Fin.natAdd i x

def view (a : State i n) (x : Fin 3) : Board n (i+3) :=
  fun d => match a d with
    | none => outer i x
    | some j => j.castAdd 3

def tower (i n : Nat) : State i n := fun _ => none

@[simp] theorem view_tower (x : Fin 3) :
    view (tower i n) x = fun _ => outer i x := rfl

theorem outside (a : State i n) {x y : Fin 3} (xy : x ≠ y) (d : Fin n) :
    view a x d ≠ outer i y := by
  unfold view
  cases a d <;> simp [outer,Fin.ext_iff] <;> omega

def Leg (a b : State i n) (L : Nat) :=
  ∀ x y : Fin 3, x ≠ y → Reach (view a x) (view b y) L

private def flip (x y z : Fin 3) := if z=x then y else if z=y then x else z

private theorem rename {a b : State i n} {x y : Fin 3}
    (h : Reach (view a x) (view b y) L) (u v : Fin 3) :
    Reach (view a (flip u v x)) (view b (flip u v y)) L := by
  let f := fun z => if z=outer i u then outer i v else if z=outer i v then outer i u else z
  have twice (z) : f (f z) = z := by
    by_cases h : z = outer i u <;> by_cases k : z = outer i v <;>
      simp_all [f] <;> grind
  have inj (j k) (e : f j = f k) : j = k := by simpa only [twice] using congrArg f e
  have acting (c : State i n) (z : Fin 3) : f ∘ view c z = view c (flip u v z) := by
    funext d
    simp only [Function.comp_apply,view]
    cases c d with
    | none =>
      have eq (w : Fin 3) : outer i z = outer i w ↔ z = w := by simp [outer,Fin.ext_iff]
      simp only [f,eq,flip]
      split
      · rfl
      · split <;> rfl
    | some j =>
      have h : j.castAdd 3 ≠ outer i u := by simp [outer,Fin.ext_iff]; omega
      have k : j.castAdd 3 ≠ outer i v := by simp [outer,Fin.ext_iff]; omega
      simp [f,h,k]
  obtain ⟨ms,leg,last,len⟩ := h
  obtain ⟨xs,hx,ex,lx⟩ := rename_pegs f inj _ ms leg
  rw [last,acting,acting] at ex
  rw [acting] at hx
  exact ⟨xs,hx,ex,by omega⟩

/-- One physical segment between distinct outer positions suffices. -/
theorem leg_of {a b : State i n} {x y : Fin 3} (xy : x ≠ y)
    (h : Reach (view a x) (view b y) L) : Leg a b L := by
  intro u v ne
  have fact : ∀ x y u v : Fin 3, x ≠ y → u ≠ v →
      flip (flip x u y) v (flip x u x) = u ∧ flip (flip x u y) v (flip x u y) = v := by decide
  have eq := fact x y u v xy ne
  simpa only [eq.1,eq.2] using rename (rename h x u) (flip x u y) v

inductive Walk {i n : Nat} (a : State i n) : State i n → Nat → Nat → Prop where
  | nil : Walk a a 0 0
  | snoc {b c m s t} : Walk a b m s → Leg b c t → Walk a c (m+1) (s+t)

def Feasible (i n m L : Nat) := ∃ a, Walk (tower i n) a m L

/-- In physical peg names, the three outer labels 0,1,2 correspond to
the initial peg and the last two pegs. The visible outer peg is 0,2,1,2,1,... -/
def visible : Nat → Fin 3
  | 0 => 0
  | j+1 => if j%2=0 then 2 else 1

private theorem changes (j : Nat) : visible j ≠ visible (j+1) := by
  cases j with
  | zero => decide
  | succ j =>
    simp only [visible]
    split <;> split <;> first | decide | omega

/-- The raw paths only require that the other two outer pegs be empty. -/
inductive Physical (i n : Nat) : Nat → Board n (i+3) → Nat → Prop where
  | start : Physical i n 0 (fun _ => outer i 0) 0
  | next {a b m s t} : Physical i n m a s → Reach a b t →
      (∀ d x, x ≠ visible (m+1) → b d ≠ outer i x) →
      Physical i n (m+1) b (s+t)

theorem physical_iff :
    (∃ b, Physical i n m b L) ↔ Feasible i n m L := by
  constructor
  · rintro ⟨b,w⟩
    suffices h : ∃ a, Walk (tower i n) a m L ∧ view a (visible m) = b from
      ⟨h.choose,h.choose_spec.1⟩
    induction w with
    | start => exact ⟨_,.nil,rfl⟩
    | @next a b m s t u v off ih =>
      obtain ⟨d,path,rfl⟩ := ih
      let c : State i n := fun k => if h : (b k).val < i then some ⟨_,h⟩ else none
      have e : view c (visible (m+1)) = b := by
        funext k
        by_cases h : (b k).val < i
        · simp [view,c,h,Fin.ext_iff]
        · let x : Fin 3 := ⟨(b k).val-i,by omega⟩
          have eq : b k = outer i x := by simp [x,outer,Fin.ext_iff]; omega
          have ex : x = visible (m+1) := Classical.byContradiction (fun ne => off k x ne eq)
          simp only [view,c,dif_neg h]
          rw [← ex]
          exact eq.symm
      rw [← e] at v
      exact ⟨c,.snoc path (leg_of (changes m) v),e⟩
  · rintro ⟨a,w⟩
    refine ⟨view a (visible m),?_⟩
    induction w with
    | nil => exact .start
    | @snoc b c j s t w leg ih =>
      exact .next ih (leg _ _ (changes j)) (fun d _ ne => outside c (Ne.symm ne) d)

private theorem join_eq {p j k : Nat} (a : Board j p) (b : Board k p) :
    stack a b = joinRanks a b := by
  funext d
  induction d using Fin.addCases with
  | left d => simp [joinRanks]
  | right d =>
    simp [joinRanks,Nat.not_lt_of_ge (Nat.le_add_right j d.val)]
    congr 1
    apply Fin.ext
    simp
    omega

def extra (a : State i n) : State i (n+1) := joinRanks a (fun _ => none)

theorem extra_view (a : State i n) (x : Fin 3) :
    view (extra a) x = joinRanks (view a x) (fun _ => outer i x) := by
  funext d
  simp only [view,extra,joinRanks]
  by_cases h : d.val < n <;> simp [h]

theorem extra_start (i n : Nat) : extra (tower i n) = tower i (n+1) := by
  funext d
  simp [extra,tower,joinRanks]

/-- Pair two legs. At their common observation a new bottom disk
can move directly from the first outer peg to the last. -/
theorem pair {a b c : State i n} (u : Leg a b s) (v : Leg b c t) :
    Leg (extra a) (extra c) (s+1+t) := by
  apply leg_of (show (0 : Fin 3) ≠ 1 by decide)
  rw [extra_view,extra_view]
  have left := (u 0 2 (by decide)).above_fixed (k := 1) (fun _ => outer i 0)
  have right := (v 2 1 (by decide)).above_fixed (k := 1) (fun _ => outer i 1)
  have one : Reach (stack (view b 2) (fun _ : Fin 1 => outer i 0))
      (stack (view b 2) (fun _ => outer i 1)) 1 := by
    let g : Fin 2 → Fin (i+3) := Fin.cases (outer i 0) (fun _ => outer i 1)
    have step : Reach (n := 1) (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) 1 := by
      refine ⟨[(0,1)],⟨⟨by decide,fun d lt => by omega⟩,trivial⟩,?_,by decide⟩
      funext d
      have : d=0 := by omega
      simp [run,place,this]
    apply ParkingExtension.below step g
    · intro x y h
      have ne : outer i 0 ≠ outer i 1 := by simp [outer,Fin.ext_iff]
      induction x using Fin.cases <;> induction y using Fin.cases <;> simp_all [g,Ne.symm ne] <;> omega
    · intro d x
      induction x using Fin.cases
      · exact outside b (by decide : (2 : Fin 3) ≠ 0) d
      · exact outside b (by decide : (2 : Fin 3) ≠ 1) d
  rw [join_eq,join_eq] at one
  exact (left.trans one).trans right

private theorem peel {a c : State i n} (w : Walk a c (m+1) L) :
    ∃ b s t, Walk a b m s ∧ Leg b c t ∧ L=s+t := by
  cases w with
  | snoc w h => exact ⟨_,_,_,w,h,rfl⟩

theorem half {a c : State i n} (w : Walk a c (2*m) L) :
    Walk (extra a) (extra c) m (L+m) := by
  induction m generalizing c L with
  | zero => cases w; exact .nil
  | succ m ih =>
    rw [Nat.mul_succ] at w
    obtain ⟨b,s,t,u,v,rfl⟩ := peel w
    obtain ⟨d,r,k,x,y,rfl⟩ := peel u
    rw [show r+k+t+(m+1) = (r+m)+(k+1+t) by omega]
    exact .snoc (ih x) (pair y v)

theorem one (w : Feasible i n 1 L) : distance i (n+1) ≤ 2*L+1 := by
  obtain ⟨c,w⟩ := w
  obtain ⟨b,s,t,u,h,rfl⟩ := peel w
  cases u
  obtain ⟨ms,leg,last,len⟩ := h 0 1 (by decide)
  have ev : EvacuationLength n (outer i 0) (outer i 2) ms.length := by
    refine ⟨ms,leg,?_,rfl⟩
    rw [view_tower] at last
    rw [last]
    exact fun d => ⟨outside c (by decide : (1 : Fin 3) ≠ 0) d,
      outside c (by decide : (1 : Fin 3) ≠ 2) d⟩
  have ne : outer i 0 ≠ outer i 2 := by simp [outer,Fin.ext_iff]
  obtain ⟨xs,ok,hx,lx⟩ := tower_from_evacuation ne ev
  have := tower_lower i _ _ _ ne xs ok hx
  omega

/-- An alternating path with 2^r observations produces a genuine
tower transfer. This uses no optimality hypothesis. -/
theorem dyadic (r : Nat) (w : Feasible i n (2^r) L) :
    distance i (n+r+1)+1 ≤ 2*(L+2^r) := by
  induction r generalizing n L with
  | zero => have := one w; simp; omega
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at w
    obtain ⟨c,w⟩ := w
    have y := half w
    rw [extra_start] at y
    have h := ih (n := n+1) ⟨_,y⟩
    rw [show n+1+r=n+(r+1) by omega] at h
    rw [Nat.pow_succ]; omega

private theorem back {a b : State i n} (h : Leg a b t) : Leg b a t :=
  fun x y ne => (h y x (Ne.symm ne)).back

private theorem bounce {a b c : State i n} (w : Walk a b m s) (h : Leg b c t)
    (k : Nat) : ∃ d, Walk a d (m+k) (s+k*t) := by
  induction k generalizing b c m s with
  | zero => simpa using (show ∃ d, Walk a d m s from ⟨b,w⟩)
  | succ k ih =>
    obtain ⟨d,path⟩ := ih (w.snoc h) (back h)
    rw [Nat.succ_mul,show m+k.succ=m+1+k by omega,show s+(k*t+t)=s+t+k*t by omega]
    exact ⟨d,path⟩

theorem shorter {a b : State i n} (w : Walk a b m L) (k : Nat) (le : k ≤ m) :
    ∃ c s, Walk a c k s ∧ s ≤ L := by
  induction w with
  | nil => rw [show k=0 by omega]; exact ⟨_,_,.nil,by omega⟩
  | @snoc b c m s t w h ih =>
    by_cases e : k=m+1
    · subst k; exact ⟨_,_,w.snoc h,by omega⟩
    obtain ⟨d,r,u,v⟩ := ih (by omega)
    exact ⟨_,_,u,by omega⟩

/-- A line below both endpoints is below every intermediate cost.
One can remove an expensive last leg or repeat a cheap one. -/
theorem interpolate {u v A B : Nat} (lo : ∀ L, Feasible i n u L → A+u*B ≤ L)
    (hi : ∀ L, Feasible i n v L → A+v*B ≤ L) (left : u ≤ m) (right : m ≤ v)
    (w : Feasible i n m L) : A+m*B ≤ L := by
  induction m generalizing L with
  | zero => rw [show u=0 by omega] at lo; exact lo _ w
  | succ m ih =>
    by_cases e : u=m+1
    · subst u; exact lo _ w
    obtain ⟨c,w⟩ := w
    obtain ⟨b,s,t,x,y,rfl⟩ := peel w
    rw [Nat.succ_mul]
    by_cases big : B ≤ t
    · have := ih (by omega) (by omega) ⟨_,x⟩; omega
    obtain ⟨d,z⟩ := bounce (x.snoc y) (back y) (v-(m+1))
    have eq : m+1+(v-(m+1))=v := by omega
    rw [eq] at z
    have hb := hi _ ⟨_,z⟩
    have cost := Nat.mul_le_mul_left (v-(m+1)) (show t ≤ B by omega)
    have p := congrArg (· * B) eq
    simp only [Nat.add_mul,Nat.one_mul] at p
    omega

/-- Budgets of the proposed form. The leading u disks move once as
a tower on all available pegs. The three-peg block moves m times. -/
inductive Blocks (m : Nat) : Nat → Nat → Nat → Prop where
  | last (n : Nat) : Blocks m 0 n (m * distance 0 n)
  | next {i n s : Nat} (u : Nat) : Blocks m i n s →
      Blocks m (i+1) (u+n) (distance (i+1) u+s)

def parked (u : Nat) (a : State i n) : State (i+1) (u+n) :=
  joinRanks (fun _ => some 0) (fun d => (a d).map Fin.succ)

private theorem parked_view (u : Nat) (a : State i n) (x : Fin 3) :
    view (parked u a) x = stack (fun _ : Fin u => 0) (Fin.succ ∘ view a x) := by
  rw [join_eq]
  funext d
  by_cases h : d.val < u
  · simp [view,parked,joinRanks,h]; rfl
  · simp only [view,parked,joinRanks,dif_neg h,Function.comp_apply]
    cases a ⟨d.val-u,by omega⟩ with
    | none => simp [outer,Fin.ext_iff]; omega
    | some j => rfl

private theorem lift_leg (u : Nat) {a b : State i n} (h : Leg a b L) :
    Leg (parked u a) (parked u b) L := by
  intro x y ne
  rw [parked_view,parked_view]
  exact ParkingExtension.below (h _ _ ne) Fin.succ (fun _ _ e => Fin.succ_inj.mp e) _
    (fun _ _ => by simp [Fin.ext_iff])

private theorem begin_park (u : Nat) (x : Fin 3) :
    Reach (view (tower (i+1) (u+n)) x) (view (parked u (tower i n)) x)
      (distance (i+1) u) := by
  rw [view_tower,parked_view,join_eq,view_tower]
  have eo : Fin.succ (outer i x) = outer (i+1) x := by simp [outer,Fin.ext_iff]; omega
  have eq : joinRanks (j := u) (k := n) (fun _ => outer (i+1) x)
      (fun _ => outer (i+1) x) = fun _ => outer (i+1) x := by
    funext d; simp [joinRanks]
  have path := ((distance_spec (i+1) u).1 (outer (i+1) x) 0).above_fixed
    (fun _ : Fin n => outer (i+1) x)
  rw [eq] at path
  simpa only [Function.comp_def,eo] using path

private theorem prepend {a b c : State i n} (pos : 0 < m)
    (h : ∀ x, Reach (view a x) (view b x) s) (w : Walk b c m t) :
    Walk a c m (s+t) := by
  induction w with
  | nil => omega
  | @snoc b' c m l k w leg ih =>
    cases m with
    | zero =>
      cases w
      rw [Nat.zero_add k,← Nat.zero_add (s+k)]
      exact .snoc .nil (fun x y ne => (h x).trans (leg x y ne))
    | succ j => rw [← Nat.add_assoc]; exact .snoc (ih (by omega)) leg

theorem upper (pos : 0 < m) (b : Blocks m i n L) : Feasible i n m L := by
  induction b with
  | last n =>
    suffices h : Walk (tower 0 n) (tower 0 n) m (m * distance 0 n) from ⟨_,h⟩
    clear pos
    induction m with
    | zero => rw [Nat.zero_mul]; exact .nil
    | succ m ih =>
      rw [Nat.succ_mul]
      exact .snoc ih (fun x y _ => (distance_spec 0 n).1 _ _)
  | @next i n s u b ih =>
    obtain ⟨a,w⟩ := ih
    have lift {a b : State i n} {m t} (walk : Walk a b m t) :
        Walk (parked u a) (parked u b) m t := by
      induction walk with
      | nil => exact .nil
      | snoc _ h ih => exact .snoc ih (lift_leg u h)
    exact ⟨_,prepend pos (begin_park u) (lift w)⟩

/-- The initial sizes and costs of the blocks with four or more pegs. -/
def count : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, l => count i l + start (i+1) l

def bill : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, l => bill i l + base (i+1) l

theorem knots (i l : Nat) :
    start i (l+1) = count i l + l + 1 ∧
    base i (l+1) + 1 = 2 * (bill i l + 2^l) := by
  induction i with
  | zero =>
    have := Nat.two_pow_pos l
    simp only [count,bill,start,base,Nat.pow_succ]
    omega
  | succ i ih =>
    rw [start,base,count,bill]
    omega

theorem count_mono (i l : Nat) : count i l ≤ count i (l+1) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [count,count,next_start]; omega

private theorem construct (i l k m x : Nat) (room : count i l+x ≤ count i (l+1)) :
    ∃ L, Blocks m i (count i l+x+k) L ∧ L ≤ bill i l+2^l*x+m*(2^k-1) := by
  induction i generalizing x with
  | zero =>
    have low := (distance_spec 0 k).2 _ (Plan.three k).transfer
    have x0 : x=0 := by simp [count] at room; omega
    simp only [count,bill,x0,Nat.add_zero,Nat.zero_add,Nat.mul_zero]
    exact ⟨_,.last k,Nat.mul_le_mul_left _ low⟩
  | succ i ih =>
    let a := min x (width (i+1) l)
    let b := x-a
    have eq : x=a+b := by dsimp [b,a]; omega
    rw [count,count,next_start] at room
    have fit : count i l+b ≤ count i (l+1) := by have := count_mono i l; dsimp [b,a]; omega
    obtain ⟨L,bl,pay⟩ := ih b fit
    have h := (distance_spec _ _).2 _ (cell_plan (i+1) l a (Nat.min_le_right ..)).transfer
    rw [cost] at h
    rw [count,bill,eq,Nat.mul_add,
      show count i l+start (i+1) l+(a+b)+k = (start (i+1) l+a)+(count i l+b+k) by omega]
    exact ⟨_,.next _ bl,by omega⟩

/-- At a dyadic endpoint one exact transfer size suffices for this support. -/
private theorem endpoint (l r x : Nat)
    (e : n+r=count i l+l+x)
    (fs : Plan i (n+r+1) (distance i (n+r+1)))
    (w : Feasible i n (2^r) L) :
    bill i l + 2^l*(x+1) ≤ L+2^r := by
  have pay := plan_support i (l+1) fs
  have h := dyadic r w
  have eq : n+r+1 = start i (l+1)+x := by have := knots i l; omega
  rw [eq] at h
  rw [eq,Nat.mul_add,Nat.pow_succ] at pay
  rw [Nat.mul_add,Nat.mul_one]
  have u : 2^l*2*x = 2*(2^l*x) := by ac_rfl
  rw [u] at pay
  have := knots i l
  omega

private theorem get_level (i n r : Nat) :
    ∃ l x, n = count i l+x+(l-r) ∧ count i l+x ≤ count i (l+1) := by
  by_cases pos : i=0
  · subst i; exact ⟨r+n,0,by simp [count]; omega,by simp [count]⟩
  have z : count i 0=0 := by
    have h := (knots i 0).1
    rw [(early_levels i).1] at h
    omega
  induction n with
  | zero => exact ⟨0,0,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨l,x,eq,fit⟩ := ih
    by_cases room : count i l+x+1 ≤ count i (l+1)
    · exact ⟨l,x+1,by omega,by omega⟩
    by_cases e : l < r
    · have : count i (l+1)+1 ≤ count i (l+1+1) := by
        cases i with
        | zero => contradiction
        | succ i =>
          rw [count,count,next_start (i+1) (l+1)]
          have := count_mono i (l+1)
          have positive := width_pos (i+1) (l+1)
          omega
      exact ⟨l+1,1,by omega,by omega⟩
    exact ⟨l+1,0,by omega,by simpa using count_mono i (l+1)⟩

/-- A cheapest legal path realizes one of the proposed block budgets.
Conversely each such budget is attainable by upper. -/
def Exact (i n m : Nat) : Prop :=
  ∃ s, Blocks m i n s ∧ Feasible i n m s ∧
    (∀ L, Feasible i n m L → s ≤ L) ∧ (∀ t, Blocks m i n t → s ≤ t)

private theorem scaled {l r k : Nat} (e : l=r+k) :
    2^r*(2^k-1)+2^r = 2^l := by
  rw [e,Nat.pow_add,← Nat.mul_succ]
  have h := Nat.two_pow_pos k
  congr 1
  omega

/-- Only one or two exact tower sizes are used to certify a given cell. -/
theorem at_level {l r x : Nat} (left : 2^r ≤ m) (right : m ≤ 2^(r+1))
    (size : n=count i l+x+(l-r)) (room : count i l+x ≤ count i (l+1))
    (first : Plan i (n+min l r+1) (distance i (n+min l r+1)))
    (second : r < l → 2^r < m → Plan i (n+(r+1)+1) (distance i (n+(r+1)+1))) :
    Exact i n m := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos r) left
  obtain ⟨s,b,top⟩ := construct i l (l-r) m x room
  rw [← size] at b
  suffices low : ∀ L, Feasible i n m L → s ≤ L from
    ⟨s,b,upper pos b,low,fun t y => low _ (upper pos y)⟩
  intro L w
  apply Nat.le_trans top
  by_cases e : l ≤ r
  · rw [Nat.min_eq_left e] at first
    have le := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) e) left
    obtain ⟨c,w⟩ := w
    obtain ⟨d,u,p,v⟩ := shorter w _ le
    have h := endpoint l l x (by omega : n+l=count i l+l+x) first ⟨d,p⟩
    rw [Nat.mul_add,Nat.mul_one] at h
    simp [Nat.sub_eq_zero_of_le e]
    omega
  have lt : r < l := by omega
  rw [Nat.min_eq_right (by omega : r ≤ l)] at first
  have scale := scaled (show l=r+(l-r) by omega)
  have lo : ∀ u, Feasible i n (2^r) u →
      bill i l+2^l*x+2^r*(2^(l-r)-1) ≤ u := by
    intro u z
    have h := endpoint l r x (by omega : n+r=count i l+l+x) first z
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  by_cases eq : 2^r=m
  · subst m; exact lo L w
  apply interpolate lo _ left right w
  intro u z
  have h := endpoint l (r+1) (x+1) (by omega : n+(r+1)=count i l+l+(x+1))
    (second lt (by omega)) z
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.pow_succ 2 r] at h
  rw [Nat.pow_succ 2 r,Nat.mul_right_comm (2^r) 2]
  omega

private theorem dyadic_range (pos : 0 < m) : 2^m.log2 ≤ m ∧ m < 2^(m.log2+1) := by
  exact ⟨Nat.le_of_not_lt (fun e => Nat.lt_irrefl _ ((Nat.log2_lt (by omega : m ≠ 0)).mpr e)),
    (Nat.log2_lt (by omega : m ≠ 0)).mp (by omega)⟩

theorem of_tower_optimality (pos : 0 < m)
    (fs : ∀ w, Plan i w (distance i w)) (n : Nat) : Exact i n m := by
  obtain ⟨left,right⟩ := dyadic_range pos
  obtain ⟨l,x,sz,room⟩ := get_level i n m.log2
  exact at_level left (Nat.le_of_lt right) sz room (fs _) (fun _ _ => fs _)

theorem five (n m : Nat) (pos : 0 < m) : Exact 2 n m :=
  of_tower_optimality pos (fun w => (General.frame_stewart _ w General.five).1) n

theorem six_local (pos : 0 < m) (small : n ≤ 67)
    (fs : ∀ w, w ≤ n+5 → Plan 3 w (distance 3 w)) : Exact 3 n m := by
  obtain ⟨left,right⟩ := dyadic_range pos
  obtain ⟨l,x,sz,room⟩ := get_level 3 n m.log2
  have level : l ≤ 4 := by
    by_cases e : l ≤ 4
    · exact e
    have mono : ∀ a b, a ≤ b → count 3 a ≤ count 3 b := by
      intro a b h
      induction h with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (count_mono ..)
    have a := mono 5 l (by omega)
    have b : count 3 5 = 120 := by simp [count,start]
    omega
  apply at_level left (Nat.le_of_lt right) sz room
  · exact fs _ (by omega)
  · intro h _
    exact fs _ (by omega)

theorem six (cap : FiveCap) (pos : 0 < m) (small : n ≤ 65) : Exact 3 n m :=
  six_local pos (by omega) (fun w h => (six_through_70 cap _ (by omega)).1)

theorem six_plus_two (cap : FiveCap) (pos : 0 < m) (small : n ≤ 67)
    (a : Plan 3 71 (distance 3 71)) (b : Plan 3 72 (distance 3 72)) : Exact 3 n m := by
  apply six_local pos small
  intro w h
  rcases (show w ≤ 70 ∨ w = 71 ∨ w = 72 by omega) with le|rfl|rfl
  · exact (six_through_70 cap _ le).1
  · exact a
  · exact b

end Hanoi.Alternating
