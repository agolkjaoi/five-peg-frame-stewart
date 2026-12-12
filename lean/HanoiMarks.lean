import HanoiFourPeg

/-! Farthest-next-use marks on an actual five-peg move list. A genuine use
tests both ends of a large move. At the final board the two evacuation pegs
are tested once more, without inserting or charging a fictitious move. -/
namespace Hanoi

variable {n : Nat}

structure MarkProblem (n : Nat) where
  P : Fin 5
  A : Fin 5
  X : Fin 5
  small : List (Fin n)
  big : List (Fin n)

namespace MarkProblem

variable (g : MarkProblem n)

def Ordered := ∀ d ∈ g.small, ∀ e ∈ g.big, d < e
def Terminal (c : Board n 5) := ∀ d ∈ g.small, c d ≠ g.A ∧ c d ≠ g.X
def Outside (c : Board n 5) := ∃ d ∈ g.small, c d ≠ g.P

def touches (q : Fin 5) (c : Board n 5) (m : Move n 5) : Bool :=
  decide (m.1 ∈ g.big ∧ (c m.1 = q ∨ m.2 = q))

/-- Offsets start at zero. length denotes the virtual final use; length+1
denotes a peg never used, which outranks the virtual use. -/
def nextUse (q : Fin 5) (c : Board n 5) : List (Move n 5) → Nat
  | [] => if q = g.A ∨ q = g.X then 0 else 1
  | (d,t) :: ms => if g.touches q c (d,t) then 0 else
      (nextUse q (place c d t) ms) + 1

private def latest (score : Fin 5 → Nat) : List (Fin 5) → Option (Fin 5)
  | [] => none
  | q :: qs => match latest score qs with
    | none => some q
    | some r => some (if score r ≤ score q then q else r)

private theorem latest_spec (score : Fin 5 → Nat) (qs : List (Fin 5)) :
    match latest score qs with
    | none => qs = []
    | some q => q ∈ qs ∧ ∀ r ∈ qs, score r ≤ score q := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : latest score qs with
    | none => simp [h] at ih; subst qs; simp [latest]
    | some r =>
      simp only [h] at ih
      by_cases better : score r ≤ score q
      · simp only [latest, h, if_pos better]
        refine ⟨List.mem_cons_self, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · omega
        · exact Nat.le_trans (ih.2 _ hu) better
      · simp only [latest, h, if_neg better]
        refine ⟨List.mem_cons_of_mem _ ih.1, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · omega
        · exact ih.2 _ hu

def candidates (c : Board n 5) := (g.small.map c).filter (fun q => decide (q ≠ g.P))
def pick (c : Board n 5) (ms : List (Move n 5)) := latest (fun q => g.nextUse q c ms) (g.candidates c)

theorem pick_spec (c : Board n 5) (ms : List (Move n 5)) (outside : g.Outside c) :
    ∃ q, g.pick c ms = some q ∧ q ≠ g.P ∧ (∃ d ∈ g.small, c d = q) ∧
      ∀ d ∈ g.small, c d ≠ g.P → g.nextUse (c d) c ms ≤ g.nextUse q c ms := by
  have spec := latest_spec (fun q => g.nextUse q c ms) (g.candidates c)
  change (match g.pick c ms with | none => _ | some _ => _) at spec
  cases hit : g.pick c ms with
  | none =>
    simp only [hit] at spec
    obtain ⟨d, mem, ne⟩ := outside
    have hc : c d ∈ g.candidates c :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d,mem,rfl⟩, decide_eq_true ne⟩
    simp [spec] at hc
  | some q =>
    simp only [hit] at spec
    have ⟨hm, hn⟩ := List.mem_filter.mp spec.1
    exact ⟨q,rfl, of_decide_eq_true hn, List.mem_map.mp hm, fun d hd ne =>
      spec.2 _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d,hd,rfl⟩,decide_eq_true ne⟩)⟩

/-- The board at a finite first use clears q and a *different* peg of every
small disk. This includes the terminal pair. -/
theorem clear_at_use (q : Fin 5) (c : Board n 5) (ms : List (Move n 5))
    (order : g.Ordered) (distinct : g.A ≠ g.X) (legal : LegalPath c ms)
    (terminal : g.Terminal (run c ms)) (hit : g.nextUse q c ms ≤ ms.length) :
    ∃ other, q ≠ other ∧ ∀ d ∈ g.small,
      run c (ms.take (g.nextUse q c ms)) d ≠ q ∧ run c (ms.take (g.nextUse q c ms)) d ≠ other := by
  induction ms generalizing c with
  | nil =>
    simp only [List.take_nil,run]
    by_cases h : q = g.A ∨ q = g.X
    · rcases h with rfl | rfl
      · exact ⟨g.X,distinct,terminal⟩
      · exact ⟨g.A,Ne.symm distinct,fun d hd => (terminal d hd).symm⟩
    · simp [nextUse,h] at hit
  | cons m ms ih =>
    obtain ⟨d,t⟩ := m
    by_cases h : g.touches q c (d,t) = true
    · have ⟨large, use⟩ := of_decide_eq_true h
      simp only [nextUse,h,if_true,List.take_zero,run]
      rcases use with a | a
      · subst q; exact ⟨t,legal.1.1,fun i hi => legal.1.2 i (order i hi d large)⟩
      · subst q; exact ⟨c d,Ne.symm legal.1.1,fun i hi => (legal.1.2 i (order i hi d large)).symm⟩
    · simp [nextUse,h] at hit ⊢
      exact ih _ legal.2 terminal hit

private theorem untouched_until_use (q : Fin 5) (hq : q ≠ g.P) (c : Board n 5)
    (ms : List (Move n 5)) (off : Throughout (OffPeg g.P g.big) c ms) :
    EveryStep (ParkingFree g.P (omitPeg g.P q) g.big) c (ms.take (g.nextUse q c ms)) := by
  induction ms generalizing c with
  | nil => simp [EveryStep]
  | cons m ms ih =>
    obtain ⟨d,t⟩ := m
    by_cases h : g.touches q c (d,t) = true
    · simp [nextUse,h,EveryStep]
    · simp only [nextUse,h,if_false,List.take_succ_cons,EveryStep]
      refine ⟨?_, ih _ off.2⟩
      intro big
      have no : ¬ (d ∈ g.big ∧ (c d = q ∨ t = q)) := fun hy => h (decide_eq_true hy)
      have ht : t ≠ g.P := by
        have z : OffPeg g.P g.big (place c d t) := by cases ms with | nil => exact off.2 | cons _ _ => exact off.2.1
        simpa [place] using z d big
      exact ⟨fun e => no ⟨big, Or.inl (omit_inj hq (off.1 d big) e).symm⟩,
        fun e => no ⟨big, Or.inr (omit_inj hq ht e).symm⟩⟩

private theorem disk_moved_if_cleared {p : Nat} (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (cleared : run c ms d ≠ c d) : ∃ m ∈ ms, m.1 = d := by
  apply Classical.byContradiction
  intro h
  exact cleared (run_stationary c d ms (fun m hm eq => h ⟨m,hm,eq⟩))

/-- At a completed greedy interval every initially outside small disk moves
in the strict prefix before the next selection, even for tied next uses. -/
theorem moved_before_reselection (c : Board n 5) (ms : List (Move n 5)) (q : Fin 5)
    (order : g.Ordered) (distinct : g.A ≠ g.X) (legal : LegalPath c ms)
    (terminal : g.Terminal (run c ms)) (last : ∀ d ∈ g.small, c d ≠ g.P →
      g.nextUse (c d) c ms ≤ g.nextUse q c ms)
    (hit : g.nextUse q c ms ≤ ms.length) :
    ∀ d ∈ g.small, c d ≠ g.P → ∃ m ∈ ms.take (g.nextUse q c ms), m.1 = d := by
  intro d hd outside
  have le := last d hd outside
  obtain ⟨_,_,clear⟩ := g.clear_at_use (c d) c ms order distinct legal terminal (Nat.le_trans le hit)
  obtain ⟨m,hm,eq⟩ := disk_moved_if_cleared d c _ (clear d hd).1
  exact ⟨m, List.Sublist.subset (List.take_sublist_take_left le) hm, eq⟩

def outsideCount (c : Board n 5) := g.small.countP (fun d => decide (c d ≠ g.P))

/-- The cutoff called Ca in the manuscript is measured in small-disk moves. -/
structure Limits (n : Nat) where
  bottom : Fin n
  W : Nat
  late : Nat
  K : Nat

def label (lim : Limits n) (spent : Nat) (c : Board n 5) : MarkKind :=
  if c lim.bottom = g.P ∧ lim.W ≤ spent + lim.late ∧ g.outsideCount c ≤ lim.K
  then .designated else .ordinary

def Gate : List (Move n 5) → Prop
  | [] => True
  | m :: _ => m.1 ∈ g.big

private theorem next_gate (q : Fin 5) (c : Board n 5) (ms : List (Move n 5)) :
    g.Gate (ms.drop (g.nextUse q c ms)) := by
  induction ms generalizing c with
  | nil => simp [Gate]
  | cons m ms ih =>
    cases h : g.touches q c m with
    | false => simpa [nextUse,h] using ih (place c m.1 m.2)
    | true => simpa [nextUse,h,Gate] using (of_decide_eq_true h).1

private theorem no_use_safe (q : Fin 5) (c : Board n 5) (ms : List (Move n 5))
    (never : ms.length < g.nextUse q c ms) : q ≠ g.A ∧ q ≠ g.X := by
  induction ms generalizing c with
  | nil =>
    by_cases used : q = g.A ∨ q = g.X
    · simp [nextUse,used] at never
    · exact ⟨fun h => used (Or.inl h),fun h => used (Or.inr h)⟩
  | cons m ms ih =>
    cases h : g.touches q c m <;> simp [nextUse,h] at never
    exact ih _ never

/-- At a gate two distinct pegs other than P are simultaneously clear.
Consequently the outside small disks occupy at most two pegs. -/
def TwoClear (c : Board n 5) := ∃ u v : Fin 5, u ≠ v ∧ u ≠ g.P ∧ v ≠ g.P ∧
  ∀ d ∈ g.small, c d ≠ u ∧ c d ≠ v

private theorem gate_clear (c : Board n 5) (ms : List (Move n 5)) (gate : g.Gate ms)
    (order : g.Ordered) (distinct : g.A ≠ g.X) (ap : g.A ≠ g.P) (xp : g.X ≠ g.P)
    (legal : LegalPath c ms) (off : Throughout (OffPeg g.P g.big) c ms)
    (terminal : g.Terminal (run c ms)) : g.TwoClear c := by
  cases ms with
  | nil => exact ⟨_,_,distinct,ap,xp,terminal⟩
  | cons m ms =>
    have next : OffPeg g.P g.big (place c m.1 m.2) := by
      cases ms with | nil => exact off.2 | cons _ _ => exact off.2.1
    exact ⟨c m.1,m.2,legal.1.1,off.1 _ gate,by simpa [place] using next _ gate,
      fun d hd => legal.1.2 d (order d hd _ gate)⟩

/-- A prefix of this very block clears each initially occupied outside peg
together with a second peg. The witnessing prefix may depend on the peg. -/
def Swept (c : Board n 5) (chunk : List (Move n 5)) := ∀ d ∈ g.small, c d ≠ g.P →
  ∃ pre post other, chunk = pre ++ post ∧ c d ≠ other ∧
    ∀ i ∈ g.small, run c pre i ≠ c d ∧ run c pre i ≠ other

private theorem swept_at_cut (q : Fin 5) (c : Board n 5) (ms : List (Move n 5))
    (order : g.Ordered) (distinct : g.A ≠ g.X) (legal : LegalPath c ms)
    (terminal : g.Terminal (run c ms)) (latestUse : ∀ d ∈ g.small, c d ≠ g.P →
      g.nextUse (c d) c ms ≤ g.nextUse q c ms) (hit : g.nextUse q c ms ≤ ms.length) :
    g.Swept c (ms.take (g.nextUse q c ms)) := by
  intro d hd out
  have le := latestUse d hd out
  obtain ⟨other,ne,clear⟩ := g.clear_at_use (c d) c ms order distinct legal terminal (Nat.le_trans le hit)
  let chunk := ms.take (g.nextUse q c ms)
  let i := g.nextUse (c d) c ms
  exact ⟨chunk.take i, chunk.drop i, other, (List.take_append_drop ..).symm, ne,
    by simpa [chunk,i,List.take_take,Nat.min_eq_left le] using clear⟩

/-- Facts retained at all generated marks, including the last, incomplete block. -/
def Marked (lim : Limits n) (spent : Nat) (c : Board n 5) : List (ParkingBlock n) → Prop
  | [] => True
  | b :: bs => b.kind = g.label lim spent c ∧ g.TwoClear c ∧
    (∃ d ∈ g.small, c d ≠ g.P ∧ b.park = omitPeg g.P (c d)) ∧
    (bs ≠ [] → g.Swept c b.moves) ∧
    Marked lim (spent + movesOf g.small b.moves) (run c b.moves) bs

/-- Fuel accounts for one mark per move and one possible final mark. An
ineligible board or a zero-length real cut yields none rather than silently
accepting an invalid schedule. -/
def build (lim : Limits n) : Nat → Nat → Board n 5 → List (Move n 5) → Option (List (ParkingBlock n))
  | 0, _, _, _ => none
  | fuel+1, spent, c, ms => do
    let q ← g.pick c ms
    let k := g.nextUse q c ms
    if ms.length < k then
      return [⟨omitPeg g.P q,ms,g.label lim spent c⟩]
    else if k = 0 then none
    else
      let pre := ms.take k
      let bs ← build lim fuel (spent + movesOf g.small pre) (run c pre) (ms.drop k)
      return ⟨omitPeg g.P q,pre,g.label lim spent c⟩ :: bs

theorem throughout_parts {A : Board n 5 → Prop} (c : Board n 5) (xs ys : List (Move n 5))
    (h : Throughout A c (xs ++ ys)) : Throughout A c xs ∧ Throughout A (run c xs) ys := by
  induction xs generalizing c with
  | nil =>
    exact ⟨by cases ys with | nil => exact h | cons _ _ => exact h.1, h⟩
  | cons m xs ih =>
    obtain ⟨l,r⟩ := ih _ h.2
    exact ⟨⟨h.1,l⟩,r⟩

theorem build_spec (lim : Limits n) (fuel spent : Nat) (c : Board n 5) (ms : List (Move n 5))
    (enough : ms.length < fuel) (gate : g.Gate ms) (order : g.Ordered)
    (distinct : g.A ≠ g.X) (ap : g.A ≠ g.P) (xp : g.X ≠ g.P)
    (legal : LegalPath c ms) (off : Throughout (OffPeg g.P g.big) c ms)
    (outside : Throughout g.Outside c ms) (terminal : g.Terminal (run c ms)) :
    ∃ bs, g.build lim fuel spent c ms = some bs ∧ parkingMoves bs = ms ∧
      LegalParking g.P g.big c bs ∧ g.Marked lim spent c bs ∧
      lastPark (omitPeg g.P g.A) bs ≠ omitPeg g.P g.A ∧ lastPark (omitPeg g.P g.A) bs ≠ omitPeg g.P g.X := by
  induction fuel generalizing spent c ms with
  | zero => omega
  | succ fuel ih =>
    have present : g.Outside c := by cases ms with | nil => exact outside | cons _ _ => exact outside.1
    obtain ⟨q,pick,qp,⟨d,hd,qd⟩,latestUse⟩ := g.pick_spec c ms present
    have occupied : ∃ i ∈ g.small, c i ≠ g.P ∧ omitPeg g.P q = omitPeg g.P (c i) :=
      ⟨d,hd,qd ▸ qp,congrArg _ qd.symm⟩
    have clear := g.gate_clear c ms gate order distinct ap xp legal off terminal
    let k := g.nextUse q c ms
    have free := g.untouched_until_use q qp c ms off
    by_cases never : ms.length < k
    · have safe := g.no_use_safe q c ms never
      rw [List.take_of_length_le (Nat.le_of_lt never)] at free
      refine ⟨[⟨omitPeg g.P q,ms,g.label lim spent c⟩], ?_, by simp [parkingMoves],
        ⟨legal,off,free,True.intro⟩, ⟨rfl,clear,occupied,by simp,True.intro⟩, ?_, ?_⟩
      · simp [build,pick,show ms.length < g.nextUse q c ms from never]
      · exact fun eq => safe.1 (omit_inj qp ap eq)
      · exact fun eq => safe.2 (omit_inj qp xp eq)
    · have hit : k ≤ ms.length := by omega
      have pos : 0 < k := by
        have clearUse := g.clear_at_use q c ms order distinct legal terminal hit
        obtain ⟨other,_,h⟩ := clearUse
        by_cases z : k = 0
        · change g.nextUse q c ms = 0 at z
          simpa [z,run,qd] using (h d hd).1
        · omega
      let pre := ms.take k
      let tail := ms.drop k
      have split : pre ++ tail = ms := List.take_append_drop ..
      have ⟨hl,hr⟩ := (legalPath_append c pre tail).mp (split ▸ legal)
      have ⟨ol,orr⟩ := throughout_parts c pre tail (split ▸ off)
      have outer := (throughout_parts c pre tail (split ▸ outside)).2
      have term : g.Terminal (run (run c pre) tail) := by simpa only [← run_append, split] using terminal
      obtain ⟨bs,built,parts,valid,marked,safeA,safeX⟩ :=
        ih (spent + movesOf g.small pre) _ tail (by dsimp [tail]; rw [List.length_drop]; omega)
          (g.next_gate q c ms) hr orr outer term
      have nonempty : bs ≠ [] := by intro z; subst bs; exact safeA rfl
      have last_eq (u v : Fin 4) : lastPark u bs = lastPark v bs := by
        cases bs with | nil => contradiction | cons _ _ => rfl
      refine ⟨⟨omitPeg g.P q,pre,g.label lim spent c⟩::bs, ?_, ?_,
        ⟨hl,ol,free,valid⟩, ⟨rfl,clear,occupied,fun _ => g.swept_at_cut q c ms order distinct legal terminal latestUse hit,marked⟩,
        ?_, ?_⟩
      · dsimp only [pre,tail] at built
        simp [build,pick,← show k = g.nextUse q c ms from rfl,never,show k ≠ 0 by omega,built,pre]
      · simp only [parkingMoves,parts,split]
      · exact last_eq _ _ ▸ safeA
      · exact last_eq _ _ ▸ safeX

theorem outside_of_tower_budget (src : Fin 5) (distinct : src ≠ g.P)
    (ms : List (Move n 5)) (legal : LegalPath (fun _ => src) ms)
    (sorted : g.small.Pairwise (· < ·)) (W : Nat) (lower : TowerLowerBound g.small.length 5 W)
    (budget : movesOf g.small ms < W) : Throughout g.Outside (fun _ => src) ms := by
  apply throughout_of_prefixes
  intro pre tail eq
  subst ms
  apply Classical.byContradiction
  intro none
  have full : (run (fun _ => src) pre) ∘ g.small.get = fun _ => g.P := by
    funext i
    apply Classical.byContradiction
    exact fun ne => none ⟨_,List.get_mem _ i,ne⟩
  obtain ⟨replay,hl,he,cost⟩ := project_selected g.small.get
    (fun i j hij => List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt hij)
    (fun d => decide (d ∈ g.small)) (fun i => decide_eq_true (List.get_mem ..))
    (fun _ => src) pre ((legalPath_append ..).mp legal).1
  have bound := lower src g.P distinct replay hl (he.trans full)
  simp only [movesOf,List.countP_append] at budget
  omega

/-- Leading small moves are an auxiliary piece and do not create a mark.
The first actual choice is made at the first large move, or at the terminal
pair if no large move occurs. -/
def schedule (lim : Limits n) (src : Fin 5) (ms : List (Move n 5)) : Option (List (ParkingBlock n)) := do
  let early := ms.takeWhile (fun m => decide (m.1 ∉ g.big))
  let rest := ms.dropWhile (fun m => decide (m.1 ∉ g.big))
  let bs ← g.build lim (rest.length+1) (movesOf g.small early) (run (fun _ => src) early) rest
  return ⟨omitPeg g.P src,early,.auxiliary⟩ :: bs

private theorem leading_parts (ms : List (Move n 5)) :
    (∀ m ∈ ms.takeWhile (fun m => decide (m.1 ∉ g.big)), m.1 ∉ g.big) ∧
      g.Gate (ms.dropWhile (fun m => decide (m.1 ∉ g.big))) := by
  induction ms with
  | nil => simp [Gate]
  | cons m ms ih =>
    by_cases h : m.1 ∈ g.big
    · simp [h,Gate]
    · simpa [h] using ih

theorem schedule_from_tower (lim : Limits n) (src : Fin 5) (ms : List (Move n 5))
    (order : g.Ordered) (sorted : g.small.Pairwise (· < ·)) (distinct : g.A ≠ g.X)
    (sp : src ≠ g.P) (ap : g.A ≠ g.P) (xp : g.X ≠ g.P)
    (legal : LegalPath (fun _ => src) ms) (off : Throughout (OffPeg g.P g.big) (fun _ => src) ms)
    (terminal : g.Terminal (run (fun _ => src) ms))
    (lower : TowerLowerBound g.small.length 5 lim.W) (budget : movesOf g.small ms < lim.W) :
    ∃ early bs, g.schedule lim src ms = some (⟨omitPeg g.P src,early,.auxiliary⟩ :: bs) ∧
      early ++ parkingMoves bs = ms ∧ LegalParking g.P g.big (fun _ => src) (⟨omitPeg g.P src,early,.auxiliary⟩ :: bs) ∧
      g.Marked lim (movesOf g.small early) (run (fun _ => src) early) bs ∧
      lastPark (omitPeg g.P g.A) bs ≠ omitPeg g.P g.A ∧ lastPark (omitPeg g.P g.A) bs ≠ omitPeg g.P g.X := by
  let early := ms.takeWhile (fun m => decide (m.1 ∉ g.big))
  let rest := ms.dropWhile (fun m => decide (m.1 ∉ g.big))
  have split : early ++ rest = ms := List.takeWhile_append_dropWhile
  have ⟨short,gate⟩ := g.leading_parts ms
  have ⟨hl,hr⟩ := (legalPath_append _ early rest).mp (split ▸ legal)
  have ⟨ol,orr⟩ := throughout_parts _ early rest (split ▸ off)
  have outside := (throughout_parts _ early rest (split ▸
    g.outside_of_tower_budget src sp ms legal sorted lim.W lower budget)).2
  have term : g.Terminal (run (run (fun _ => src) early) rest) := by rwa [← run_append,split]
  obtain ⟨bs,built,parts,valid,marks,safe⟩ := g.build_spec lim (rest.length+1) _ _ rest
    (by omega) gate order distinct ap xp hr orr outside term
  have unused (c : Board n 5) (xs : List (Move n 5)) (h : ∀ m ∈ xs, m.1 ∉ g.big) :
      EveryStep (ParkingFree g.P (omitPeg g.P src) g.big) c xs := by
    induction xs generalizing c with
    | nil => trivial
    | cons m xs ih =>
      exact ⟨fun hx => False.elim (h m List.mem_cons_self hx),
        ih _ (fun m hm => h m (List.mem_cons_of_mem _ hm))⟩
  refine ⟨early,bs,?_,by rwa [parts],⟨hl,ol,unused _ _ short,valid⟩,marks,safe⟩
  change (g.build lim (rest.length + 1) (movesOf g.small early) (run (fun _ => src) early) rest).bind
    (fun restBlocks => some (⟨omitPeg g.P src,early,.auxiliary⟩ :: restBlocks)) = _
  rw [built]
  rfl

theorem Swept.moved {g : MarkProblem n} {c : Board n 5} {ms : List (Move n 5)} (sweep : g.Swept c ms)
    (i : Fin n) (hi : i ∈ g.small) (out : c i ≠ g.P) : ∃ m ∈ ms, m.1 = i := by
  obtain ⟨pre,post,_,rfl,_,clear⟩ := sweep i hi out
  obtain ⟨m,hm,eq⟩ := disk_moved_if_cleared i c pre (clear i hi).1
  exact ⟨m,List.mem_append_left post hm,eq⟩

private theorem must_move_for_arrival (c : Board n 5) (ms : List (Move n 5)) (i d : Fin n)
    (smaller : i < d) (legal : LegalPath c ms) (arrives : (d,c i) ∈ ms) :
    ∃ m ∈ ms, m.1 = i := by
  induction ms generalizing c with
  | nil => simp at arrives
  | cons m ms ih =>
    by_cases hi : m.1 = i
    · exact ⟨m,List.mem_cons_self,hi⟩
    rcases List.mem_cons.mp arrives with he | ht
    · subst m; exact False.elim ((legal.1.2 i smaller).2 rfl)
    · have same : place c m.1 m.2 i = c i := by simp [place, Ne.symm hi]
      obtain ⟨a,ha,eq⟩ := ih _ legal.2 (same ▸ ht)
      exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

/-- Concatenate one-step projections while retaining evidence that a disk
actually moved, even when its initial and final pegs are the same. -/
private theorem replay_motions {z p : Nat} (f : Fin z → Fin n) (view : Board n 5 → Board z p)
    (inv : Board n 5 → Prop) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (valid : Throughout inv c ms)
    (step : ∀ u (m : Move n 5), inv u → inv (place u m.1 m.2) → Legal u m →
      Reach (view u) (view (place u m.1 m.2)) (movesOf g.small [m]) ∧
      ∀ i, m.1 = f i → view (place u m.1 m.2) i ≠ view u i) :
    ∃ replay, LegalPath (view c) replay ∧ run (view c) replay = view (run c ms) ∧
      replay.length ≤ movesOf g.small ms ∧
      ∀ i, (∃ m ∈ ms, m.1 = f i) → ∃ a ∈ replay, a.1 = i := by
  induction ms generalizing c with
  | nil => exact ⟨[],True.intro,rfl,Nat.le_refl _,by simp⟩
  | cons m ms ih =>
    have next : inv (place c m.1 m.2) := by
      cases ms with | nil => exact valid.2 | cons _ _ => exact valid.2.1
    obtain ⟨⟨one,hl,he,cost⟩,changed⟩ := step c m valid.1 next legal.1
    obtain ⟨rest,hr,er,cr,moved⟩ := ih _ legal.2 valid.2
    refine ⟨one++rest,(legalPath_append ..).mpr ⟨hl,he ▸ hr⟩,by simpa [run_append,he] using er, ?_, ?_⟩
    · simp only [movesOf,List.countP_cons,List.countP_nil,Nat.zero_add,List.length_append] at cost cr ⊢
      omega
    · intro i ⟨a,ha,eq⟩
      rcases List.mem_cons.mp ha with rfl | ht
      · have ne : run (view c) one i ≠ view c i := he ▸ changed i eq
        obtain ⟨s,hs,eq'⟩ := disk_moved_if_cleared i _ _ ne
        exact ⟨s,List.mem_append_left _ hs,eq'⟩
      · obtain ⟨s,hs,eq'⟩ := moved i ⟨a,ht,eq⟩
        exact ⟨s,List.mem_append_right _ hs,eq'⟩

private theorem essential_five (ds : List (Fin n)) (sub : ∀ d ∈ ds, d ∈ g.small)
    (sorted : ds.Pairwise (· < ·)) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (allMoved : ∀ d ∈ ds, ∃ m ∈ ms, m.1 = d) (G : Nat) (lower : EssentialLowerBound ds.length 5 G) :
    G ≤ movesOf g.small ms := by
  have everywhere (u : Board n 5) (xs : List (Move n 5)) : Throughout (fun _ => True) u xs := by
    induction xs generalizing u with | nil => trivial | cons _ _ ih => exact ⟨True.intro,ih _⟩
  have order i j (h : i < j) : ds.get i < ds.get j := List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt h
  obtain ⟨replay,hl,_,hc,moved⟩ := g.replay_motions ds.get (fun u => u ∘ ds.get) (fun _ => True)
    c ms legal (everywhere c ms) (by
      intro u m _ _ hm
      refine ⟨project_selected ds.get order (fun d => decide (d ∈ g.small))
        (fun i => decide_eq_true (sub _ (List.get_mem _ i))) u [m] ⟨hm,True.intro⟩, ?_⟩
      intro i eq
      simpa [Function.comp_apply,place,eq] using Ne.symm hm.1)
  exact Nat.le_trans (lower _ replay hl (fun i => moved i (allMoved _ (List.get_mem _ i)))) hc

private theorem essential_four (ds : List (Fin n)) (sub : ∀ d ∈ ds, d ∈ g.small)
    (sorted : ds.Pairwise (· < ·)) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (off : Throughout (OffPeg g.P ds) c ms) (allMoved : ∀ d ∈ ds, ∃ m ∈ ms, m.1 = d)
    (G : Nat) (lower : EssentialLowerBound ds.length 4 G) : G ≤ movesOf g.small ms := by
  have nopad (u : Board n 5) : joinRanks (onFour g.P ds u) (onFour g.P [] u) = onFour g.P ds u := by
    funext i
    have hi : i.val < ds.length := i.isLt
    simp [joinRanks,hi]
  obtain ⟨replay,hl,_,hc,moved⟩ := g.replay_motions ds.get (onFour g.P ds) (OffPeg g.P ds)
    c ms legal off (by
      intro u m before after hm
      have r := replay_middle g.P ds [] sorted .nil (by simp) u [m] ⟨hm,True.intro⟩
        (by simpa only [List.append_nil,Throughout] using And.intro before after)
      simp only [nopad,run] at r
      refine ⟨r.weaken ?_, ?_⟩
      · by_cases h : m.1 ∈ ds
        · simp [movesOf,List.countP_cons,h,sub _ h]
        · simp [movesOf,List.countP_cons,h]
      · intro i eq
        apply fun e => (Ne.symm hm.1) (omit_inj (by simpa [place,eq] using after _ (List.get_mem ds i))
          (eq ▸ before _ (List.get_mem ds i)) ?_)
        simpa [onFour,onRemaining,place,eq] using e)
  exact Nat.le_trans (lower _ replay hl (fun i => moved i (allMoved _ (List.get_mem _ i)))) hc

def low (t : Nat) := g.small.filter (fun d => decide (d.val < t))
def outer (t : Nat) (c : Board n 5) := g.small.filter (fun d => decide (t ≤ d.val ∧ c d ≠ g.P))

/-- Exact cost dichotomy for a completed interval. The cutoff t is a rank
in the original board. Both estimates count only actual small-disk moves. -/
theorem completed_interval_by_arrival (t : Nat) (c : Board n 5) (ms : List (Move n 5))
    (sorted : g.small.Pairwise (· < ·)) (legal : LegalPath c ms) (sweep : g.Swept c ms) :
    ((∃ d ∈ g.outer t c, (d,g.P) ∈ ms) →
      ∀ G, EssentialLowerBound (g.low t).length 5 G → G ≤ movesOf g.small ms) ∧
    ((¬ ∃ d ∈ g.outer t c, (d,g.P) ∈ ms) →
      ∀ G, EssentialLowerBound (g.outer t c).length 4 G → G ≤ movesOf g.small ms) := by
  constructor
  · rintro ⟨d,hd,arrival⟩
    have rank := (of_decide_eq_true (List.mem_filter.mp hd).2).1
    apply g.essential_five _ (fun _ h => (List.mem_filter.mp h).1) (sorted.filter _) c ms legal
    intro i hi
    have ⟨mem,sm⟩ := List.mem_filter.mp hi
    have small := of_decide_eq_true sm
    by_cases out : c i ≠ g.P
    · exact sweep.moved i mem out
    · exact must_move_for_arrival c ms i d (by change i.val < d.val; omega) legal
        (by simpa [Classical.not_not.mp out] using arrival)
  · intro enters
    have out d (h : d ∈ g.outer t c) := (of_decide_eq_true (List.mem_filter.mp h).2).2
    apply g.essential_four _ (fun _ h => (List.mem_filter.mp h).1) (sorted.filter _) c ms legal
      (off_peg_of_no_arrival g.P _ c ms out (by
        intro ⟨d,dst⟩ hm hd he
        exact enters ⟨d,hd,he ▸ hm⟩))
    exact fun d hd => sweep.moved d (List.mem_filter.mp hd).1 (out d hd)

theorem completed_interval_cost (t : Nat) (c : Board n 5) (ms : List (Move n 5))
    (sorted : g.small.Pairwise (· < ·)) (legal : LegalPath c ms) (sweep : g.Swept c ms) :
    (∀ G, EssentialLowerBound (g.low t).length 5 G → G ≤ movesOf g.small ms) ∨
    (∀ G, EssentialLowerBound (g.outer t c).length 4 G → G ≤ movesOf g.small ms) := by
  have bound := g.completed_interval_by_arrival t c ms sorted legal sweep
  by_cases enters : ∃ d ∈ g.outer t c, (d,g.P) ∈ ms
  · exact Or.inl (bound.1 enters)
  · exact Or.inr (bound.2 enters)

private theorem two_outside_pegs (c : Board n 5) (clear : g.TwoClear c) :
    ∃ q s : Fin 5, q ≠ g.P ∧ s ≠ g.P ∧ ∀ d ∈ g.small, c d ≠ g.P → c d = q ∨ c d = s := by
  obtain ⟨u,v,uv,up,vp,empty⟩ := clear
  have five : ∀ p u v : Fin 5, u ≠ v → u ≠ p → v ≠ p →
      (List.finRange 5).any (fun q => (List.finRange 5).any (fun s =>
        decide (q ≠ p ∧ s ≠ p ∧ ∀ r : Fin 5, r ≠ p → r ≠ u → r ≠ v → r = q ∨ r = s))) = true := by decide
  obtain ⟨q,_,found⟩ := List.any_eq_true.mp (five g.P u v uv up vp)
  obtain ⟨s,_,good⟩ := List.any_eq_true.mp found
  have ⟨qp,sp,cover⟩ := of_decide_eq_true good
  exact ⟨q,s,qp,sp,fun d hd out => cover (c d) out (empty d hd).1 (empty d hd).2⟩

private theorem count_outside_le (p q s : Fin 5) (c : Board n 5) (ds : List (Fin n))
    (cover : ∀ d ∈ ds, c d ≠ p → c d = q ∨ c d = s) :
    ds.countP (fun d => decide (c d ≠ p)) ≤
      (ds.filter (fun d => decide (c d = q))).length + (ds.filter (fun d => decide (c d = s))).length := by
  simp only [← List.countP_eq_length_filter]
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    have h := ih (fun i hi => cover i (List.mem_cons_of_mem _ hi))
    have head := cover d List.mem_cons_self
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | solve_by_elim

/-- More than K outside disks on a completed interval force a tower
evacuation of any h positive disks with 2h ≤ K+2. -/
theorem crowded_interval_evacuation (c : Board n 5) (ms : List (Move n 5))
    (sorted : g.small.Pairwise (· < ·)) (legal : LegalPath c ms) (clear : g.TwoClear c)
    (sweep : g.Swept c ms) {K h : Nat} (crowded : K < g.outsideCount c)
    (positive : 0 < h) (size : 2*h ≤ K+2) :
    ∃ q other : Fin 5, ∃ l, q ≠ other ∧ EvacuationLength h q other l ∧ l ≤ movesOf g.small ms := by
  obtain ⟨q,s,qp,sp,cover⟩ := g.two_outside_pegs c clear
  have total := count_outside_le g.P q s c g.small cover
  unfold outsideCount at crowded
  obtain ⟨peg,out,large⟩ : ∃ peg : Fin 5, peg ≠ g.P ∧
      h ≤ (g.small.filter (fun d => decide (c d = peg))).length := by
    by_cases plenty : h ≤ (g.small.filter (fun d => decide (c d = q))).length
    · exact ⟨q,qp,plenty⟩
    · exact ⟨s,sp,by omega⟩
  let ds := (g.small.filter (fun d => decide (c d = peg))).take h
  have len : ds.length = h := by simp [ds,Nat.min_eq_left large]
  have inPile (i : Fin ds.length) : ds.get i ∈ g.small.filter (fun d => decide (c d = peg)) :=
    List.mem_of_mem_take (List.get_mem ds i)
  have start (i : Fin ds.length) : c (ds.get i) = peg := of_decide_eq_true (List.mem_filter.mp (inPile i)).2
  have sub (i : Fin ds.length) := (List.mem_filter.mp (inPile i)).1
  let i : Fin ds.length := ⟨0,by omega⟩
  obtain ⟨pre,post,other,split,ne,bare⟩ := sweep (ds.get i) (sub i) (start i ▸ out)
  rw [start i] at ne bare
  have ord : ds.Pairwise (· < ·) := (sorted.filter _).sublist (List.take_sublist ..)
  obtain ⟨replay,hl,he,hc⟩ := project_selected ds.get
    (fun a b hab => List.pairwise_iff_getElem.mp ord _ _ a.isLt b.isLt hab)
    (fun d => decide (d ∈ g.small)) (fun j => decide_eq_true (sub j)) c pre
    ((legalPath_append ..).mp (split ▸ legal)).1
  have same : c ∘ ds.get = fun _ => peg := funext start
  rw [same] at hl he
  have evac : EvacuationLength ds.length peg other replay.length := by
    refine ⟨replay,hl,?_,rfl⟩
    rw [he]
    exact fun j => bare _ (sub j)
  refine ⟨peg,other,replay.length,ne,len ▸ evac,?_⟩
  rw [split]
  simp only [movesOf,List.countP_append]
  omega

/-- The last mark has no successor. Its possibly empty block never pays for
a completed interval. The initial auxiliary block is excluded by passing
the actual marks returned by schedule_from_tower. -/
def countCompleted (test : Nat → Board n 5 → ParkingBlock n → Bool) (spent : Nat)
    (c : Board n 5) : List (ParkingBlock n) → Nat
  | [] => 0
  | b :: bs => (if !bs.isEmpty && test spent c b then 1 else 0) +
      countCompleted test (spent + movesOf g.small b.moves) (run c b.moves) bs

/-- All counted intervals start after lo small moves and each pays E small
moves. Only the overlap with that suffix is charged, even if an uncounted
interval crosses the cutoff. -/
theorem completed_charges (lim : Limits n) (lo E : Nat)
    (test : Nat → Board n 5 → ParkingBlock n → Bool)
    (pays : ∀ i u b, LegalPath u b.moves → g.TwoClear u → g.Swept u b.moves →
        test i u b = true → lo ≤ i ∧ E ≤ movesOf g.small b.moves)
    (spent : Nat) (c : Board n 5) (bs : List (ParkingBlock n))
    (valid : LegalParking g.P g.big c bs) (marks : g.Marked lim spent c bs) :
    E * g.countCompleted test spent c bs + max spent lo ≤ max (spent + movesOf g.small (parkingMoves bs)) lo := by
  induction bs generalizing spent c with
  | nil => simp [countCompleted,parkingMoves,movesOf]
  | cons b bs ih =>
    have tail := ih (spent + movesOf g.small b.moves) _ valid.2.2.2 marks.2.2.2.2
    simp only [countCompleted,parkingMoves,movesOf,List.countP_append,Nat.mul_add,Nat.add_assoc] at tail ⊢
    split
    · rename_i yes
      obtain ⟨more,hit⟩ := Bool.and_eq_true_iff.mp yes
      have ne : bs ≠ [] := by intro z; subst bs; simp at more
      have ⟨late,cost⟩ := pays spent c b valid.1 marks.2.1 (marks.2.2.2.1 ne) hit
      simp only [movesOf] at cost
      omega
    · omega

def lateCrowded (lim : Limits n) (i : Nat) (c : Board n 5) (_ : ParkingBlock n) : Bool :=
  decide (lim.W ≤ i + lim.late ∧ lim.K < g.outsideCount c)

/-- Multiplication form of the late crowded count in (5).
A lower bound on an (h+1)-disk full transfer suffices for a per-block
evacuation cost E, with no optimal evacuation assumed in the original path. -/
theorem late_crowded_count (lim : Limits n) (h E : Nat) (positive : 0 < h)
    (size : 2*h ≤ lim.K+2) (lower : TowerLowerBound (h+1) 5 (2*E+1))
    (sorted : g.small.Pairwise (· < ·)) (spent : Nat) (c : Board n 5) (bs : List (ParkingBlock n))
    (valid : LegalParking g.P g.big c bs) (marks : g.Marked lim spent c bs)
    (budget : spent + movesOf g.small (parkingMoves bs) ≤ lim.W) :
    E * g.countCompleted (g.lateCrowded lim) spent c bs ≤ lim.late := by
  have paid := g.completed_charges lim (lim.W-lim.late) E (g.lateCrowded lim) (by
    intro i u b legal clear sweep test
    have ⟨late,crowded⟩ := of_decide_eq_true test
    obtain ⟨q,other,l,ne,feas,le⟩ := g.crowded_interval_evacuation u b.moves sorted legal clear sweep crowded positive size
    have cost := tower_bound_at_evacuation ne feas lower
    exact ⟨by omega,by omega⟩) spent c bs valid marks
  omega

/-- Four groups cover all ordinary marks. An expensive completed interval
pays the five-peg essential lower bound directly. The remaining pre-landing
and early post-landing intervals must pay the four-peg essential bound. -/
def expensive (G : Nat) (_ : Nat) (_ : Board n 5) (b : ParkingBlock n) : Bool :=
  decide (G ≤ movesOf g.small b.moves)

def beforeLanding (lim : Limits n) (G : Nat) (_ : Nat) (c : Board n 5) (b : ParkingBlock n) : Bool :=
  decide (c lim.bottom ≠ g.P ∧ movesOf g.small b.moves < G)

def earlyLanded (lim : Limits n) (G : Nat) (i : Nat) (c : Board n 5) (b : ParkingBlock n) : Bool :=
  decide (c lim.bottom = g.P ∧ i + lim.late < lim.W ∧ movesOf g.small b.moves < G)

theorem ordinary_count_le (lim : Limits n) (G spent : Nat) (c : Board n 5) (bs : List (ParkingBlock n))
    (marks : g.Marked lim spent c bs) :
    markCount .ordinary bs ≤ 1 + g.countCompleted (g.expensive G) spent c bs +
      g.countCompleted (g.beforeLanding lim G) spent c bs +
      g.countCompleted (g.earlyLanded lim G) spent c bs +
      g.countCompleted (g.lateCrowded lim) spent c bs := by
  induction bs generalizing spent c with
  | nil => simp [markCount,countCompleted]
  | cons b bs ih =>
    cases bs with
    | nil => simp [markCount,List.countP_cons,countCompleted]; split <;> decide
    | cons b' rest =>
      have tail := ih _ _ marks.2.2.2.2
      have labelEq := marks.1
      simp only [markCount,List.countP_cons,countCompleted,List.isEmpty_cons,Bool.not_false,
        Bool.true_and] at ⊢
      change markCount .ordinary (b'::rest) ≤ _ at tail
      simp only [markCount,List.countP_cons,countCompleted,List.isEmpty_cons,Bool.not_false,Bool.true_and] at tail
      by_cases bigCost : G ≤ movesOf g.small b.moves <;> by_cases land : c lim.bottom = g.P <;>
        by_cases late : lim.W ≤ spent + lim.late <;> by_cases few : g.outsideCount c ≤ lim.K <;>
        simp [expensive,beforeLanding,earlyLanded,lateCrowded,labelEq,label,bigCost,land,late,few,
          Nat.lt_of_not_ge, Nat.not_lt_of_ge] at * <;> omega

theorem cheap_interval_four (t G : Nat) (bound : EssentialLowerBound (g.low t).length 5 G)
    (c : Board n 5) (ms : List (Move n 5)) (sorted : g.small.Pairwise (· < ·))
    (legal : LegalPath c ms) (sweep : g.Swept c ms) (cheap : movesOf g.small ms < G)
    (F : Nat) (four : EssentialLowerBound (g.outer t c).length 4 F) : F ≤ movesOf g.small ms := by
  rcases g.completed_interval_cost t c ms sorted legal sweep with expensiveCost | outsideCost
  · exact False.elim (Nat.not_le_of_lt cheap (expensiveCost G bound))
  · exact outsideCost F four

/-- From a shortest evacuation and the observed bottom of P on its final
board, generate the schedule and bound two of the four ordinary-mark counts.
The tower bounds are the smaller-disk induction inputs of the manuscript. -/
theorem shortest_mark_counts (lim : Limits n) (ms : List (Move n 5))
    (shortest : Shortest (fun q => q ≠ g.A ∧ q ≠ g.X) (fun _ => g.A) ms)
    (distinct : g.A ≠ g.X) (order : g.Ordered) (sorted : g.small.Pairwise (· < ·))
    (member : lim.bottom ∈ g.small) (land : run (fun _ => g.A) ms lim.bottom = g.P)
    (bottom : LargerAvoid lim.bottom g.P (run (fun _ => g.A) ms))
    (lower : TowerLowerBound g.small.length 5 lim.W) (budget : movesOf g.small ms < lim.W)
    (G h E : Nat) (positive : 0 < h) (size : 2*h ≤ lim.K+2)
    (smallTower : TowerLowerBound (h+1) 5 (2*E+1)) :
    ∃ early bs, g.schedule lim g.A ms = some (⟨omitPeg g.P g.A,early,.auxiliary⟩ :: bs) ∧
      early ++ parkingMoves bs = ms ∧
      (let i := movesOf g.small early
       let u := run (fun _ => g.A) early
       let count := fun test => g.countCompleted test i u bs
       markCount .ordinary bs ≤ 1 + count (g.expensive G) + count (g.beforeLanding lim G) +
         count (g.earlyLanded lim G) + count (g.lateCrowded lim) ∧
       G * count (g.expensive G) ≤ movesOf g.small ms ∧ E * count (g.lateCrowded lim) ≤ lim.late) := by
  have usable : g.P ≠ g.A ∧ g.P ≠ g.X := land ▸ shortest.evacuated lim.bottom
  have off := (larger_avoid_of_final_bottom shortest usable bottom).mono
    (B := OffPeg g.P g.big) (fun _ avoid d hd => avoid d (order _ member d hd))
  obtain ⟨early,bs,scheduleEq,split,valid,marks,_⟩ := g.schedule_from_tower lim g.A ms order sorted distinct
    usable.1.symm usable.1.symm usable.2.symm shortest.legal off (fun d _ => shortest.evacuated d) lower budget
  have total : movesOf g.small early + movesOf g.small (parkingMoves bs) = movesOf g.small ms := by
    rw [←split]; simp only [movesOf,List.countP_append]
  refine ⟨early,bs,scheduleEq,split,g.ordinary_count_le lim G _ _ bs marks,?_,
    g.late_crowded_count lim h E positive size smallTower sorted _ _ _ valid.2.2.2 marks (by omega)⟩
  have paid := g.completed_charges lim 0 G (g.expensive G)
    (fun _ _ _ _ _ _ test => ⟨Nat.zero_le _,of_decide_eq_true test⟩)
    _ _ bs valid.2.2.2 marks
  simp only [Nat.max_zero] at paid
  dsimp only
  omega

end MarkProblem
end Hanoi
