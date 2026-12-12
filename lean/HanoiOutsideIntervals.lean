import HanoiWaitingDisks

/-! Occupancy after a two-peg clearance and expansion of a moving smallest disk. -/
namespace Hanoi.OutsideIntervals

/-- At every board, count the selected disks now on P. Reversing just
those disks gives a capped evacuation with P and X empty at the end. -/
theorem occupancy_of_capacity {n p h c K : Nat} (bound : MoveCapacity.Capacity p c K)
    (P X : Fin p) (px : P ≠ X) (u : Board n p) (xs : List (Move n p))
    (leg : LegalPath u xs) (f : Fin h → Fin n) (order : ∀ i j, i < j → f i < f j)
    (holes : ∀ i, u (f i) ≠ P ∧ u (f i) ≠ X) (cap : ∀ i, movesOf [f i] xs ≤ c) :
    Throughout (fun v => ((List.finRange h).filter (fun i => v (f i) == P)).length ≤ K) u xs := by
  apply throughout_of_prefixes
  intro pre post split
  have lp := ((legalPath_append ..).mp (split ▸ leg)).1
  let onP := (List.finRange h).filter (fun i => run u pre (f i) == P)
  let pick (i : Fin onP.length) := f (onP.get i)
  have sorted : ∀ i j, i < j → pick i < pick j := fun i j lt =>
    order _ _ (Essential.order_get onP ((Grosu.ranks_sorted h).filter _) i j lt)
  obtain ⟨ys,ly,endOn,_,counts⟩ := Essential.replay_counts pick sorted (fun _ => True) id
    (fun _ _ _ _ e => e) u pre lp (Essential.everywhere _ _ (by intros; trivial))
  obtain ⟨back,lb,eb,_,bc⟩ := path_backwards_counts _ ys ly
  have start : run (id ∘ u ∘ pick) ys = fun _ => P := by
    rw [endOn]
    funext i
    exact eq_of_beq (List.mem_filter.mp (List.get_mem onP i)).2
  rw [start] at lb eb
  apply bound P X back px lb
  · intro i
    change run (fun _ => P) back i ≠ P ∧ run (fun _ => P) back i ≠ X
    rw [eb]
    exact holes (onP.get i)
  · intro i
    have eq : movesOf [i] back = movesOf [i] ys := by
      simp only [MoveCapacity.count_as_beq, bc]
    rw [eq, counts]
    have total := cap (onP.get i)
    rw [split, movesOf_append] at total
    exact Nat.le_trans (Nat.le_add_right ..) total

/-- A cap of three and a two-peg clearance force an explicit number
of outside representatives simultaneously at every later board. -/
theorem three_move_outside {n k h : Nat} (P X : Fin (k+2)) (px : P ≠ X)
    (u : Board n (k+2)) (xs : List (Move n (k+2))) (leg : LegalPath u xs)
    (f : Fin h → Fin n) (order : ∀ i j, i < j → f i < f j)
    (holes : ∀ i, u (f i) ≠ P ∧ u (f i) ≠ X) (cap : ∀ i, movesOf [f i] xs ≤ 3) :
    Throughout (fun v => h+1 ≤ IntervalBound.tri (k+1) +
      ((List.finRange h).filter (fun i => v (f i) != P)).length) u xs := by
  have three : MoveCapacity.Capacity (k+2) 3 (IntervalBound.tri (k+1)-1) := by
    intro m a b ys ab ly ey cy
    have := MoveCapacity.three_two_empty a b ab ys ly ey cy
    omega
  apply (occupancy_of_capacity three P X px u xs leg f order holes cap).mono
  intro v onP
  have size := List.length_eq_countP_add_countP (fun i : Fin h => v (f i) == P)
    (l := List.finRange h)
  have flip : (fun i : Fin h => decide (¬(v (f i) == P) = true)) =
      (fun i => v (f i) != P) := by
    funext i; by_cases eq : v (f i) = P <;> simp [eq]
  simp only [List.length_finRange, List.countP_eq_length_filter, flip] at size
  have pos : 0 < IntervalBound.tri (k+1) := by rw [IntervalBound.tri_succ]; omega
  omega

/-- Replace the original smallest disk by a tower of j smaller disks.
The other k disks retain their ranks relative to one another. -/
def expand {k p : Nat} (j : Nat) (u : Board (k+1) p) : Board (j+k) p :=
  joinRanks (fun _ => u 0) (fun d => u d.succ)

/-- Reproduce a path while replacing each smallest-disk move by a
full tower transfer. Each larger-disk move still takes exactly one step
in the constructed path. The endpoints retain the marker's actual pegs. -/
theorem expand_path {j k p F : Nat}
    (transfer : ∀ a b : Fin p, Reach (n := j) (fun _ => a) (fun _ => b) F)
    (u : Board (k+1) p) (xs : List (Move (k+1) p)) (legal : LegalPath u xs) :
    Reach (expand j u) (expand j (run u xs))
      (xs.countP (fun m => m.1 != 0) + movesOf [0] xs * F) := by
  induction xs generalizing u with
  | nil => simpa [run, movesOf] using Reach.refl (expand j u)
  | cons m xs ih =>
    obtain ⟨d, dst⟩ := m
    cases d using Fin.cases with
    | zero =>
      have first := (transfer (u 0) dst).above_fixed (fun i : Fin k => u i.succ)
      have arrive : expand j (place u 0 dst) =
          joinRanks (j := j) (fun _ => dst) (fun i : Fin k => u i.succ) := by
        simp [expand, place, Fin.succ_ne_zero]
      rw [←arrive] at first
      have path := first.trans (ih _ legal.2)
      apply path.weaken
      simp [movesOf, List.countP_cons, Nat.add_mul]
      omega
    | succ d =>
      let b : Fin (j+k) := ⟨j+d.val, by have := d.isLt; omega⟩
      have src : expand j u b = u d.succ := by
        have outside : ¬j+d.val < j := by omega
        simp [expand, joinRanks, b, outside, Nat.add_sub_cancel_left]
      have step : Legal (expand j u) (b,dst) := by
        refine ⟨by simpa [src] using legal.1.1, ?_⟩
        intro i lt
        change i.val < j+d.val at lt
        change expand j u i ≠ expand j u b ∧ expand j u i ≠ dst
        rw [src]
        by_cases small : i.val < j
        · simpa [expand, joinRanks, small, src] using legal.1.2 0 (Fin.succ_pos _)
        · let old : Fin k := ⟨i.val-j, by have := d.isLt; omega⟩
          have below : old.succ < d.succ := Fin.succ_lt_succ_iff.mpr
            (show old.val < d.val from by dsimp [old]; omega)
          simpa [expand, joinRanks, small, old, src] using legal.1.2 old.succ below
      have update : place (expand j u) b dst = expand j (place u d.succ dst) := by
        funext i
        by_cases small : i.val < j
        · have ne : i ≠ b := fun e => by have := congrArg Fin.val e; dsimp [b] at this; omega
          simp [place, expand, joinRanks, small, ne, Ne.symm (Fin.succ_ne_zero d)]
        · have eq : i = b ↔ i.val-j = d.val := by
            rw [Fin.ext_iff]; dsimp [b]; omega
          simp [place, expand, joinRanks, small, eq, Fin.ext_iff, b, Fin.val_succ]
      have first : Reach (expand j u) (expand j (place u d.succ dst)) 1 :=
        ⟨[(b,dst)], ⟨step, True.intro⟩, update, Nat.le_refl 1⟩
      apply (first.trans (ih _ legal.2)).weaken
      simp [movesOf, List.countP_cons, Fin.succ_ne_zero]
      omega

/-- Expand a marker on an ordinary evacuation with no charge for
moving it again at the end. Its recorded final peg is already usable. -/
theorem expand_evacuation {j k p F : Nat}
    (transfer : ∀ a b : Fin p, Reach (n := j) (fun _ => a) (fun _ => b) F)
    (A X : Fin p) (xs : List (Move (k+1) p)) (legal : LegalPath (fun _ => A) xs)
    (endOn : Evacuated (fun q => q ≠ A ∧ q ≠ X) (run (fun _ => A) xs)) :
    evacuationDistance (j+k) A X ≤ xs.countP (fun m => m.1 != 0) + movesOf [0] xs * F := by
  obtain ⟨ys,ly,ey,len⟩ := expand_path transfer (fun _ => A) xs legal
  have start : expand (k := k) j (fun _ => A) = fun _ => A := by
    funext i; simp [expand, joinRanks]
  rw [start] at ly ey
  have path : EvacuationLength (j+k) A X ys.length := by
    refine ⟨ys,ly,?_,rfl⟩
    rw [ey]
    intro i
    unfold expand joinRanks
    split <;> exact endOn _
  exact Nat.le_trans (evacuationDistance_spec path).2 len

private theorem initial {n p : Nat} {u : Board n p} {xs : List (Move n p)}
    {W : Board n p → Prop} (valid : Throughout W u xs) : W u := by
  cases xs with | nil => exact valid | cons _ _ => exact valid.1

private theorem splits {n p : Nat} (W : Board n p → Prop) (u : Board n p)
    (xs ys : List (Move n p)) :
    Throughout W u (xs++ys) ↔ Throughout W u xs ∧ Throughout W (run u xs) ys := by
  induction xs generalizing u with
  | nil => exact ⟨fun h => ⟨initial h,h⟩,fun h => h.2⟩
  | cons m xs ih =>
    simp only [List.cons_append, Throughout, run, ih]
    exact and_assoc.symm

/-- A virtual tower follows one actual disk on a whole interval.
Each move of the representative costs F, and the exact moves of the
larger disks cost one each. -/
theorem follow_disk {j n k F : Nat}
    (transfer : ∀ a b : Fin (k+1), Reach (n := j) (fun _ => a) (fun _ => b) F)
    (P : Fin (k+2)) (x : Fin n) (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (smaller : ∀ d ∈ big, x < d) (u : Board n (k+2)) (xs : List (Move n (k+2)))
    (legal : LegalPath u xs) (ox : Throughout (fun v => v x ≠ P) u xs)
    (ob : Throughout (OffPeg P big) u xs) :
    Reach (joinRanks (j := j) (fun _ => omitPeg P (u x)) (onRemaining P big u))
      (joinRanks (fun _ => omitPeg P (run u xs x)) (onRemaining P big (run u xs)))
      (movesOf big xs + movesOf [x] xs * F) := by
  induction xs generalizing u with
  | nil =>
    simpa [run,movesOf] using Reach.refl
      (joinRanks (j := j) (fun _ => omitPeg P (u x)) (onRemaining P big u))
  | cons m xs ih =>
    obtain ⟨d,dst⟩ := m
    have rest := ih _ legal.2 ox.2 ob.2
    by_cases same : d=x
    · subst d
      have nb : x ∉ big := fun mem => (Nat.lt_irrefl x.val) (smaller x mem)
      have base : onRemaining P big (place u x dst)=onRemaining P big u := by
        funext i
        have ne : big.get i ≠ x := fun e => nb (e ▸ List.get_mem big i)
        change omitPeg P (if big.get i = x then dst else u (big.get i)) = _
        rw [if_neg ne]
        rfl
      have first := (transfer (omitPeg P (u x)) (omitPeg P dst)).above_fixed (onRemaining P big u)
      simp only [base,place,if_pos rfl] at rest
      apply (first.trans rest).weaken
      simp [movesOf,List.countP_cons,nb,Nat.add_mul]
      omega
    · have keep : place u d dst x = u x := by simp [place,Ne.symm same]
      have free : EveryStep (ParkingFree P (omitPeg P (u x)) big) u [(d,dst)] := by
        refine ⟨fun mem => ⟨?_,?_⟩,trivial⟩
        · exact fun eq => (legal.1.2 x (smaller d mem)).1 (omit_inj ox.1 (ob.1 d mem) eq)
        · have after := (initial ob.2) d mem
          have dp : dst ≠ P := by simpa [place] using after
          exact fun eq => (legal.1.2 x (smaller d mem)).2 (omit_inj ox.1 dp eq)
      have first := replay_parked (j := j) P (omitPeg P (u x)) big sorted u [(d,dst)]
        ⟨legal.1,trivial⟩ ⟨ob.1,initial ob.2⟩ free
      rw [keep] at rest
      apply (first.trans rest).weaken
      by_cases mem : d ∈ big <;> simp [movesOf,List.countP_cons,mem,same] <;> omega

private def NoExit {n p : Nat} (Y : Fin n → Prop) (P : Fin p) :=
  EveryStep (fun (v : Board n p) (m : Move n p) => Y m.1 → v m.1 ≠ P)

private theorem split_exit {n p : Nat} (Y : Fin n → Prop) (P : Fin p)
    (u : Board n p) (xs : List (Move n p)) :
    NoExit Y P u xs ∨ ∃ pre y dst post, xs=pre++(y,dst)::post ∧
      NoExit Y P u pre ∧ Y y ∧ run u pre y=P := by
  induction xs generalizing u with
  | nil => exact .inl trivial
  | cons m xs ih =>
    by_cases hit : Y m.1 ∧ u m.1=P
    · exact .inr ⟨[],m.1,m.2,xs,rfl,trivial,hit⟩
    · have step : Y m.1 → u m.1 ≠ P := fun h e => hit ⟨h,e⟩
      rcases ih (place u m.1 m.2) with no | ⟨pre,y,dst,post,rfl,free,hy,atP⟩
      · exact .inl ⟨step,no⟩
      · exact .inr ⟨m::pre,y,dst,post,rfl,⟨step,free⟩,hy,atP⟩

private theorem before_exit {n p : Nat} {Y : Fin n → Prop} {P : Fin p}
    {x : Fin n} (hx : Y x) (u : Board n p) (xs : List (Move n p))
    (free : NoExit Y P u xs) (outside : run u xs x ≠ P) :
    Throughout (fun v => v x ≠ P) u xs := by
  induction xs generalizing u with
  | nil => exact outside
  | cons m xs ih =>
    have tail := ih _ free.2 outside
    refine ⟨?_,tail⟩
    by_cases same : x=m.1
    · exact same ▸ free.1 (same ▸ hx)
    · simpa [place,same] using initial tail

private theorem zero_off {n p : Nat} (x : Fin n) (P : Fin p) (u : Board n p)
    (xs : List (Move n p)) (zero : movesOf [x] xs=0) (off : u x ≠ P) :
    Throughout (fun v => v x ≠ P) u xs := by
  apply throughout_of_prefixes
  intro pre post split
  rw [split,movesOf_append] at zero
  rw [Grosu.stationary_of_zero x u pre (by omega)]
  exact off

/-- With two moves per representative, either one disk stays outside,
or one switch is enough and the followed segments cost at most one
actual disk move in total. The split is at the first exit from P. -/
theorem two_move_cover {n p : Nat} (Y : Fin n → Prop) (P : Fin p)
    (u : Board n p) (xs : List (Move n p)) (legal : LegalPath u xs)
    (start : ∀ x, Y x → u x ≠ P) (cap : ∀ x, Y x → movesOf [x] xs ≤ 2)
    (room : Throughout (fun v => ∃ x, Y x ∧ v x ≠ P) u xs) :
    (∃ x, Y x ∧ Throughout (fun v => v x ≠ P) u xs) ∨
    ∃ pre post x y, xs=pre++post ∧ Y x ∧ Y y ∧
      Throughout (fun v => v x ≠ P) u pre ∧ Throughout (fun v => v y ≠ P) (run u pre) post ∧
      movesOf [x] pre + movesOf [y] post ≤ 1 := by
  rcases split_exit Y P u xs with free | ⟨left,y,dst,right,rfl,free,hy,atP⟩
  · have last := initial ((splits _ u xs []).mp (by simpa using room)).2
    obtain ⟨x,hx,off⟩ := last
    exact .inl ⟨x,hx,before_exit hx u xs free off⟩
  · obtain ⟨lp,rp⟩ := (legalPath_append ..).mp legal
    obtain ⟨x,hx,off⟩ := initial ((splits ..).mp room).2
    have covered := before_exit hx u left free off
    have countX := cap x hx
    rw [movesOf_append] at countX
    by_cases many : 2 ≤ movesOf [x] left
    · exact .inl ⟨x,hx,(splits ..).mpr ⟨covered,zero_off x P _ _ (by omega) off⟩⟩
    · have pos := EvacuationCredits.positive_changes (c := u) (ks := left) y
          (show u y ≠ run u left y by rw [atP]; exact start y hy)
      have countY := cap y hy
      have exitCount : movesOf [y] ((y,dst)::right) = movesOf [y] right + 1 := by
        simp [movesOf,List.countP_cons]
      rw [movesOf_append,exitCount] at countY
      have zero : movesOf [y] right=0 := by omega
      have ne : x ≠ y := fun e => off (e ▸ atP)
      have outside : dst ≠ P := by simpa [atP] using Ne.symm rp.1.1
      refine .inr ⟨left++[(y,dst)],right,x,y,by simp,hx,hy,?_,?_,?_⟩
      · exact (splits ..).mpr ⟨covered,off,by simpa [Throughout,place,ne] using off⟩
      · apply zero_off _ _ _ _ zero
        simpa [run_append,run,place] using outside
      · rw [movesOf_append,zero]
        have skipped : movesOf [x] [(y,dst)] = 0 := by simp [movesOf,Ne.symm ne]
        omega

/-- Replay all large disks on one fewer peg with an extra tower.
If capped representatives start off P and do not all gather there,
the total extra cost is at most three tower transfers. The tower
finishes at the final peg of one of the selected real disks. -/
theorem two_move_tracking {j n k F : Nat}
    (transfer : ∀ a b : Fin (k+1), Reach (n := j) (fun _ => a) (fun _ => b) F)
    (P : Fin (k+2)) (startPeg : Fin (k+1)) (Y : Fin n → Prop)
    (big : List (Fin n)) (sorted : big.Pairwise (· < ·)) (below : ∀ x, Y x → ∀ d ∈ big, x < d)
    (u : Board n (k+2)) (xs : List (Move n (k+2))) (legal : LegalPath u xs)
    (off : Throughout (OffPeg P big) u xs) (start : ∀ x, Y x → u x ≠ P)
    (cap : ∀ x, Y x → movesOf [x] xs ≤ 2)
    (room : Throughout (fun v => ∃ x, Y x ∧ v x ≠ P) u xs) :
    ∃ y, Y y ∧ run u xs y ≠ P ∧
      Reach (joinRanks (j := j) (fun _ => startPeg) (onRemaining P big u))
        (joinRanks (fun _ => omitPeg P (run u xs y)) (onRemaining P big (run u xs)))
        (movesOf big xs + 3*F) := by
  rcases two_move_cover Y P u xs legal start cap room with
    ⟨x,hx,ox⟩ | ⟨pre,post,x,y,rfl,hx,hy,ox,oy,budget⟩
  · have last := initial ((splits _ u xs []).mp (by simpa using ox)).2
    have setup := (transfer startPeg (omitPeg P (u x))).above_fixed (onRemaining P big u)
    have follow := follow_disk transfer P x big sorted (below x hx) u xs legal ox off
    have bounded := Nat.mul_le_mul_right F (cap x hx)
    exact ⟨x,hx,last,(setup.trans follow).weaken (by omega)⟩
  · obtain ⟨lpre,lpost⟩ := (legalPath_append ..).mp legal
    obtain ⟨opre,opost⟩ := (splits ..).mp off
    have last := initial ((splits _ (run u pre) post []).mp (by simpa using oy)).2
    rw [run_append,movesOf_append]
    refine ⟨y,hy,last,?_⟩
    have setup := (transfer startPeg (omitPeg P (u x))).above_fixed (onRemaining P big u)
    have left := follow_disk transfer P x big sorted (below x hx) u pre lpre ox opre
    have switch := (transfer (omitPeg P (run u pre x)) (omitPeg P (run u pre y))).above_fixed
      (onRemaining P big (run u pre))
    have right := follow_disk transfer P y big sorted (below y hy) (run u pre) post lpost oy opost
    have bounded := Nat.mul_le_mul_right F budget
    rw [Nat.add_mul,Nat.one_mul] at bounded
    exact (((setup.trans left).trans switch).trans right).weaken (by omega)

end Hanoi.OutsideIntervals
