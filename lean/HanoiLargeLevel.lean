import HanoiWindows
import HanoiInteriorMarks
import HanoiGrosuFour

/-! The large-level endgame starting from a shortest path. The final cutoff
uses Bousch's four-peg distance theorem. -/
namespace Hanoi.MarkProblem
open FrameLevels IntervalBound Endgame

private theorem row_with_error {choice : CutoffCase} {a d E : Nat}
    (row : RowBounds choice a d 0) (h : PreparationError choice a E) : RowBounds choice a d E := by
  cases choice <;> simp_all [RowBounds,PreparationError]

private theorem schedule_split (g : MarkProblem n) (choice : CutoffCase) (lim : Limits n)
    (v e d ℓ : Nat) (large : 4096 ≤ v+1) (epos : 0 < e) (room : e ≤ tri (v+2))
    (level : lim.bottom.val+1=tet (v+1)+e) (W : lim.W=frameFive (lim.bottom.val+1))
    (late : lim.late=choice.row.C*2^(v+1)) (K : lim.K=2*choice.row.pileSize)
    (row : RowBounds choice (2^(v+1)) d 0) (pos : 0 < d) (spent : ℓ+d=lim.W)
    (disks : g.small=diskPrefix (lim.bottom.val+1) lim.bottom.isLt) (order : g.Ordered)
    (sorted : g.big.Pairwise (· < ·)) (ap : g.A ≠ g.P)
    (smaller : ∀ t, t ≤ lim.bottom.val+1 → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (early : ParkingBlock n) (aux : early.kind=.auxiliary) (bs : List (ParkingBlock n))
    (marks : g.Marked lim (movesOf g.small early.moves) (run (fun _ => g.A) early.moves) bs)
    (legal : LegalPath (fun _ => g.A) (parkingMoves (early::bs)))
    (valid : LegalParking g.P g.big (fun _ => g.A) (early::bs))
    (bigOff : Throughout (OffPeg g.P g.big) (fun _ => g.A) (parkingMoves (early::bs)))
    (A X : Fin 4) (distinct : A ≠ X) (start : onFour g.P g.big (fun _ => g.A) = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour g.P g.big (run (fun _ => g.A) (parkingMoves (early::bs)))))
    (count : ℓ=movesOf g.small (parkingMoves (early::bs)))
    (budget : choice.row.denominator*((markCount .ordinary bs+10)*frameFour choice.row.towerSize) ≤ 2^(v+1)) :
    frameFive (lim.bottom.val+1+g.big.length+1) ≤ 2*(ℓ+movesOf g.big (parkingMoves (early::bs)))+1 := by
  let b := lim.bottom
  let c : Board n 5 := fun _ => g.A
  have size : b.val+1=tet (v+1)+e := level
  have full : ℓ+d=frameFive (tet (v+1)+e) := by rw [spent,W,level]
  have small (i : Fin n) (hi : i ≤ b) : i ∈ g.small :=
    disks ▸ diskPrefix_contains _ _ i (by change i.val ≤ b.val at hi; omega)
  have fitJ : choice.row.towerSize ≤ tri (v+1) := by
    apply Nat.le_trans _ (tri_mono large)
    cases choice <;> decide
  have stateAt (pre post : List (ParkingBlock n)) (eq : bs=pre++post) (h : StartsDesignated post) :
      DesignatedState g lim (movesOf g.small (parkingMoves (early::pre))) (run c (parkingMoves (early::pre))) := by
    have st := designated_state pre post (eq ▸ marks) h
    simpa only [parkingMoves,movesOf,List.countP_append,run_append,c] using st
  rcases designated_span bs with none | ⟨pre,mid,post,split,plain,first,last,rear⟩
  · have estimate := no_designated_split choice A X early bs c marks sorted valid start finish none v e d ℓ
      epos room fitJ row budget full
    rw [level]
    apply split_lower_bound A X distinct _ (four _) estimate
    rw [tet]; omega
  let front := early::pre
  let u := run c (parkingMoves front)
  let z := run u (parkingMoves mid)
  have st₀ := stateAt pre _ split first
  have st₁ := stateAt (pre++mid) post (by simpa only [List.append_assoc] using split) last
  have mark₁ : run c (parkingMoves (early::(pre++mid)))=z := by simp [z,u,front,parkingMoves,parkingMoves_append,run_append]
  have pieces : early::bs=front++(mid++post) := by rw [split]; rfl
  have allMoves : parkingMoves (early::bs)=parkingMoves front++(parkingMoves mid++parkingMoves post) := by
    rw [pieces,parkingMoves_append,parkingMoves_append]
  rw [allMoves] at legal bigOff finish count
  have ⟨prefixLegal,restLegal⟩ := (legalPath_append ..).mp legal
  have midLegal := ((legalPath_append ..).mp restLegal).1
  have off₂ := (throughout_parts _ _ _ (throughout_suffix _ _ _ _ bigOff)).1
  have ⟨vp,vs⟩ := legalParking_parts front (mid++post) (pieces ▸ valid)
  have vpost := (legalParking_parts mid post vs).2
  have initial : Unmarked front := by simpa [front,Unmarked,aux] using plain
  have ends : markCount .auxiliary (front++post) ≤ 2 := by
    have zero := no_auxiliary bs marks
    simp only [split,markCount,List.countP_append] at zero
    simp only [front,List.cons_append,markCount,List.countP_cons,List.countP_append,aux]
    simp; omega
  have allBudget : choice.row.denominator*((markCount .ordinary (front++mid++post)+10)*frameFour choice.row.towerSize) ≤ 2^(v+1) := by
    simpa only [front,List.cons_append,List.append_assoc,←split,markCount,List.countP_cons,aux,
      reduceCtorEq,decide_false,Bool.false_eq_true,if_false] using budget
  have track (Y : List (Fin n)) (E : Nat) (hy : 0 < Y.length) (cap : Y.length ≤ 2*choice.row.pileSize)
      (nodup : Y.Nodup) (below : ∀ i ∈ Y, i < b) (off : Throughout (OffPeg g.P Y) u (parkingMoves mid))
      (err : PreparationError choice (2^(v+1)) E)
      (rt : 2*movesOf Y (parkingMoves mid)+2*d+frameFive (b.val+1-Y.length) ≤ frameFive (b.val+1)+2*E) :
      frameFive (lim.bottom.val+1+g.big.length+1) ≤ 2*(ℓ+movesOf g.big (parkingMoves (early::bs)))+1 := by
    have sub := fun i hi => small i (Nat.le_of_lt (below i hi))
    have joint := (off.both off₂).mono (B := OffPeg g.P (Y++g.big)) (fun _ h i hi =>
      (List.mem_append.mp hi).elim (h.1 i) (h.2 i))
    have vacant₀ := vacant_of_designated st₀ sub (show OffPeg g.P Y u from
      by cases hm : parkingMoves mid with
         | nil => simpa [hm,Throughout] using off
         | cons m ms => rw [hm] at off; exact off.1)
    have vacant₁ := vacant_of_designated (mark₁ ▸ st₁) sub off.finish
    have goal := positive_marked_split choice v e d E ℓ large epos room g.P A X distinct Y g.big hy cap nodup sorted
      (fun i hi j hj => order i (sub i hi) j hj) front mid post c u z start rfl rfl vp midLegal joint vpost
      vacant₀ vacant₁ (by simpa only [run_append,u,z] using finish) initial rear ends allBudget
      (row_with_error row err) full (by simpa only [←size] using rt) (four _)
    simpa only [level,allMoves,List.append_assoc] using goal
  obtain ⟨preLand,afterLand,landEq⟩ := arrival_split b g.P c (parkingMoves front) ap st₀.landed
  have legalLand := landEq ▸ prefixLegal
  have atLand : u=run c (preLand++(b,g.P)::afterLand) := congrArg (run c) landEq
  have limit : movesOf g.small (preLand++(b,g.P)::afterLand)+movesOf g.small (parkingMoves mid)+d ≤ frameFive (b.val+1) := by
    rw [←landEq,←W,←spent]
    simp only [movesOf,List.countP_append] at count ⊢
    omega
  have late₀ := st₀.late
  rw [W,late,landEq] at late₀
  have crowd₀ : g.outsideCount u ≤ 2*choice.row.pileSize := K ▸ st₀.crowd
  rcases largest_reuse b g.P u mid post first last with none | ⟨x,xb,largest,frontMoves,dst,touch,⟨window⟩⟩
  · let Y := outsideAt b g.P u
    obtain ⟨nd,len,mem,cost⟩ := outsideAt_spec b g.P u (parkingMoves mid)
    have le := outsideBelow_le_count disks b (Fin.le_refl b) u
    have yb : Y.length ≤ b.val := by
      have h := (List.filter_sublist (p := fun i => decide (u i ≠ g.P))
        (l := diskPrefix b.val (Nat.le_of_lt b.isLt))).length_le
      simpa [Y,outsideAt,diskPrefix] using h
    have sz : b.val-outsideBelow b g.P u+1=b.val+1-Y.length := by change Y.length=_ at len; omega
    have rt := marked_without_reuse_charged b g.A g.P _ _ d preLand afterLand (parkingMoves mid) legalLand
      u atLand (smaller _ (Nat.le_refl _)) (sz ▸ smaller _ (Nat.sub_le ..))
      (fun i => decide (i ∈ g.small)) (fun i hi => decide_eq_true (small i hi)) limit
    rw [←cost,sz] at rt
    have hy : 0 < Y.length := by
      by_cases zero : Y.length=0
      · exfalso
        rw [zero,Nat.sub_zero] at rt
        omega
      · omega
    refine track Y 0 hy (Nat.le_trans (len ▸ le) crowd₀) nd (fun i hi => ((mem i).mp hi).1) ?_ ?_ ?_
    · exact off_peg_of_no_arrival g.P Y u _ (fun i hi => ((mem i).mp hi).2)
        (fun m hm hi eq => none _ ((mem _).mp hi).1 (arrival_uses hm eq))
    · cases choice <;> simp [PreparationError]
    · simpa only [Nat.mul_zero,Nat.add_zero] using rt
  · obtain ⟨lead,win,trail,left,right,midEq,leftMark,rightMark,gap,before,atMove⟩ := window
    have atLeft := stateAt (pre++lead) (win++(trail++post))
      (by simp only [split,midEq,List.append_assoc]) leftMark
    have atRight := stateAt (pre++(lead++win)) (trail++post)
      (by simp only [split,midEq,List.append_assoc]) rightMark
    let entry := run u (parkingMoves lead)
    have leftBoard : run c (parkingMoves (early::(pre++lead)))=entry := by
      simp [entry,u,front,parkingMoves,parkingMoves_append,run_append]
    have rightBoard : run c (parkingMoves (early::(pre++(lead++win))))=run entry (left++(x,dst)::right) := by
      simp [entry,u,front,parkingMoves,parkingMoves_append,atMove,run_append]
    have movesMid : parkingMoves mid=parkingMoves lead++((left++(x,dst)::right)++parkingMoves trail) := by
      rw [midEq,parkingMoves_append,parkingMoves_append,atMove]
    have branchLegal := midLegal
    change LegalPath u (parkingMoves mid) at branchLegal
    rw [movesMid] at branchLegal
    have winLegal := ((legalPath_append ..).mp ((legalPath_append ..).mp branchLegal).2).1
    have step := ((legalPath_append ..).mp winLegal).2.1.1
    change run entry left x ≠ dst at step
    rw [before,run_append] at touch
    obtain ⟨Q,ne,uses⟩ : ∃ Q, g.P ≠ Q ∧
        ((run entry left x=g.P ∧ dst=Q) ∨ (run entry left x=Q ∧ dst=g.P)) := by
      rcases touch with eq | eq
      · exact ⟨dst,eq ▸ step,Or.inl ⟨eq,rfl⟩⟩
      · exact ⟨_,eq ▸ step.symm,Or.inr ⟨rfl,eq⟩⟩
    have localCrowd (w : Board n 5) (h : g.outsideCount w ≤ lim.K) : outsideBelow x g.P w ≤ 2*choice.row.pileSize :=
      Nat.le_trans (outsideBelow_le_count disks x (Nat.le_of_lt xb) w) (K ▸ h)
    have cl := atLeft.crowd
    have cr := atRight.crowd
    rw [leftBoard] at cl
    rw [rightBoard] at cr
    obtain ⟨B,error,prior,trip,roundTrip⟩ := reuse_estimates choice g (v+1) large b x xb small Q dst ne d
      preLand afterLand (parkingMoves lead) left right (parkingMoves trail) u legalLand atLand st₀.clear winLegal uses
      (localCrowd _ cl) (localCrowd _ cr) smaller late₀
      (by simpa only [movesMid,List.append_assoc,List.cons_append] using limit)
    let Y := outsideCandidates x b g.P u
    have eqMid : parkingMoves mid=parkingMoves lead++left++(x,dst)::(right++parkingMoves trail) := by
      simp only [movesMid,List.append_assoc,List.cons_append]
    rw [←eqMid] at roundTrip
    by_cases zero : Y.length=0
    · change _ + frameFive (b.val+1-Y.length) ≤ _ at prior
      rw [zero,Nat.sub_zero] at prior
      have beforeCost : frameFive (tet (v+1)+e) ≤ movesOf g.small (parkingMoves front)+B := by
        rw [←size,landEq]; omega
      have account : movesOf g.small (parkingMoves front)+movesOf g.small (parkingMoves lead)+
          movesOf g.small (parkingMoves win)+movesOf g.small (parkingMoves (trail++post)) ≤ ℓ := by
        simp only [midEq,parkingMoves_append,movesOf,List.countP_append] at count ⊢; omega
      have estimate := zero_tracking choice A X early pre lead win (trail++post) c v e d ℓ B _ _
        epos room plain gap (row_with_error row error) beforeCost (atMove ▸ trip) account full sorted start bs
        (by simp only [split,midEq,List.append_assoc]) marks valid (by rwa [allMoves]) budget
      rw [level]
      apply split_lower_bound A X distinct _ (four _) estimate
      omega
    · obtain ⟨nd,_,mem,_⟩ := outsideCandidates_spec x b g.P u (parkingMoves mid)
      have below := fun i hi => (of_decide_eq_true ((mem i).mp hi)).2.1
      have cap := Nat.le_trans (candidate_count_le x b g.P u) (Nat.le_trans (outsideBelow_le_count disks b (Fin.le_refl _) u) crowd₀)
      apply track Y _ (by omega) cap nd below _ error roundTrip
      apply off_peg_of_no_arrival
      · exact fun i hi => (of_decide_eq_true ((mem i).mp hi)).2.2
      · intro m hm hi dstEq
        have upper := largest m.1 (below _ hi) (arrival_uses hm dstEq)
        have gt := (of_decide_eq_true ((mem _).mp hi)).1
        omega

private def diskSuffix (r : Nat) (le : r ≤ n) : List (Fin n) :=
  (List.finRange (n-r)).map (fun i => ⟨r+i.val,by have := i.isLt; omega⟩)

private theorem suffix_mem (r : Nat) (le : r ≤ n) (i : Fin n) :
    i ∈ diskSuffix r le ↔ r ≤ i.val := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    have := congrArg Fin.val eq; dsimp at this; omega
  · intro h
    have idx : i.val-r < (diskSuffix r le).length := by simp [diskSuffix]; have := i.isLt; omega
    have mem := List.getElem_mem idx
    simpa [diskSuffix,Nat.add_sub_of_le h] using mem

private theorem prefix_mem (r : Nat) (le : r ≤ n) (i : Fin n) : i ∈ diskPrefix r le ↔ i.val < r := by
  refine ⟨?_,diskPrefix_contains r le i⟩
  intro h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  exact eq ▸ j.isLt

private theorem suffix_sorted (r : Nat) (le : r ≤ n) : (diskSuffix r le).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  simpa [diskSuffix,Fin.lt_def] using h

private theorem split_move_count (r : Nat) (le : r ≤ n) (ms : List (Move n 5)) :
    movesOf (diskPrefix r le) ms + movesOf (diskSuffix r le) ms=ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [movesOf,List.countP_cons,List.length_cons,prefix_mem,suffix_mem] at ih ⊢
    by_cases h : m.1.val < r <;> simp [h,show (r ≤ m.1.val) ↔ ¬m.1.val < r by omega] <;> omega

private theorem tetra_level (n : Nat) : ∃ v, tet v ≤ n ∧ n < tet (v+1) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by decide⟩
  | succ n ih =>
    obtain ⟨v,lo,hi⟩ := ih
    by_cases boundary : n+1=tet (v+1)
    · refine ⟨v+1,by omega,?_⟩
      rw [boundary]
      change tet (v+1) < tet (v+1)+tri (v+1+1)
      rw [tri_succ (v+1)]; omega
    · exact ⟨v,by omega,by omega⟩

/-- v² large disks would already be too expensive on four pegs. Use a
four-peg level j=v+2⌊v/32⌋+1. Its triangular number fits below v²,
while its slope alone covers the upper bound for the whole five-peg tower. -/
private theorem four_price_at_square (v : Nat) (large : 4096 ≤ v) :
    2*2^v*v^2 ≤ frameFour (v^2) := by
  let j := v+2*(v/32)+1
  have times (t a s b : Nat) : (t*a)*(s*b)=(t*s)*(a*b) := by ac_rfl
  have prod := Nat.mul_le_mul (show 4*j ≤ 5*v by dsimp [j]; omega)
    (show 4*(j+1) ≤ 5*v by dsimp [j]; omega)
  rw [times,times 5 v 5 v] at prod
  have fits : tri j ≤ v^2 := by unfold tri; rw [Nat.pow_two]; omega
  have level := four_level j 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at level
  have floor := frameFour_mono fits
  rw [level] at floor
  have pow : 2*2^v*v^2 ≤ 2^j := by
    have h := Nat.mul_le_mul_left (2*2^v) (Nat.pow_le_pow_left (level_le_pow v large) 2)
    have eq : 2^j=2*2^v*(2^(v/32))^2 := by
      simp only [j,Nat.pow_succ 2 (v+2*(v/32)),Nat.pow_add]
      rw [Nat.mul_comm 2 (v/32),Nat.pow_mul]; ac_rfl
    rwa [eq]
  have big := Nat.mul_le_mul_right (2^j) (show 1 ≤ v+2*(v/32) by omega)
  rw [show costFour j=(v+2*(v/32))*2^j+1 from costFour_succ _] at floor
  omega

/-- Large-level exclusion under the deficit bound (4). Starting with just
the shortest evacuation, its final bottom b on P and the distance bounds,
choose the row, generate the marks, and compare with the five-peg split.
No window, pivot, mark count, preparation cost, or tracking inequality
is an input. The conclusion includes the central move of disk n. -/
theorem bounded_deficit_evacuation (A X P : Fin 5) (b : Fin n) (L : Nat) (large : 4096 ≤ L)
    (level : tet L ≤ b.val) (levelEnd : b.val < tet (L+1))
    (ms : List (Move n 5)) (shortest : Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms)
    (distinct : A ≠ X) (land : run (fun _ => A) ms b=P) (bottom : LargerAvoid b P (run (fun _ => A) ms))
    (deficit : frameFive (b.val+1) ≤ movesOf (diskPrefix (b.val+1) b.isLt) ms+40*2^L)
    (smaller : ∀ t, t ≤ b.val+1 → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ t, 3 ≤ t → EssentialLowerBound t 4 ((frameFour t+7)/4)) :
    frameFive (n+1) ≤ 2*ms.length+1 := by
  cases L with
  | zero => omega
  | succ v =>
    let r := b.val+1
    let g : MarkProblem n := ⟨P,A,X,diskPrefix r b.isLt,diskSuffix r b.isLt⟩
    let ℓ := movesOf g.small ms
    let d := frameFive r-ℓ
    have len : g.small.length=r := by simp [g,diskPrefix]
    have sizes : r+g.big.length=n := by simp [g,diskSuffix]; have := b.isLt; dsimp [r]; omega
    have cost : ℓ+movesOf g.big ms=ms.length := split_move_count r b.isLt ms
    have ordered : g.Ordered := by
      intro i hi j hj
      have lo := (prefix_mem r b.isLt i).mp hi
      have hi := (suffix_mem r b.isLt j).mp hj
      omega
    have sorted : g.big.Pairwise (· < ·) := suffix_sorted r b.isLt
    have usable : P ≠ A ∧ P ≠ X := land ▸ shortest.evacuated b
    have mem : b ∈ g.small := diskPrefix_contains r b.isLt b (Nat.lt_succ_self _)
    have off := (larger_avoid_of_final_bottom shortest usable bottom).mono
      (B := OffPeg P g.big) (fun _ avoid i hi => avoid i (ordered b mem i hi))
    let a := omitPeg P A
    let x := omitPeg P X
    have ne : a ≠ x := fun eq => distinct (omit_inj usable.1.symm usable.2.symm eq)
    have finish : Evacuated (fun q => q ≠ a ∧ q ≠ x) (onFour P g.big (run (fun _ => A) ms)) := by
      intro i
      have outside := off.finish _ (List.get_mem _ i)
      have finalPos := shortest.evacuated (g.big.get i)
      exact ⟨fun eq => finalPos.1 (omit_inj outside usable.1.symm eq),
        fun eq => finalPos.2 (omit_inj outside usable.2.symm eq)⟩
    by_cases short : ℓ < frameFive r
    · let choice := if d < 8*2^(v+1) then CutoffCase.first else CutoffCase.second
      let lim : Limits n := ⟨b,frameFive r,choice.row.C*2^(v+1),2*choice.row.pileSize⟩
      have bounds : RowBounds choice (2^(v+1)) d 0 := by
        change frameFive r ≤ ℓ+40*2^(v+1) at deficit
        dsimp only [choice]
        split <;> dsimp [RowBounds,d] <;> omega
      obtain ⟨early,bs,schedule,path,valid,marks,_⟩ := g.schedule_from_tower lim A ms ordered
        (diskPrefix_sorted r b.isLt) distinct usable.1.symm usable.1.symm usable.2.symm shortest.legal off
        (fun i _ => shortest.evacuated i) (by rw [len]; exact smaller _ (Nat.le_refl _)) short
      obtain ⟨blocks,schedule',_,_,allowance⟩ := g.mark_budget_from_induction choice lim (v+1) large rfl
        level levelEnd rfl rfl rfl smaller fiveEssential fourEssential ms shortest distinct ordered short land bottom
      rw [schedule] at schedule'
      obtain rfl := Option.some.inj schedule'
      let init : ParkingBlock n := ⟨a,early,.auxiliary⟩
      change choice.row.denominator*((markCount .ordinary (init::bs)+10)*frameFour choice.row.towerSize) ≤ _ at allowance
      have budget : choice.row.denominator*((markCount .ordinary bs+10)*frameFour choice.row.towerSize) ≤ 2^(v+1) := by
        simpa [markCount,List.countP_cons,init] using allowance
      have eq : parkingMoves (init::bs)=ms := path
      let e := r-tet (v+1)
      have size : r=tet (v+1)+e := by dsimp [r,e]; omega
      have ep : 0 < e := by dsimp [e,r]; omega
      have room : e ≤ tri (v+2) := by change b.val < tet (v+1)+tri (v+2) at levelEnd; dsimp [e,r]; omega
      have estimate := schedule_split g choice lim v e d ℓ large ep room size rfl rfl rfl bounds
        (by dsimp [d]; omega) (show ℓ+d=frameFive r by dsimp [d]; omega) rfl ordered sorted usable.1.symm
        smaller four init rfl bs marks (eq ▸ shortest.legal) valid (eq ▸ off) a x ne rfl (eq ▸ finish)
        (congrArg (movesOf g.small) eq.symm) budget
      change frameFive (r+g.big.length+1) ≤ 2*(ℓ+movesOf g.big (parkingMoves (init::bs)))+1 at estimate
      rwa [eq,sizes,cost] at estimate
    · obtain ⟨path,legal,endEq,price⟩ := replay_off_peg P g.big sorted (fun _ => A) ms shortest.legal off
      have beginEq : onFour P g.big (fun _ => A) = fun _ => a := rfl
      rw [beginEq] at legal endEq
      have feas : EvacuationLength g.big.length a x path.length := ⟨path,legal,endEq ▸ finish,rfl⟩
      have best := (evacuationDistance_spec feas).2
      have affordable : frameFive (r-0)+evacuationDistance (0+g.big.length) a x ≤ ℓ+movesOf g.big ms := by
        simp only [Nat.sub_zero,Nat.zero_add]; omega
      have estimate := split_lower_bound a x ne (Nat.zero_le r) (four _) affordable
      rwa [sizes,cost] at estimate

/-- For a short evacuation at tower level v, every occupied final peg
has bottom at level at least v-2. This establishes the entrance condition
L ≥ 4096 used by the endgame. -/
theorem bottom_level_of_short_evacuation (A X P : Fin 5) (b : Fin n) (v : Nat) (large : 4098 ≤ v)
    (lo : tet v ≤ n) (hi : n < tet (v+1)) (ms : List (Move n 5))
    (shortest : Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms) (ne : A ≠ X)
    (land : run (fun _ => A) ms b=P) (bottom : LargerAvoid b P (run (fun _ => A) ms))
    (short : 2*ms.length+1 < frameFive (n+1))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t)) :
    ∃ L, v-2 ≤ L ∧ L ≤ v ∧ tet L ≤ b.val ∧ b.val < tet (L+1) := by
  let big := diskSuffix (b.val+1) b.isLt
  have used : P ≠ A ∧ P ≠ X := land ▸ shortest.evacuated b
  have off := (larger_avoid_of_final_bottom shortest used bottom).mono (B := OffPeg P big)
    (fun _ avoid i mem => avoid i ((suffix_mem _ b.isLt i).mp mem))
  obtain ⟨out,legal,endEq,len⟩ := replay_off_peg P big (suffix_sorted _ b.isLt) _ ms shortest.legal off
  let a := omitPeg P A
  let x := omitPeg P X
  have init : onFour P big (fun _ => A)=fun _ => a := rfl
  rw [init] at legal endEq
  have feasible : EvacuationLength big.length a x out.length := by
    refine ⟨out,legal,?_,rfl⟩
    rw [endEq]
    intro i
    have apart := off.finish _ (List.get_mem _ i)
    have safe := shortest.evacuated (big.get i)
    exact ⟨fun eq => safe.1 (omit_inj apart used.1.symm eq),fun eq => safe.2 (omit_inj apart used.2.symm eq)⟩
  have price := tower_bound_at_evacuation (fun h => ne (omit_inj used.1.symm used.2.symm h)) feasible (four _)
  have time : movesOf big ms ≤ ms.length := List.countP_le_length
  let e := n+1-tet v
  have coord : n+1=tet v+e := by dsimp [e]; omega
  have room : e ≤ tri (v+1) := by change n < tet v+tri (v+1) at hi; dsimp [e]; omega
  have upper := (level_sizes (show 4096 ≤ v by omega) room).2
  rw [←coord] at upper
  have cap : big.length < v^2 := by
    by_cases le : v^2 ≤ big.length
    · have high := Nat.le_trans (four_price_at_square v (by omega)) (frameFour_mono (Nat.le_trans le (Nat.le_succ _)))
      change 2*2^v*v^2 ≤ frameFour (big.length+1) at high
      omega
    · omega
  have gap := two_level_difference (v-2)
  rw [show v-2+2=v by omega] at gap
  have lenBig : big.length=n-(b.val+1) := by simp [big,diskSuffix]
  have bv := b.isLt
  obtain ⟨L,left,right⟩ := tetra_level b.val
  refine ⟨L,?_,?_,left,right⟩
  · by_cases h : v-2 ≤ L
    · exact h
    · have bad := tet_mono (show L+1 ≤ v-2 by omega)
      omega
  · by_cases h : L ≤ v
    · exact h
    · have bad := tet_mono (show v+1 ≤ L by omega)
      omega

/-- Necessary condition on a counterexample of n+1 disks, under the
smaller-tower induction hypothesis and the stated distance bounds. The
same shortest evacuation works for every choice of an occupied peg and
its bottom disk. Above the original cutoff, each such bottom has a level
at least 4096 and its small-move deficit must strictly exceed 40·2^L. -/
theorem counterexample_requires_large_deficit (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (huge : 11478429700 < n+1)
    (smaller : ∀ t, t ≤ n → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ t, 3 ≤ t → EssentialLowerBound t 4 ((frameFour t+7)/4)) :
    ∃ (A X : Fin 5) (ms : List (Move n 5)), A ≠ X ∧
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ 2*ms.length+1 < frameFive (n+1) ∧
      ∀ (P : Fin 5) (b : Fin n), run (fun _ => A) ms b=P → LargerAvoid b P (run (fun _ => A) ms) →
        ∃ L, 4096 ≤ L ∧ tet L ≤ b.val ∧ b.val < tet (L+1) ∧
          40*2^L < frameFive (b.val+1)-movesOf (diskPrefix (b.val+1) b.isLt) ms := by
  obtain ⟨A,X,ms,ne,shortest,short⟩ := short_evacuation_of_tower_failure failure
  refine ⟨A,X,ms,ne,shortest,short,?_⟩
  intro P b landed bottom
  obtain ⟨v,lo,hi⟩ := tetra_level n
  have threshold : tet 4098=11478429700 := by rw [tet_formula]
  have vlarge : 4098 ≤ v := by
    by_cases h : 4098 ≤ v
    · exact h
    · have := tet_mono (show v+1 ≤ 4098 by omega)
      omega
  obtain ⟨L,lower,_,level,levelEnd⟩ := bottom_level_of_short_evacuation A X P b v vlarge lo hi ms shortest ne
    landed bottom short four
  have large : 4096 ≤ L := by omega
  refine ⟨L,large,level,levelEnd,?_⟩
  by_cases fits : frameFive (b.val+1) ≤ movesOf (diskPrefix (b.val+1) b.isLt) ms+40*2^L
  · have bound := bounded_deficit_evacuation A X P b L large level levelEnd ms shortest ne landed bottom
      fits (fun t ht => smaller t (Nat.le_trans ht b.isLt)) four (fiveEssential L large) fourEssential
    omega
  · omega

/-- Conditional original cutoff for a least counterexample. It suffices
to prove (4) for one occupied final peg of each candidate evacuation.
The level and all subsequent choices are handled by the preceding theorem. -/
theorem least_failure_le_original_cutoff (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ t, t ≤ n → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ t, 3 ≤ t → EssentialLowerBound t 4 ((frameFour t+7)/4))
    (deficit : 11478429700 < n+1 → ∀ (A X : Fin 5) (ms : List (Move n 5)), A ≠ X →
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms → 2*ms.length+1 < frameFive (n+1) →
      ∃ (P : Fin 5) (b : Fin n), run (fun _ => A) ms b=P ∧ LargerAvoid b P (run (fun _ => A) ms) ∧
        ∀ L, 4096 ≤ L → tet L ≤ b.val → b.val < tet (L+1) →
          frameFive (b.val+1) ≤ movesOf (diskPrefix (b.val+1) b.isLt) ms+40*2^L) :
    n+1 ≤ 11478429700 := by
  by_cases huge : 11478429700 < n+1
  · obtain ⟨A,X,ms,ne,shortest,short,obstruction⟩ := counterexample_requires_large_deficit failure huge smaller
      four fiveEssential fourEssential
    obtain ⟨P,b,land,bottom,small⟩ := deficit huge A X ms ne shortest short
    obtain ⟨L,large,lo,hi,over⟩ := obstruction P b land bottom
    have bound := small L large lo hi
    omega
  · omega


/-- Pick the smallest of the bottom disks of all occupied final pegs. -/
private theorem smallest_bottom (c : Board n 5) (pos : 0 < n) :
    ∃ b, LargerAvoid b (c b) c ∧ ∀ i, ∃ d, b ≤ d ∧ c d = c i := by
  have onPeg (i : Fin n) : ∃ d, c d = c i ∧ LargerAvoid d (c d) c := by
    let A := fun k => ∃ d : Fin n, k+d.val=n ∧ c d=c i
    have ex : ∃ k, A k := ⟨n-i.val,i,by have := i.isLt; omega,rfl⟩
    obtain ⟨k,⟨d,sum,same⟩,least⟩ := least_witness ex
    refine ⟨d,same,?_⟩
    intro e he eq
    have smaller := least (n-e.val) ⟨e,by have := e.isLt; omega,eq.trans same⟩
    omega
  let B := fun k => ∃ b : Fin n, b.val=k ∧ LargerAvoid b (c b) c
  obtain ⟨b,_,hb⟩ := onPeg ⟨0,pos⟩
  obtain ⟨k,⟨b,rank,hb⟩,least⟩ := least_witness (show ∃ k, B k from ⟨_,b,rfl,hb⟩)
  refine ⟨b,hb,?_⟩
  intro i
  obtain ⟨d,peg,hd⟩ := onPeg i
  have le := least d.val ⟨d,rfl,hd⟩
  exact ⟨d,show b.val ≤ d.val by omega,peg⟩

/-- For an oversized least counterexample both obstructions hold at the
same bottom: the deficit exceeds 40·2^L and there are at least 20L larger
disks. No phase decomposition or estimate on the tail is assumed. -/
theorem counterexample_requires_many_large_disks
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1))) (huge : 11478429700 < n+1)
    (smaller : ∀ t, t ≤ n → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12))) :
    ∃ (A X : Fin 5) (ms : List (Move n 5)) (b : Fin n) (L : Nat),
      A ≠ X ∧ Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧
      2*ms.length+1 < frameFive (n+1) ∧ LargerAvoid b (run (fun _ => A) ms b) (run (fun _ => A) ms) ∧
      (∀ i, ∃ d, b ≤ d ∧ run (fun _ => A) ms d = run (fun _ => A) ms i) ∧
      4096 ≤ L ∧ tet L ≤ b.val ∧ b.val < tet (L+1) ∧
      40*2^L < frameFive (b.val+1)-movesOf (diskPrefix (b.val+1) b.isLt) ms ∧
      20*L ≤ n-(b.val+1) := by
  obtain ⟨A,X,ms,ne,shortest,short,deficit⟩ := counterexample_requires_large_deficit
    failure huge smaller four fiveEssential fourEssential
  obtain ⟨b,hb,minimal⟩ := smallest_bottom (run (fun _ => A) ms) (by omega)
  obtain ⟨L,large,lo,hi,over⟩ := deficit _ b rfl hb
  refine ⟨A,X,ms,b,L,ne,shortest,short,hb,minimal,large,lo,hi,over,Nat.le_of_not_gt ?_⟩
  intro few
  have bound := Essential.few_large_evacuation L large b lo hi few
    (fun k hk => smaller k (Nat.le_trans hk b.isLt)) fourEssential (seed L large)
    A ms shortest.legal (shortest.evacuated b).1 minimal
  omega


/-- The two rank groups and the final peg used by the parking schedule. -/
def bottomProblem (A X : Fin 5) (ms : List (Move n 5)) (b : Fin n) : MarkProblem n :=
  ⟨run (fun _ => A) ms b,A,X,diskPrefix (b.val+1) b.isLt,diskSuffix (b.val+1) b.isLt⟩

/-- The remaining fee comparison in (4). The initial and terminal transfers
are included in the literal schedule bound used by parking_evacuation. -/
def AffordableSplit (L z : Nat) (blocks : List (ParkingBlock n)) : Prop :=
  ∃ j, z ≤ j ∧ j ≤ tri L ∧ (blocks.length+1)*frameFour j ≤ (j-z)*2^(L-1)

/-- Every oversized least counterexample produces an actual schedule with an
interior index 41 ≤ z < Z on which every candidate split exceeds its allowance. -/
theorem counterexample_requires_costly_marks
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1))) (huge : 11478429700 < n+1)
    (smaller : ∀ t, t ≤ n → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L-11)) 5 ((L-12)*2^(L-17))) :
    ∃ (A X : Fin 5) (ms : List (Move n 5)) (b : Fin n) (L : Nat),
      A ≠ X ∧ Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧
      2*ms.length+1 < frameFive (n+1) ∧ 4096 ≤ L ∧ tet L ≤ b.val ∧ b.val < tet (L+1) ∧
      let g := bottomProblem A X ms b
      let z := Saturated.deficitCut L (b.val+1) (movesOf g.small ms)
      LargerAvoid b g.P (run (fun _ => A) ms) ∧
      (∀ i, ∃ d, b ≤ d ∧ run (fun _ => A) ms d = run (fun _ => A) ms i) ∧
      41 ≤ z ∧ z < Saturated.cap L ∧ ∃ blocks,
      g.schedule ⟨b,frameFive (b.val+1),0,0⟩ A ms = some blocks ∧ parkingMoves blocks = ms ∧
      LegalParking g.P g.big (fun _ => A) blocks ∧ ¬ AffordableSplit L z blocks := by
  obtain ⟨A,X,ms,ne,shortest,short,obstruction⟩ := counterexample_requires_large_deficit
    failure huge smaller four fiveEssential fourEssential
  obtain ⟨b,bottom,minimal⟩ := smallest_bottom (run (fun _ => A) ms) (by omega)
  obtain ⟨L,large,lo,hi,over⟩ := obstruction _ b rfl bottom
  let r := b.val+1
  let g := bottomProblem A X ms b
  let ℓ := movesOf g.small ms
  let z := Saturated.deficitCut L r ℓ
  have sub := fun t (h : t ≤ r) => smaller t (Nat.le_trans h b.isLt)
  have unsat : z < Saturated.cap L := Saturated.deficitCut_lt_cap L large b lo hi sub fourEssential
    (seed L large) A ms shortest.legal (shortest.evacuated b).1 minimal
  have success : frameFive (r-z) ≤ ℓ := (Saturated.deficitCut_spec L r ℓ).1.resolve_left (Nat.ne_of_lt unsat)
  change 40*2^L < frameFive r-ℓ at over
  have room : r-tet L ≤ tri (L+1) := by change b.val < tet L+tri (L+1) at hi; dsimp [r]; omega
  have order : 41 ≤ z := by
    apply Nat.le_of_not_gt
    intro small
    have rank := tet_mono (show 10 ≤ L by omega)
    change 220 ≤ tet L at rank
    have slope := five_slope (j := L) (r := r) (e := r-tet L) (y := z)
      (by dsimp [r]; omega) room (by dsimp [r]; omega)
    have clamp := Nat.mul_le_mul_left (2^L) (show z ≤ 40 by omega)
    rw [Nat.mul_comm _ 40] at clamp; omega
  have len : g.small.length=r := by simp [g,bottomProblem,diskPrefix,r]
  have sizes : r+g.big.length=n := by simp [g,bottomProblem,r,diskSuffix]; have := b.isLt; omega
  have sorted := suffix_sorted r b.isLt
  have ordered : g.Ordered := by
    intro i hi j hj
    have lower := (prefix_mem r b.isLt i).mp hi
    have upper := (suffix_mem r b.isLt j).mp hj
    omega
  have used : g.P ≠ A ∧ g.P ≠ X := shortest.evacuated b
  have off := (larger_avoid_of_final_bottom shortest used bottom).mono (B := OffPeg g.P g.big)
    (fun _ avoid i mem => avoid i ((suffix_mem r b.isLt i).mp mem))
  let lim : Limits n := ⟨b,frameFive r,0,0⟩
  have lower : TowerLowerBound g.small.length 5 lim.W := by rw [len]; exact sub r (Nat.le_refl _)
  obtain ⟨early,bs,scheduled,split,valid,_⟩ := g.schedule_from_tower lim A ms ordered
    (diskPrefix_sorted r b.isLt) ne used.1.symm used.1.symm used.2.symm shortest.legal off
    (fun i _ => shortest.evacuated i) lower (show ℓ < frameFive r by omega)
  let blocks := ⟨omitPeg g.P A,early,.auxiliary⟩::bs
  have moves : parkingMoves blocks = ms := split
  refine ⟨A,X,ms,b,L,ne,shortest,short,large,lo,hi,bottom,minimal,order,unsat,blocks,scheduled,moves,valid,?_⟩
  change ¬ AffordableSplit L z blocks
  intro ⟨j,zj,jfit,affordable⟩
  have saving := Saturated.saving_between_cuts L r z j (by omega) (by dsimp [r]; omega)
    (by dsimp [r]; omega) zj jfit
  let a := omitPeg g.P A
  let x := omitPeg g.P X
  have distinct : a ≠ x := fun eq => ne (omit_inj used.1.symm used.2.symm eq)
  obtain ⟨safe,sa,sx⟩ := spare_peg (by decide) a x
  have finish : Evacuated (fun q => q ≠ a ∧ q ≠ x) (onFour g.P g.big (run (fun _ => A) (parkingMoves blocks))) := by
    rw [moves]
    intro i
    have free := off.finish _ (List.get_mem _ i)
    have last := shortest.evacuated (g.big.get i)
    exact ⟨fun eq => last.1 (omit_inj free used.1.symm eq),fun eq => last.2 (omit_inj free used.2.symm eq)⟩
  have fee := parking_evacuation j _ (frameFour_costs j) g.P a x safe sa sx g.big sorted
    (fun _ => A) blocks valid rfl finish
  rw [moves] at fee
  have triFits : tri L ≤ r := by
    cases L with
    | zero => exact Nat.zero_le _
    | succ l => change tet l+tri (l+1) ≤ b.val at lo; dsimp [r]; omega
  have tower := split_lower_bound (r := r) (k := g.big.length) (j := j) (ℓ := ℓ) (N := movesOf g.big ms)
    a x distinct (by omega) (four _) (by omega)
  have total : ℓ+movesOf g.big ms=ms.length := split_move_count r b.isLt ms
  rw [sizes,total] at tower; omega


/-- At the original cutoff the only additional interior estimate required
is one affordable virtual tower on each generated candidate schedule. -/
theorem least_failure_le_cutoff_of_interior_marks
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ t, t ≤ n → TowerLowerBound t 5 (frameFive t))
    (four : ∀ t, TowerLowerBound t 4 (frameFour t))
    (fiveEssential : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : ∀ L : Nat, 4096 ≤ L → EssentialLowerBound (tet (L-11)) 5 ((L-12)*2^(L-17)))
    (marks : 11478429700 < n+1 → ∀ (A X : Fin 5) (ms : List (Move n 5)) (b : Fin n) (L : Nat),
      A ≠ X → Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms → 2*ms.length+1 < frameFive (n+1) →
      4096 ≤ L → tet L ≤ b.val → b.val < tet (L+1) →
      let g := bottomProblem A X ms b
      let z := Saturated.deficitCut L (b.val+1) (movesOf g.small ms)
      LargerAvoid b g.P (run (fun _ => A) ms) →
      (∀ i, ∃ d, b ≤ d ∧ run (fun _ => A) ms d = run (fun _ => A) ms i) →
      41 ≤ z → z < Saturated.cap L → ∀ blocks,
      g.schedule ⟨b,frameFive (b.val+1),0,0⟩ A ms = some blocks → parkingMoves blocks = ms →
      LegalParking g.P g.big (fun _ => A) blocks → AffordableSplit L z blocks) :
    n+1 ≤ 11478429700 := by
  apply Nat.le_of_not_gt
  intro huge
  obtain ⟨A,X,ms,b,L,ne,shortest,short,large,lo,hi,bottom,minimal,first,last,
      blocks,scheduled,replay,legal,expensive⟩ :=
    counterexample_requires_costly_marks failure huge smaller four fiveEssential fourEssential seed
  exact expensive (marks huge A X ms b L ne shortest short large lo hi bottom minimal first last
    blocks scheduled replay legal)


/-- Original explicit cutoff with no deficit or mark-budget premise.
The distance inputs are the four-peg transfer and essential bounds and
Grosu's five-peg essential lower bound at tetrahedral sizes. -/
theorem least_failure_le_cutoff_from_distances
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (four : ∀ k, TowerLowerBound k 4 (frameFour k))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (five : ∀ w : Nat, 7 ≤ w → EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6))) :
    n+1 ≤ 11478429700 := by
  have weak (w : Nat) (big : 7 ≤ w) : EssentialLowerBound (tet w) 5 (2^(w-7)) := by
    intro c ms legal hit
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-7 ≤ w-6 by omega)
    have coefficient := Nat.mul_le_mul_right (2^(w-6)) (show 1 ≤ w-1 by omega)
    rw [Nat.one_mul] at coefficient
    exact Nat.le_trans power (Nat.le_trans coefficient (five w big c ms legal hit))
  apply least_failure_le_cutoff_of_interior_marks failure smaller four (fun L large => weak _ (by omega)) fourEssential
    (fun L large => by
      have bound := five (L-11) (by omega)
      simpa only [Nat.sub_sub] using bound)
  intro huge A X ms b L ne shortest short large lo hi
  let g := bottomProblem A X ms b
  let r := b.val+1
  let ℓ := movesOf g.small ms
  let z := Saturated.deficitCut L r ℓ
  dsimp only
  intro bottom minimal first last blocks scheduled _ _
  have sub (k : Nat) (h : k ≤ r) := smaller k (Nat.le_trans h b.isLt)
  have seed := five (L-11) (by omega)
  have witness : z ≤ Saturated.witness L := Saturated.deficitCut_le_witness L large b lo hi sub fourEssential
    (by simpa only [Nat.sub_sub] using seed) A ms shortest.legal (shortest.evacuated b).1 minimal
  have spec := (Saturated.deficitCut_spec L r ℓ).2
  have earlier (y : Nat) (before : y < z) : ℓ < frameFive (r-y) := by
    apply Nat.lt_of_not_ge
    intro paid
    have le : z ≤ y := spec y (Or.inr paid)
    omega
  change 41 ≤ z at first
  have prev := earlier (z-1) (by omega)
  have less := earlier 0 (by omega)
  rw [Nat.sub_zero] at less
  have ordered : g.Ordered := by
    intro i il d dh
    have a := (prefix_mem r b.isLt i).mp il
    have f := (suffix_mem r b.isLt d).mp dh
    omega
  obtain ⟨j,afterCut,fit,fee⟩ := g.interior_split L large b rfl lo hi sub fourEssential (weak (L-L/32) (by omega))
    ms shortest ne ordered rfl bottom z first witness prev less blocks scheduled
  exact ⟨j,Nat.le_of_lt afterCut,fit,fee⟩

/-- Under exactly the three published distance inputs, proving the five-peg
lower bound through the cutoff suffices for towers of every size. -/
theorem all_sizes_of_finite_check
    (four : ∀ k, TowerLowerBound k 4 (frameFour k))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (five : ∀ w : Nat, 7 ≤ w → EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6)))
    (checked : ∀ k, k ≤ 11478429700 → TowerLowerBound k 5 (frameFive k)) :
    ∀ k, TowerLowerBound k 5 (frameFive k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k ≤ 11478429700
    · exact checked k small
    · apply Classical.byContradiction
      intro failure
      cases k with
      | zero => omega
      | succ m => exact small (least_failure_le_cutoff_from_distances failure
          (fun t le => ih t (by omega)) four fourEssential five)

/-- The five-peg distance estimate follows from the four-peg essential
bound by Grosu's induction. Only four-peg literature inputs remain. -/
theorem least_failure_le_cutoff_from_four_pegs
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (four : ∀ k, TowerLowerBound k 4 (frameFour k))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4)) :
    n+1 ≤ 11478429700 :=
  least_failure_le_cutoff_from_distances failure smaller four fourEssential (Grosu.five_tetrahedral fourEssential)

theorem all_sizes_of_finite_check_from_four_pegs
    (four : ∀ k, TowerLowerBound k 4 (frameFour k))
    (fourEssential : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (checked : ∀ k, k ≤ 11478429700 → TowerLowerBound k 5 (frameFive k)) :
    ∀ k, TowerLowerBound k 5 (frameFive k) :=
  all_sizes_of_finite_check four fourEssential (Grosu.five_tetrahedral fourEssential) checked

/-- Only Bousch's two-empty-peg distance theorem is supplied externally. -/
theorem least_failure_le_cutoff_from_bousch
    (failure : ¬ TowerLowerBound (n+1) 5 (frameFive (n+1)))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (metric : Grosu.BouschDistance) : n+1 ≤ 11478429700 :=
  least_failure_le_cutoff_from_four_pegs failure smaller (Grosu.four_tower_of_bousch metric)
    (Grosu.four_essential_of_bousch metric)

theorem all_sizes_of_finite_check_from_bousch
    (metric : Grosu.BouschDistance)
    (checked : ∀ k, k ≤ 11478429700 → TowerLowerBound k 5 (frameFive k)) :
    ∀ k, TowerLowerBound k 5 (frameFive k) :=
  all_sizes_of_finite_check_from_four_pegs (Grosu.four_tower_of_bousch metric)
    (Grosu.four_essential_of_bousch metric) checked

end Hanoi.MarkProblem
