import HanoiInterior

namespace Hanoi.MarkProblem
open FrameLevels IntervalBound Interior
variable {n : Nat} (g : MarkProblem n)

/-- Every completed interval either costs H small moves, or earns q units
of reciprocal credit. Reserve one interval for the unfinished final block. -/
private theorem schedule_charge (lim : Limits n) (ms : List (Move n 5)) (H q : Nat) (P : Nat → Nat)
    (mono : ∀ i j, i ≤ j → P i ≤ P j)
    (pays : ∀ pre (b : ParkingBlock n) rest, ms=pre++(b.moves++rest) →
      LegalPath (fun _ => g.A) pre → LegalPath (run (fun _ => g.A) pre) b.moves →
      g.Swept (run (fun _ => g.A) pre) b.moves →
      H ≤ movesOf g.small b.moves ∨
        P (movesOf g.small pre)+q ≤ P (movesOf g.small pre+movesOf g.small b.moves))
    (front : List (Move n 5)) (bs : List (ParkingBlock n)) (split : ms=front++parkingMoves bs)
    (legal : LegalPath (fun _ => g.A) front) (valid : LegalParking g.P g.big (run (fun _ => g.A) front) bs)
    (marks : g.Marked lim (movesOf g.small front) (run (fun _ => g.A) front) bs) :
    (H*q)*bs.length+H*P (movesOf g.small front) ≤
      H*q+q*movesOf g.small (parkingMoves bs)+H*P (movesOf g.small ms) := by
  induction bs generalizing front with
  | nil => simp [parkingMoves,split,movesOf]
  | cons b bs ih =>
    let i := movesOf g.small front
    let m := movesOf g.small b.moves
    have eq : run (fun _ => g.A) (front++b.moves)=run (run (fun _ => g.A) front) b.moves := run_append ..
    have cost : movesOf g.small (front++b.moves)=i+m := List.countP_append
    have sum : movesOf g.small (parkingMoves (b::bs))=m+movesOf g.small (parkingMoves bs) := List.countP_append
    have all : i+(m+movesOf g.small (parkingMoves bs))=movesOf g.small ms := by
      rw [split]; change _=movesOf g.small (front++parkingMoves (b::bs))
      rw [show movesOf g.small (front++parkingMoves (b::bs))=i+movesOf g.small (parkingMoves (b::bs)) from List.countP_append,sum]
    have step := Nat.mul_le_mul_left H (mono i (i+m) (by omega))
    rw [sum,Nat.mul_add q,List.length_cons,Nat.mul_succ]
    change _+H*P i ≤ _
    by_cases done : bs=[]
    · subst bs; simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
      have p := Nat.mul_le_mul_left H (mono i (movesOf g.small ms) (by omega))
      omega
    · have next := ih (front++b.moves) (by simpa [parkingMoves,List.append_assoc] using split)
        ((legalPath_append ..).mpr ⟨legal,valid.1⟩) (eq ▸ valid.2.2.2) (by rw [eq,cost]; exact marks.2.2.2.2)
      rw [cost] at next
      rcases pays front b (parkingMoves bs) split legal valid.1 (marks.2.2.2.1 done) with long | credit
      · have paid := Nat.mul_le_mul_left q long
        change q*H ≤ q*m at paid; rw [Nat.mul_comm q H] at paid
        omega
      · change P i+q ≤ P (i+m) at credit
        have paid := Nat.mul_le_mul_left H credit
        rw [Nat.mul_add] at paid; omega

/-- Cancel the common denominator and block threshold. The two transfers
beside the marked list and the last incomplete block all consume slack. -/
private theorem combine_fees (H q s F d m T V : Nat) (hp : 0 < H) (qp : 0 < q)
    (count : H*q*m ≤ H*q+q*T+H*V)
    (tail : 4*F*V+s*q ≤ 4*d*(s*q)) (ends : 24*F ≤ s) (long : 8*F*T ≤ H*s) :
    (m+2)*F ≤ d*s := by
  have extra : H*(12*F)+4*F*T ≤ H*s := by
    have a := Nat.mul_le_mul_left H ends
    have b : H*(24*F)=2*(H*(12*F)) := by change H*((2*12)*F)=_; ac_rfl
    have c : 8*F*T=2*(4*F*T) := by change (2*4)*F*T=_; ac_rfl
    omega
  have overhead := Nat.mul_le_mul_right q extra
  have tail' := Nat.mul_le_mul_left H tail
  have allow : H*(12*F)*q + 4*F*T*q + H*(4*F*V) ≤ 4*(H*q)*(d*s) := by
    rw [Nat.add_mul] at overhead
    rw [Nat.mul_add] at tail'
    have eq : H*(s*q)=H*s*q := by ac_rfl
    have top : H*(4*d*(s*q))=4*(H*q)*(d*s) := by ac_rfl
    omega
  apply Nat.le_of_mul_le_mul_left (c := 4*(H*q)) _ (by exact Nat.mul_pos (by decide) (Nat.mul_pos hp qp))
  calc
    _ = 4*F*(H*q*m) + 8*F*(H*q) := by
      rw [Nat.add_mul,Nat.mul_add]
      congr 1
      · ac_rfl
      · change _=(2*4)*F*(H*q); ac_rfl
    _ ≤ 4*F*(H*q+q*T+H*V)+8*F*(H*q) := Nat.add_le_add_right (Nat.mul_le_mul_left _ count) _
    _ = H*(12*F)*q+4*F*T*q+H*(4*F*V) := by
      rw [Nat.mul_add,Nat.mul_add,show H*(12*F)*q=4*F*(H*q)+8*F*(H*q) by
        rw [show 12=4+8 by decide,Nat.add_mul,Nat.mul_add,Nat.add_mul]; congr 1 <;> ac_rfl]
      ac_rfl
    _ ≤ _ := allow


private theorem interior_block {L r z ℓ j : Nat} (E : Estimates L r z ℓ j)
    (b : Fin n) (size : r=b.val+1) (below : List (Fin n)) (groups : g.small=below++[b])
    (len : g.small.length=r) (sorted : g.small.Pairwise (· < ·)) (allSmall : ∀ d, d ≤ b → d ∈ g.small)
    (ne : g.A ≠ g.P) (srcLegal : ∀ k, k ≤ r → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (five : EssentialLowerBound (g.low E.t).length 5 E.G)
    (ms : List (Move n 5)) (legal : LegalPath (fun _ => g.A) ms) (land : run (fun _ => g.A) ms b=g.P)
    (total : ℓ=movesOf g.small ms) (zlo : 41 ≤ z) (q : Nat)
    (div : ∀ v k, v < 40+r → k ≤ v → distanceFormula v k ∣ q)
    (pre : List (Move n 5)) (block : ParkingBlock n) (rest : List (Move n 5))
    (eq : ms=pre++(block.moves++rest)) (preLegal : LegalPath (fun _ => g.A) pre)
    (blockLegal : LegalPath (run (fun _ => g.A) pre) block.moves) (sweep : g.Swept (run (fun _ => g.A) pre) block.moves) :
    let P := potential E.D E.h q (2*z-3) (40+r)
    feeThreshold L j ≤ movesOf g.small block.moves ∨
      P (movesOf g.small pre)+q ≤ P (movesOf g.small pre+movesOf g.small block.moves) := by
  let c := run (fun _ => g.A) pre
  let i := movesOf g.small pre
  let m := movesOf g.small block.moves
  let y := (g.outer E.t c).length
  let B := E.t*(frameFive E.t+1)
  have yr : y ≤ r := len ▸ List.length_filter_le ..
  have hsort := sorted
  rw [groups] at hsort
  have prep := g.kept_preparation E.t c below (List.pairwise_append.mp hsort).1
  have kept : TowerLowerBound (g.small.length-y) 5 (frameFive (r-y)) := by rw [len]; exact srcLegal _ (Nat.sub_le ..)
  have money : i+m ≤ ℓ := by
    rw [total,eq]
    show movesOf g.small pre + movesOf g.small block.moves ≤ _
    simp only [movesOf_append]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  by_cases cost : feeThreshold L j ≤ m
  · exact Or.inl cost
  have cheap : m < E.G := by have := E.expensive; omega
  by_cases landed : c b = g.P
  · right
    obtain ⟨left,right,pe⟩ := arrival_split b g.P (fun _ => g.A) pre ne landed
    have bound := g.after_landing_bound E.t b below groups sorted allSmall g.A left right
      (pe ▸ preLegal) (pe ▸ landed) (frameFive r) (frameFive (r-y)) B (size ▸ srcLegal r (Nat.le_refl _))
      (pe ▸ kept) (pe ▸ prep)
    rw [←pe] at bound
    have bins := E.after i y yr bound
    have endBin := E.lastBin
    have h := E.width
    let start := 2*z-3
    have pos : 0 < start*E.h := Nat.mul_pos (by dsimp [start]; omega) h
    apply interval_credit (y := y) h (by omega) (by change i < E.D; dsimp [start] at pos; omega)
      (by change i+m+_ ≤ E.D; omega) bins div
    intro v k hk low high
    have small := (four (tri v+k) (by omega)).mono high
    rw [four_formula v k hk] at small
    exact g.cheap_interval_four E.t E.G five c block.moves sorted blockLegal sweep cheap _ small
  · left
    have finish : run c (block.moves++rest) b=g.P := by rw [eq,run_append] at land; exact land
    obtain ⟨next,tail,arr⟩ := arrival_split b g.P c _ landed finish
    have all : ms=pre++(next++(b,g.P)::tail) := by rw [eq,arr]
    have before := g.before_landing_bound E.t b below groups sorted (by have := E.rank; omega)
      g.A ne pre next tail (all ▸ legal) landed (frameFive (r-y)) B kept prep
    have spent : movesOf g.small (pre++next) ≤ ℓ := by
      rw [total,all]; simp only [movesOf,List.countP_append]; omega
    have fee := E.before y yr (by change 3*frameFive (r-y) ≤ 2*ℓ+4*B+1; omega)
    exact Nat.le_trans fee.2 (g.cheap_interval_four _ _ five c block.moves sorted blockLegal sweep cheap _ (four _ fee.1))

/-- The generated mark list admits an affordable split at every interior
cut. Both the prefix before landing and the incomplete last block are charged. -/
theorem interior_split (L : Nat) (large : 4096 ≤ L) (b : Fin n)
    (disks : g.small=diskPrefix (b.val+1) b.isLt)
    (level : tet L ≤ b.val) (levelEnd : b.val < tet (L+1))
    (smaller : ∀ k, k ≤ b.val+1 → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (five : EssentialLowerBound (tet (L-L/32)) 5 (2^((L-L/32)-7)))
    (ms : List (Move n 5)) (shortest : Shortest (fun x => x ≠ g.A ∧ x ≠ g.X) (fun _ => g.A) ms)
    (ne : g.A ≠ g.X) (ordered : g.Ordered)
    (land : run (fun _ => g.A) ms b=g.P) (bottom : LargerAvoid b g.P (run (fun _ => g.A) ms))
    (z : Nat) (lo : 41 ≤ z) (hi : z ≤ Saturated.witness L)
    (prev : movesOf g.small ms < frameFive (b.val+1-(z-1)))
    (less : movesOf g.small ms < frameFive (b.val+1))
    (blocks : List (ParkingBlock n)) (scheduled : g.schedule ⟨b,frameFive (b.val+1),0,0⟩ g.A ms=some blocks) :
    ∃ j, z < j ∧ j ≤ tri L ∧ (blocks.length+1)*frameFour j ≤ (j-z)*2^(L-1) := by
  let r := b.val+1
  let ℓ := movesOf g.small ms
  let s := 2^(L-1)
  obtain ⟨j,zj,fit,⟨E⟩,cert⟩ := Interior.estimates L r z ℓ large (by dsimp [r]; omega) (by dsimp [r]; omega) lo hi prev
  refine ⟨j,zj,fit,?_⟩
  by_cases zero : frameFour j=0
  · simp [zero]
  let lim : Limits n := ⟨b,frameFive r,0,0⟩
  have len : g.small.length=r := by simp [disks,diskPrefix,r]
  have sorted := disks ▸ diskPrefix_sorted (b.val+1) b.isLt
  have groups := disks.trans (diskPrefix_succ b.val b.isLt)
  have allSmall (d : Fin n) (lt : d ≤ b) : d ∈ g.small :=
    disks ▸ diskPrefix_contains _ _ _ (show d.val < b.val+1 by omega)
  have used := land ▸ shortest.evacuated b
  have off := (larger_avoid_of_final_bottom shortest used bottom).mono (B := OffPeg g.P g.big)
    (fun _ avoid i mem => avoid i (ordered b (allSmall _ (Fin.le_refl _)) _ mem))
  obtain ⟨front,bs,generated,split,valid,marks,_⟩ := g.schedule_from_tower lim g.A ms ordered sorted ne
    used.1.symm used.1.symm used.2.symm shortest.legal off (fun i _ => shortest.evacuated i)
    (by rw [len]; exact smaller r (Nat.le_refl _)) less
  rw [scheduled] at generated
  obtain rfl := Option.some.inj generated
  have tiny : EssentialLowerBound (g.low E.t).length 5 E.G := by
    simp only [low,disks,diskPrefix_cut]
    have rank := E.rank
    rw [Nat.min_eq_right (by dsimp [r] at rank; omega),E.smallSize,E.fiveCost]
    exact five
  obtain ⟨q,qp,div⟩ := common_distances (40+r)
  let H := feeThreshold L j
  let P := potential E.D E.h q (2*z-3) (40+r)
  have count := g.schedule_charge lim ms H q P (fun _ _ le => potential_mono le)
    (g.interior_block E b rfl _ groups len sorted allSmall used.1.symm smaller four tiny ms
      shortest.legal land rfl lo q div) front bs split.symm ((legalPath_append ..).mp (split ▸ shortest.legal)).1
    valid.2.2.2 marks
  have rest : movesOf g.small (parkingMoves bs) ≤ ℓ := by dsimp [ℓ]; rw [←split]; simp [movesOf]
  change H*q*bs.length+H*P (movesOf g.small front) ≤ H*q+q*movesOf g.small (parkingMoves bs)+H*P ℓ at count
  have c : H*q*bs.length ≤ H*q+q*ℓ+H*P ℓ := by have := Nat.mul_le_mul_left q rest; omega
  have tail := cert (credit E.D E.h q ℓ) (s*q) r (fun v k _ =>
    Nat.le_trans (credit_budget ..) (Nat.mul_le_mul_right _ E.width_le))
  change 4*frameFour j*P ℓ+s*q ≤ 4*(j-z)*(s*q) at tail
  have aeq : 2*s=2^L := by
    dsimp [s]; calc
      _ = 2^((L-1)+1) := by rw [Nat.pow_succ]; ac_rfl
      _ = _ := by rw [show L-1+1=L by omega]
  have coord : r=tet L+(r-tet L) := by dsimp [r]; omega
  have room : r-tet L ≤ tri (L+1) := by change b.val < tet L+tri (L+1) at levelEnd; dsimp [r]; omega
  have total := (level_sizes large room).2
  rw [←coord,←aeq] at total
  rw [←Nat.mul_assoc] at total
  change frameFive r ≤ 4*s*L^2 at total
  have limit : ℓ ≤ 4*s*L^2 := Nat.le_trans (Nat.le_of_lt less) total
  have paid : 8*frameFour j*ℓ ≤ H*s := by
    calc
      _ ≤ 8*frameFour j*(4*s*L^2) := Nat.mul_le_mul_left _ limit
      _ = 32*(L^2*frameFour j*s) := by change _=(8*4)*_; ac_rfl
      _ ≤ 256*(L^2*frameFour j*s) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [H,feeThreshold]; ac_rfl
  have hp : 0 < H := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
  exact combine_fees H q s _ _ _ ℓ (P ℓ) hp qp c tail E.smallFee paid

end Hanoi.MarkProblem
