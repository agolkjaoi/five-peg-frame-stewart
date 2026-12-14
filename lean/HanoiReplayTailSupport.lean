import HanoiTowerClip
import HanoiSixCutoff

/-! A tail of uncapped replay prices and one finite supporting line.
Induct on word length, taking an extremal number of active disks at
that length. This also handles a cut at an endpoint. -/
namespace Hanoi.Replay.General
open Essential Propagation

variable {n p i t t₀ μ D K₀ w : Nat}

private theorem most_disks {W : Word p} (play : Plays n W) :
    ∃ m, n ≤ m ∧ ∃ V : Word p, Plays m V ∧ V.length = W.length ∧
      ∀ j, ∀ X : Word p, Plays j X → X.length = W.length → j ≤ m := by
  let gap (a : Nat) := ∃ j, ∃ X : Word p, Plays j X ∧ X.length = W.length ∧ j+a = W.length
  obtain ⟨a,⟨m,V,hv,eq,add⟩,small⟩ := least_witness (A := gap)
    ⟨W.length-n,n,W,play,rfl,by have := play.size; omega⟩
  have bound (j) (X : Word p) (h : Plays j X) (len : X.length = W.length) : j ≤ m := by
    have size := h.size
    have := small (W.length-j) ⟨j,X,h,len,by omega⟩
    omega
  exact ⟨m,bound _ _ play rfl,V,hv,eq,bound⟩

/-- A replay of unchanged length can only occur below the knot.
The other replay then has at most one letter. -/
private theorem short_price {x y : Nat} {X Y : Word p}
    (far : μ+D+1 < μ*n) (bound : ∀ j, ∀ Z : Word p, Plays j Z → Z.length = w → j ≤ n)
    (old : ∀ j, ∀ Z : Word p, Plays j Z → Z.length < w → μ*j ≤ Z.length+K₀)
    (px : Plays x X) (py : Plays y Y) (lx : X.length ≤ w) (ly : Y.length ≤ w)
    (pair : X.length+Y.length ≤ w+1)
    (pay : 2*μ*n + X.length + Y.length ≤ w + 1 + μ*(x+y) + D) :
    2*μ*n ≤ w + (2*K₀+D+1) := by
  rw [Nat.mul_add, Nat.mul_assoc 2] at pay
  rw [Nat.mul_assoc 2]
  by_cases ex : X.length = w
  · have a := Nat.mul_le_mul_left μ (bound _ _ px ex)
    have b := Nat.mul_le_mul_left μ (show y ≤ 1 by have := py.size; omega)
    rw [Nat.mul_one] at b
    omega
  by_cases ey : Y.length = w
  · have b := Nat.mul_le_mul_left μ (bound _ _ py ey)
    have a := Nat.mul_le_mul_left μ (show x ≤ 1 by have := px.size; omega)
    rw [Nat.mul_one] at a
    omega
  have := old _ _ px (by omega)
  have := old _ _ py (by omega)
  omega

private theorem beyond {W : Word (i+3)} (play : Plays n W)
    (q : Price i t) (big : start i (t+4) < n)
    (bound : ∀ j, ∀ Z : Word (i+3), Plays j Z → Z.length = W.length → j ≤ n)
    (old : ∀ j, ∀ Z : Word (i+3), Plays j Z → Z.length < W.length →
      2^(t+1)*j ≤ Z.length + K i t) :
    2^(t+1+1)*n ≤ W.length + K i (t+1) := by
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  obtain ⟨f⟩ := fork (by omega) _ _ leg all
  obtain ⟨x,y,X,Y,px,sx,py,sy,pay⟩ := f.price q
  have lx := sx.length_le
  have ly := sy.length_le
  have a := f.pre.sublist.length_le
  have b := f.suf.sublist.length_le
  rw [List.length_reverse] at a
  have both := f.len
  rw [length_word] at lx ly a b
  have atKnot := free_constant i t
  unfold A at atKnot
  have far : 2^(t+1)+charge i t+1 < 2^(t+1)*n := by
    have h := Nat.mul_le_mul_left (2^(t+1)) big
    rw [Nat.mul_succ] at h
    have pos : 0 < K i t := by
      cases t with
      | zero =>
        rw [seed]
        simp [IntervalBound.tri_succ]
      | succ t => rw [step]; omega
    omega
  rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
  exact short_price far bound old px py (by omega) (by omega) (by omega) pay

/-- Supplying a single lower line through its upper knot suffices for
every higher supporting line, assuming all prices from that index. -/
theorem support_from_tail
    (prices : ∀ t, t₀ ≤ t → Price i t)
    (initial : ∀ n, n ≤ start i (t₀+4) → ∀ W : Word (i+3), Plays n W →
      2^(t₀+1)*n ≤ W.length + K i t₀) :
    ∀ t, t₀ ≤ t → Support (i+3) (2^(t+1)) (K i t) := by
  have all (w : Nat) : ∀ n, ∀ W : Word (i+3), Plays n W → W.length = w →
      ∀ t, t₀ ≤ t → 2^(t+1)*n ≤ w + K i t := by
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro n W play size
      obtain ⟨m,nm,V,v,eq,bound⟩ := most_disks play
      rw [← eq] at bound
      have nextLine (t) (ge : t₀ ≤ t) (big : start i (t+4) < m) :
          2^(t+1+1)*m ≤ w + K i (t+1) := by
        rw [← size,← eq]
        apply beyond v (prices t ge) big bound
        intro j Z z lt
        exact ih Z.length (by omega) j Z z rfl t ge
      intro t ge
      apply Nat.le_trans (Nat.mul_le_mul_left _ nm)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
      clear ge
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        by_cases small : m ≤ start i (t₀+4)
        · have := initial _ small _ v; omega
        have high := nextLine t₀ (Nat.le_refl _) (by omega)
        rw [Nat.pow_succ 2 (t₀+1),Nat.mul_comm _ 2,Nat.mul_assoc 2,step] at high
        have lt := Nat.mul_le_mul_left (2^(t₀+1)) (Nat.le_of_lt (Nat.lt_of_not_ge small))
        have h := free_constant i t₀
        unfold A at h
        omega
      | succ k prev =>
        rw [← Nat.add_assoc]
        let t := t₀+k
        have le : t₀ ≤ t := Nat.le_add_right ..
        change 2^(t+1+1)*m ≤ w+K i (t+1)
        change 2^(t+1)*m ≤ w+K i t at prev
        by_cases small : m ≤ start i (t+4)
        · have h := free_constant i t
          unfold A at h
          have lt := Nat.mul_le_mul_left (2^(t+1)) small
          rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc 2,step]
          omega
        exact nextLine t le (by omega)
  intro t ge n c xs leg seen
  have := all _ n _ ⟨c,xs,leg,seen,rfl⟩ rfl t ge
  rwa [length_word] at this

/-- A single supporting slope proves one entire cell of tower
equalities at that slope's FS level, using same-size clipping. -/
theorem cell_from_support {e : Nat} (h : Support (i+3) (2^(t+1)) (K i t))
    (room : e ≤ width i (t+3)) :
    distance i (start i (t+3)+e) = cost i (t+3) e := by
  apply same_cell i (t+3) e ((cost i (t+3) e+2*i+8)/4) room
  · intro c xs leg all
    have lower := h c xs leg all
    have k := exact_constant i t
    rw [Nat.mul_add] at lower
    rw [scale] at k
    rw [cost,scale]
    omega
  · omega

private theorem pull_back {l d e : Nat} (room : e ≤ width (i+1) l)
    (later : ∀ r, l+d ≤ r → e ≤ width (i+1) r → gap (i+1) r e = 0) :
    gap (i+1) l e = 0 := by
  induction d generalizing l with
  | zero => exact later l (by omega) room
  | succ d ih =>
    have more : e ≤ width (i+1) (l+1) := by rw [width]; omega
    have next := ih (l := l+1) more (fun r ge => later r (by omega))
    have := gap_split room (Nat.zero_le (width i (l+1)))
    change 2*gap (i+1) l e + gap i (l+1) 0 ≤ gap (i+1) (l+1) e at this
    rw [next] at this
    omega

/-- A tail of exact supporting lines implies all tower cells, even
those well below the first supplied line. -/
theorem fs_of_tail_lines (lines : ∀ t, t₀ ≤ t → Support (i+4) (2^(t+1)) (K (i+1) t))
    (n : Nat) : Plan (i+1) n (distance (i+1) n) ∧
      (∀ f, Plan (i+1) n f → distance (i+1) n ≤ f) ∧
      TowerLowerBound n (i+4) (distance (i+1) n) := by
  refine ⟨?_,fun _ p => (distance_spec ..).2 _ p.transfer,tower_lower _ _⟩
  by_cases low : n ≤ IntervalBound.tri (i+1+2)
  · obtain ⟨l,e,rfl,room,paid⟩ := optimal_through_pairs (i+1) n low
    rw [paid]
    exact cell_plan _ _ _ room
  have ⟨_,_,_,_,h,_⟩ := early_levels (i+1)
  have next : start (i+1) 3 = start (i+1) 2 + width (i+1) 2 := next_start (i+1) 2
  obtain ⟨l,e,rfl,lt⟩ := cell_exists (i+1) n (by omega)
  have room := Nat.le_of_lt lt
  have zero : gap (i+1) (l+2) e = 0 := by
    refine pull_back (d := t₀+3) room ?_
    intro r hr er
    obtain ⟨t,rfl⟩ : ∃ t, r = t+3 := ⟨r-3,by omega⟩
    rw [gap,cell_from_support (lines t (by omega)) er,Nat.sub_self]
  have up := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
  unfold gap at zero
  rw [show distance (i+1) (start (i+1) (l+2)+e) = cost (i+1) (l+2) e by omega]
  exact cell_plan _ _ _ room

theorem six_knot : start 3 (57+4) = 635376 := by
  have h := SixCutoff.start_six 61
  rw [FrameLevels.tet_formula] at h
  change start 3 61 = _
  omega

theorem six_constant : K 3 57 = 161298330180516319330301 := by
  have h := exact_constant 3 57
  have s := SixCutoff.start_six 60
  have b := SixCutoff.base_six 59
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 57 + base 3 60 + 2*3+5 = 2^60*start 3 60 at h
  omega

/-- The two remaining premises refer to sizes on one finite interval
and prices from index 57 on. No lower replay price is assumed. -/
theorem six_from_tail
    (prices : ∀ t, 57 ≤ t → Price 3 t)
    (finite : ∀ m, 559617 ≤ m → m ≤ 635376 → ∀ W : Word 6, Plays m W →
      2^58*m ≤ W.length + 161298330180516319330301)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 57) (support_from_tail prices ?_) n
  intro m hm W play
  rw [six_knot] at hm
  rw [six_constant]
  by_cases lo : 559617 ≤ m
  · exact finite m lo hm W play
  have := play.size
  change 2^58*m ≤ _
  omega

end Hanoi.Replay.General
