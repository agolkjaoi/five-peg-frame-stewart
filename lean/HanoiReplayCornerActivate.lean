import HanoiReplayCornerKeep

/-! A short path with all disks active ending on a prescribed board.
It can replace the opening when the first edge is omitted. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n p z r m j : Nat} {S : List (Fin p)} {A B : Fin p} {d : Board z p}
    {F : Fin z → Fin n} {w : Board n p} {xs : List (Move n p)} {a : Move n p}

theorem Triangle.activate (s : Triangle S) {d : Board (n+1) p} (resident : Resident S d) :
    ∃ vs, LegalPath d vs ∧ Inside S (word d vs) ∧ (∀ i, Visits vs i) ∧ vs.length ≤ 2^n := by
  let B := d (Fin.last n)
  have b : B ∈ S := resident _
  have eq : d = withBase (above d) B := (base_above d).symm
  suffices goal : ∃ X ∈ S, B ≠ X ∧ ∀ i : Fin n, i.val+1 = n → above d i ≠ X by
    obtain ⟨X,x,bx,avoid⟩ := goal
    obtain ⟨Y,y,by',xy⟩ := spare s.nd s.size b x bx
    obtain ⟨us,h,len⟩ := s.land resident.above x
    obtain ⟨leg,_,inside⟩ := h.bottom_step b y bx by' xy
    have all (i : Fin n) : Visits us i := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        have live : Visits us (Fin.last n) := by
          apply Classical.byContradiction
          intro no
          have same := run_stationary (above d) (Fin.last n) us (fun m hm e => no ⟨m,hm,e⟩)
          rw [h.last] at same
          exact avoid _ rfl same.symm
        induction i using Fin.lastCases with
        | last => exact live
        | cast i =>
          exact active_after _ _ h.legal (Fin.castSucc_lt_last i) live (by rw [h.last])
    rw [eq]
    refine ⟨_,leg,inside,?_,?_⟩
    · intro i
      rw [bottom,visits_append]
      induction i using Fin.lastCases with
      | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
      | cast i =>
        obtain ⟨m,hm,e⟩ := all i
        exact .inl ⟨_,List.mem_map.mpr ⟨m,hm,rfl⟩,congrArg Fin.castSucc e⟩
    have bound := dist_bound S (above d) X
    simp only [bottom,liftMoves,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  have existsOther : ∃ C ∈ S, B ≠ C := by
    obtain ⟨X,x,bx,_⟩ := (s.near b d).1
    exact ⟨X,x,bx⟩
  obtain ⟨X,x,bx⟩ := existsOther
  by_cases ok : ∀ i : Fin n, i.val+1 = n → above d i ≠ X
  · exact ⟨X,x,bx,ok⟩
  obtain ⟨i,h⟩ := Classical.not_forall.mp ok
  obtain ⟨Y,y,by',xy⟩ := spare s.nd s.size b x bx
  have hi : i.val+1 = n := Classical.byContradiction (fun no => h (fun eq => False.elim (no eq)))
  refine ⟨Y,y,by',?_⟩
  intro k hk same
  have e : k = i := by omega
  subst k
  exact h (fun _ u => xy (u.symm.trans same))


/-- A shortest opening cannot move a bottom already destined for A.
Project away this disk. Its first move would leave fewer than the
required number of steps on the smaller packet. -/
theorem Opening.last_away {d : Board (z+1) p} {F : Fin (z+1) → Fin n}
    (o : Opening S A d F w a xs) (visit : Visits (a::xs) (F (Fin.last z))) :
    A ≠ d (Fin.last z) := by
  intro same
  let f : Fin z → Fin n := F ∘ Fin.castSucc
  let T := fun i => ∃ j, f j = i
  have ord : ∀ i j, i < j → f i < f j := fun _ _ lt =>
    o.ranks.order _ _ (Fin.castSucc_lt_castSucc_iff.mpr lt)
  obtain ⟨ms,h⟩ := focus (S := T) ord (fun _ => Iff.rfl) o.legal.2
  have lt := o.larger (Fin.last z)
  have v := ((visits_cons ..).mp visit).resolve_left (Fin.ne_of_gt lt)
  have gap := work_gap (A := T) v (by
    rintro ⟨i,e⟩
    exact (Fin.ne_of_lt (o.ranks.order _ _ (Fin.castSucc_lt_last i))) e)
  have start : place w a.1 a.2 ∘ f = fun _ => A := by
    funext i
    have ne : f i ≠ a.1 := Fin.ne_of_lt (o.larger _)
    simp [ne,place,show w (f i) = A from o.tower _]
  have last : run (place w a.1 a.2 ∘ f) ms = above d := by
    rw [h.last,← o.finish]
    rfl
  have inside : Inside S (word (place w a.1 a.2 ∘ f) ms) :=
    fun _ no => (o.inside _ no).step.2.sub h.letters
  obtain ⟨us,back⟩ := reverse_exact h.legal
  have land : Land S (above d) A us := by
    rw [← last]
    exact ⟨back.back,back.first.trans start,by rw [back.letters]; exact fun _ no => (inside _ no).reverse⟩
  have cost := o.tri.shortest o.resident.above o.origin land
  have dist := dist_base S (above d) A (d (Fin.last z))
  rw [base_above,if_pos same] at dist
  rw [back.length,h.len,← dist,← o.length] at cost
  omega

theorem Opening.budget (o : Opening S A d F w a xs) (all : ∀ i, Visits (a::xs) (F i)) :
    ∃ vs, LegalPath d vs ∧ Inside S (word d vs) ∧ (∀ i, Visits vs i) ∧
      vs.length + excess S d A ≤ xs.length := by
  have cost := o.tri.excess_eq o.origin o.resident
  rw [o.length]
  cases z with
  | zero =>
    refine ⟨[],trivial,fun _ _ => by simp [word,Avoids],fun i => Fin.elim0 i,?_⟩
    simp only [List.length_nil]; omega
  | succ z =>
    obtain ⟨us,l,inside,hit,len⟩ := o.tri.activate o.resident
    have cap := o.tri.saved_half o.origin (o.resident _) (o.last_away (all _)) (above d)
    rw [base_above] at cap
    exact ⟨us,l,inside,hit,by omega⟩


/-- Normalize the packet without changing the actual moves or excess.
Only ranks moved in the packet part of the prefix remain selected. -/
theorem Opening.normalize (o : Opening S A d F w a xs) :
    ∃ k, ∃ (e : Board k p) (G : Fin k → Fin n), Opening S A e G w a xs ∧
      (∀ i, Visits xs (G i)) ∧ excess S e A = excess S d A := by
  obtain ⟨k,e,G,h,hit,eq⟩ := o.active_packet (ys := []) (by rw [List.append_nil]; exact o.legal)
  refine ⟨k,e,G,h,?_,eq⟩
  intro i
  have live := hit i
  rw [List.append_nil,visits_cons] at live
  exact live.resolve_left (Fin.ne_of_gt (h.larger i))

theorem Opening.clear (o : Opening S A d F w a xs) (b : Fin n)
    (small : b < a.1) (mem : run w (a::xs) b ∈ S) (diff : run w (a::xs) b ≠ A) :
    ∃ i, F i = b := by
  apply Classical.byContradiction
  intro no
  have fixed := run_stationary w b (a::xs) (by
    intro m hm e
    rcases List.mem_cons.mp hm with rfl|v
    · exact Fin.ne_of_gt small e
    obtain ⟨j,u⟩ := o.packet m v
    exact no ⟨j,u.trans e⟩)
  rw [fixed] at mem diff
  have free := o.legal.1.2 b small
  have ne : w a.1 ≠ a.2 := o.legal.1.1
  have x := o.tri.unique o.fromPeg o.toPeg ne mem free.1.symm free.2.symm
  have y := o.tri.unique o.fromPeg o.toPeg ne o.origin o.away.1.symm o.away.2.symm
  exact diff (x.symm.trans y)


section Join
variable {F : Fin z → Fin (r+m)} {w : Board (r+m) p}
    {a : Move (r+m) p} {xs : List (Move (r+m) p)}

/-- At the join the low ranks can be used unchanged with a new upper board.
All other low disks that are not on the private peg are still on A. -/
theorem Opening.join_low (o : Opening S A d F w a xs)
    (ge : r ≤ a.1.val) (low : ∀ i, (F i).val < r) (v : Board j p) :
    let b := Replay.stack (lower (run w (a::xs))) v
    ∃ H : Fin z → Fin (r+j), Placed S b H ∧ b ∘ H = d ∧
      (∀ i, (H i).val < r) ∧
      (∀ i : Fin r, b (i.castAdd j) ∈ S → b (i.castAdd j) ≠ A → ∃ k, H k = i.castAdd j) ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) → ∃ k, H k = i.castAdd j) := by
  intro b
  let E : Fin z → Fin r := fun i => ⟨(F i).val,low i⟩
  let H : Fin z → Fin (r+j) := Fin.castAdd j ∘ E
  have back (i) : (E i).castAdd m = F i := Fin.ext rfl
  have lift (i : Fin r) (e : ∃ k, F k = i.castAdd m) : ∃ k, H k = i.castAdd j := by
    obtain ⟨k,hit⟩ := e
    have eq := congrArg Fin.val hit
    exact ⟨k,Fin.ext eq⟩
  have atLow (i : Fin r) : b (i.castAdd j) = run w (a::xs) (i.castAdd m) := stack_left ..
  have board : b ∘ H = d := by
    funext i
    change b ((E i).castAdd j) = d i
    rw [atLow,back,← o.finish]; rfl
  have clear (i : Fin r) (mem : b (i.castAdd j) ∈ S) (diff : b (i.castAdd j) ≠ A) :
      ∃ k, H k = i.castAdd j := by
    rw [atLow] at mem diff
    exact lift i (o.clear _ (Nat.lt_of_lt_of_le i.isLt ge) mem diff)
  refine ⟨H,⟨by rw [board]; exact o.resident,fun _ _ lt => o.ranks.order _ _ lt,?_⟩,
    board,low,clear,?_⟩
  · intro i t lt mem
    induction t using Fin.addCases with
    | right t =>
      have : (H i).val < r := low i
      simp [Fin.lt_def] at lt
      omega
    | left t =>
      apply lift
      rw [atLow] at mem
      have small : t.castAdd m < F i := lt
      apply Classical.byContradiction
      intro no
      have fixed := run_stationary w (t.castAdd m) (a::xs) (by
        intro u hu e
        rcases List.mem_cons.mp hu with rfl|v
        · exact Fin.ne_of_gt (Nat.lt_trans small (o.larger _)) e
        obtain ⟨k,u⟩ := o.packet _ v
        exact no ⟨k,u.trans e⟩)
      rw [fixed] at mem
      exact no (o.ranks.clean i _ small mem)
  rintro i ⟨u,hu,e⟩
  obtain ⟨k,f⟩ := o.packet _ hu
  exact lift _ ⟨k,f.trans e⟩

end Join


/-- Moving the bottom of a packet initially on one peg forces every
smaller packet rank to move. -/
theorem Opening.reactivate {k : Nat} {c : Board k p} {G : Fin z → Fin k}
    {b : Move k p} {ms : List (Move k p)} (o : Opening S A d F w a xs)
    (all : ∀ i, Visits xs (F i)) (h : Opening S A d G c b ms) :
    ∀ i, Visits (b::ms) (G i) := by
  intro i
  cases z with
  | zero => exact Fin.elim0 i
  | succ z =>
    have hit : Visits (b::ms) (G (Fin.last z)) := by
      apply Classical.byContradiction
      intro no
      have fixed := run_stationary c (G (Fin.last z)) (b::ms) (fun m hm e => no ⟨m,hm,e⟩)
      have ne := o.last_away ((visits_cons ..).mpr (.inr (all _)))
      apply ne
      rw [← h.finish]; exact (h.tower _).symm.trans fixed.symm
    induction i using Fin.lastCases with
    | last => exact hit
    | cast i =>
      apply Classical.byContradiction
      intro no
      have lt := h.ranks.order _ _ (Fin.castSucc_lt_last i)
      exact (barrier _ _ lt c _ h.legal no).1 ((h.tower _).trans (h.tower _).symm) hit

end Hanoi.Replay.Switch
