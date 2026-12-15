import HanoiReplayCornerPacket

/-! Minimal obstructions for the single-arm packet estimate. The packet
and its stationary guard survive the deletion of any unrelated disk. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n z t p k : Nat} {S : List (Fin 6)} {P Q B A : Fin 6}
  {c : Board n 6} {rs : List (Move n 6)} {f d : Fin n} {F : Fin z → Fin n}

theorem focus_iff {T : Fin n → Prop} {u : Board n p} {xs : List (Move n p)}
    {ys : List (Move k p)} {G : Fin k → Fin n}
    (pr : Focus T G u xs ys) (j : Fin k) : Visits ys j ↔ Visits xs (G j) := by
  refine ⟨fun v => ?_,pr.hit j⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨pre,D,post,eq,off⟩ := first_disk_move _ _ v
  have live := pr.legal
  rw [eq,legalPath_append] at live
  have start := run_stationary (u ∘ G) j pre off
  have moved : AtPeg (u ∘ G) ys j D :=
    ⟨pre++[(j,D)],post,by simp [eq],by simp [run_append,run,place]⟩
  have endD := ((pr.obs j D).mpr moved).start_of_idle no
  exact live.2.1.1 (start.trans endD)

theorem focus_count {T : Fin n → Prop} {u : Board n p} {xs : List (Move n p)}
    {ys : List (Move (ranks T).length p)}
    (pr : Focus T (ranks T).get u xs ys) :
    count (Visits ys) = count (fun j => Visits xs j ∧ T j) := by
  rw [← count_focus (A := T) (B := fun j => Visits xs j ∧ T j) (fun j h => h.2)]
  apply count_congr
  intro i
  have mem := mem_ranks.mp (List.get_mem (ranks T) i)
  exact ⟨fun v => ⟨(focus_iff pr i).mp v,mem⟩,fun h => pr.hit _ h.1⟩

/-- The price on any projection retaining the packet and the guard
pulls back once deleted letters pay for the lost activations. -/
theorem Packet.pull (h : Packet c rs P Q B S A F f)
    {T : Fin n → Prop} {ys : List (Move (ranks T).length 6)}
    (pr : Focus T (ranks T).get c rs ys) (keep : ∀ i, T (F i)) (guard : T f)
    (cost : 2*2^(t+1)*count (Visits rs) + ys.length ≤
      2*2^(t+1)*count (Visits ys) + rs.length)
    (price : ∀ {F' : Fin z → Fin (ranks T).length} {f'},
      ((c ∘ (ranks T).get) ∘ F' = c ∘ F) →
      Packet (c ∘ (ranks T).get) ys P Q B S A F' f' →
      PacketGain t (c ∘ (ranks T).get) ys S A F') :
    PacketGain t c rs S A F := by
  let G := (ranks T).get
  have order : ∀ i j, i < j → G i < G j := order_get _ (ranks_sorted T)
  have reflect {i j} (lt : G i < G j) : i < j := by
    by_cases ji : j < i
    · have := order j i ji; omega
    have ne : i ≠ j := fun e => by subst i; exact Fin.lt_irrefl _ lt
    omega
  have inj {i j} (e : G i = G j) : i = j := by
    by_cases lt : i < j
    · have := order i j lt; omega
    by_cases gt : j < i
    · have := order j i gt; omega
    omega
  obtain ⟨b,gb⟩ := (members T f).mp guard
  change G b = f at gb
  have ex (i) : ∃ j, G j = F i := (members T _).mp (keep i)
  let J : Fin z → Fin (ranks T).length := fun i => Classical.choose (ex i)
  have eq (i) : G (J i) = F i := Classical.choose_spec (ex i)
  have see (j) (e : ∃ i, F i = G j) : ∃ i, J i = j := by
    obtain ⟨i,m⟩ := e
    exact ⟨i,inj ((eq i).trans m)⟩
  have m : Packet (c ∘ G) ys P Q B S A J b := by
    refine ⟨h.toCommon,pr.legal,h.rq.sub pr.letters,h.rb.sub pr.letters,h.peg,
      by simpa [gb] using h.target,by simpa [gb] using h.diff,?_,?_,?_,?_,?_,?_,?_⟩
    · intro v
      have q : Visits rs (G b) := (focus_iff pr b).mp v
      rw [gb] at q
      exact h.idle q
    · intro i j lt
      apply reflect
      rw [eq,eq]
      exact h.ord i j lt
    · intro i
      apply reflect
      rw [eq,gb]
      exact h.low i
    · intro i
      apply pr.hit
      change Visits rs (G (J i))
      rw [eq]; exact h.live i
    · intro i; simpa [eq] using h.resident i
    · intro i j lt mem
      exact see j (h.clear i _ (by rw [← eq]; exact order _ _ lt) mem)
    intro j lt mem diff
    exact see j (h.rest _ (by rw [← gb]; exact order _ _ lt) mem diff)
  have board : (c ∘ G) ∘ J = c ∘ F := by funext i; simp [eq]
  obtain ⟨X,x,ax,ms,l,s⟩ := price board m
  change Land S ((c ∘ G) ∘ J) X ms at l
  rw [board] at l
  exact ⟨X,x,ax,ms,l,s.sub pr.letters (by simp only [length_word]; omega)⟩

theorem delete_cost {ys : List (Move (ranks (fun i => i ≠ d)).length 6)}
    (pr : Focus (fun i => i ≠ d) (ranks (fun i => i ≠ d)).get c rs ys) :
    work (fun i => i = d) rs + ys.length = rs.length := by
  have split := work_split (A := fun i => i = d) (B := fun i => i ≠ d) (xs := rs)
    (fun _ e ne => ne e) (fun i _ => Classical.em _)
  rw [pr.len]
  exact split

theorem delete_count {ys : List (Move (ranks (fun i => i ≠ d)).length 6)}
    (pr : Focus (fun i => i ≠ d) (ranks (fun i => i ≠ d)).get c rs ys)
    (hit : Visits rs d) : count (Visits ys)+1 = count (Visits rs) := by
  rw [focus_count pr]
  exact count_remove hit

private theorem land_extend {d : Board z 6} {X : Fin 6} {ms : List (Move z 6)}
    (h : Land S d X ms) (nd : S.Nodup) (size : S.length = 3)
    (a : A ∈ S) (x : X ∈ S) (ax : A ≠ X) :
    ∃ Y ∈ S, A ≠ Y ∧ ∃ vs, Land S (withBase d A) Y vs ∧ vs.length = ms.length + 2^z := by
  obtain ⟨Y,y,ay,xy⟩ := spare nd size a x ax
  obtain ⟨us,u,cost⟩ := full_three nd size x y xy z
  refine ⟨Y,y,ay,_,h.extend a y ax ay xy u,?_⟩
  simp only [bottom,liftMoves,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem land_or_direct (nd : S.Nodup) (size : S.length = 3)
    (a : A ∈ S) {D : Fin 6} (dm : D ∈ S) (ad : A ≠ D)
    (d : Board z 6) (inside : ∀ i, d i ∈ S) :
    Direct S A d ∨ ∃ X ∈ S, A ≠ X ∧ ∃ ms, Land S d X ms ∧ ms.length + 3 ≤ 2^z := by
  induction z with
  | zero =>
    have empty (X) : Land S d X [] :=
      ⟨trivial,by funext i; exact Fin.elim0 i,fun _ _ => by simp [word,Avoids]⟩
    exact .inl ⟨_,dm,ad,[],[],empty _,empty _,Nat.le_refl _⟩
  | succ z ih =>
    let top : Board z 6 := fun i => d i.castSucc
    let R := d (Fin.last z)
    have init (i) : top i ∈ S := inside _
    have rm : R ∈ S := inside _
    have eq : d = withBase top R := by
      funext i
      induction i using Fin.lastCases <;> simp [top,R,withBase]
    by_cases same : A = R
    · rw [eq,← same]
      rcases ih top init with ⟨X,x,ax,ms,us,l,r,cost⟩ | ⟨X,x,ax,ms,l,cost⟩
      · obtain ⟨Y,y,ay,vs,v,len⟩ := land_extend l nd size a x ax
        obtain ⟨leg,last,w,_⟩ := liftPath A r.legal
        refine .inl ⟨_,y,ay,_,_,v,⟨leg,by rw [last,r.last,base_same],
          by rw [w]; exact r.inside⟩,?_⟩
        rw [liftMoves,List.length_map,Nat.pow_succ,len]
        omega
      obtain ⟨Y,y,ay,vs,v,len⟩ := land_extend l nd size a x ax
      exact .inr ⟨_,y,ay,_,v,by rw [Nat.pow_succ,len]; omega⟩
    by_cases zero : z = 0
    · subst z
      have all : d = fun _ => R := by
        funext i
        exact congrArg d (Subsingleton.elim (α := Fin 1) i (Fin.last 0))
      rw [all]
      obtain ⟨us,u,cost⟩ := full_three nd size rm a (Ne.symm same) 1
      exact .inl ⟨_,rm,same,[],_,⟨trivial,rfl,fun _ _ => by simp [word,Avoids]⟩,
        u,by simp only [List.length_nil]; omega⟩
    obtain ⟨us,u,cost⟩ := land_three nd size rm top init
    obtain ⟨leg,last,w,_⟩ := liftPath R u.legal
    rw [eq]
    refine .inr ⟨_,rm,same,_,⟨leg,by rw [last,u.last,base_same],by rw [w]; exact u.inside⟩,?_⟩
    have two : 2^1 ≤ 2^z := Nat.pow_le_pow_right (by decide) (by omega)
    rw [liftMoves,List.length_map,Nat.pow_succ]
    omega

theorem Packet.near (h : Packet c rs P Q B S A F f) (hard : ¬Direct S A (c ∘ F)) :
    ∃ X ∈ S, A ≠ X ∧ ∃ ms, Land S (c ∘ F) X ms ∧ ms.length + 3 ≤ 2^z :=
  (land_or_direct h.nd h.size h.peg h.target h.diff _ h.resident).resolve_left hard

/-- In a non-direct packet the alternate landing always saves at least
two moves against the full three-peg transfer. -/
structure TightBand (t v w : Nat) : Prop extends PacketBand t v w where
  word_bound : w + General.A 1 t + 3 < 2*2^(t+1)*(v+1)
  count_bound : 2*2^(t+1)*v + General.A 1 t + 3 < General.K 1 (t+2) + 2*2^(t+1)

theorem Packet.tight (h : Packet c rs P Q B S A F f)
    (hard : ¬Direct S A (c ∘ F)) (miss : ¬PacketGain t c rs S A F) :
    TightBand t (count (Visits rs)) rs.length := by
  obtain ⟨X,x,ax,ms,l,cheap⟩ := h.near hard
  have short : rs.length + General.A 1 t + 3 < 2*2^(t+1)*(count (Visits rs)+1) := by
    apply Nat.lt_of_not_ge
    intro le
    apply miss
    exact ⟨X,x,ax,ms,l,Score.empty (by rw [length_word]; rw [Nat.mul_succ] at le; omega)⟩
  refine ⟨h.band miss,short,?_⟩
  have off := h.rb.mapOmit h.rq h.bq
  have line4 : Support 4 (2^(t+2+1)) (General.K 1 (t+2)) :=
    line 1 (t+2) (fun i _ => four i)
  have bound := line4.play (((active _ _ h.legal).omit h.rb).omit off)
  rw [List.length_map,List.length_map,length_word,Nat.pow_succ 2 (t+2),
    Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,Nat.mul_comm _ 2,
    Nat.mul_assoc] at bound
  rw [Nat.mul_succ] at short
  omega

/-- A shared disk with many moves already funds the extra landing
by deleting all of its moves from the right replay. -/
theorem Packet.frequent (h : Packet c rs P Q B S A F f)
    (hard : ¬Direct S A (c ∘ F)) (hit : Visits rs d)
    (heavy : 2*(2*2^(t+1)) ≤ work (fun i => i = d) rs + 3) :
    PacketGain t c rs S A F := by
  obtain ⟨X,x,ax,ms,l,len⟩ := h.near hard
  obtain ⟨ys,pr⟩ := focusRanks (fun i => i ≠ d) h.legal
  have act := active _ _ pr.legal
  have p := short_prepared (U := []) h.toCommon act (fun _ _ => by simp [Avoids])
    pr.letters h.rq h.rb t
  refine ⟨_,x,ax,ms,l,p.weaken ?_⟩
  have cost := delete_cost pr
  rw [← delete_count pr hit,Nat.mul_succ]
  simp only [length_word,List.length_nil]
  omega

/-- No unused ranks apart from the guard. Non-packet ranks cost less
than one activation. Packet ranks cost at most twice that minus four. -/
structure Reduced (t : Nat) (rs : List (Move n 6)) (F : Fin z → Fin n) (f : Fin n) : Prop where
  live : ∀ j, j ≠ f → Visits rs j
  ordinary : ∀ j, j ≠ f → (∀ i, F i ≠ j) → work (fun i => i = j) rs < 2*2^(t+1)
  shared : ∀ i, work (fun j => j = F i) rs + 3 < 2*(2*2^(t+1))

def ReducedCases (t : Nat) :=
  ∀ {n z} {c : Board n 6} {rs : List (Move n 6)} {P Q B S A} {F : Fin z → Fin n} {f},
    Packet c rs P Q B S A F f → 2 ≤ z → z ≤ t+2 → ¬Direct S A (c ∘ F) →
      TightBand t (count (Visits rs)) rs.length → Reduced t rs F f →
        PacketGain t c rs S A F

theorem packet_of_reduced (cases : ReducedCases t) : PacketPrice t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z c rs P Q B S A F f h min max hard
    apply Classical.byContradiction
    intro miss
    have both (d : Fin n) (ne : d ≠ f) (out : ∀ i, F i ≠ d) :
        Visits rs d ∧ work (fun i => i = d) rs < 2*2^(t+1) := by
      apply Classical.byContradiction
      intro bad
      let T := fun i => i ≠ d
      obtain ⟨ys,pr⟩ := focusRanks T h.legal
      have fewer : count T < n := by
        have eq := count_compl (fun i => i = d)
        rw [count_one] at eq
        change 1 + count T = n at eq
        omega
      apply miss
      apply h.pull pr out ne.symm
      · have cost := delete_cost pr
        by_cases v : Visits rs d
        · have big : 2*2^(t+1) ≤ work (fun i => i = d) rs :=
            Nat.le_of_not_gt (fun lt => bad ⟨v,lt⟩)
          rw [← delete_count pr v,Nat.mul_succ]
          omega
        have size : count (Visits ys) = count (Visits rs) := by
          rw [focus_count pr]
          exact count_congr (fun i => ⟨And.left,fun w => ⟨w,fun e => v (e ▸ w)⟩⟩)
        rw [size]
        omega
      intro G g same pk
      apply ih (count T) fewer pk min max
      rwa [same]
    apply miss
    apply cases h min max hard (h.tight hard miss)
    refine ⟨?_,fun j ne out => (both j ne out).2,?_⟩
    · intro j ne
      by_cases ex : ∃ i, F i = j
      · obtain ⟨i,rfl⟩ := ex
        exact h.live i
      exact (both j ne (fun i e => ex ⟨i,e⟩)).1
    intro i
    exact Nat.lt_of_not_ge (fun heavy => miss (h.frequent hard (h.live i) heavy))

theorem Reduced.size (r : Reduced t rs F f) (idle : ¬Visits rs f) :
    count (Visits rs) + 1 = n := by
  have e : count (fun j => ¬Visits rs j) = 1 :=
    count_single idle (fun j nj => Classical.byContradiction (fun ne => nj (r.live j ne)))
  rw [← e,count_compl]

theorem reduced_level_five (r : Reduced 1 rs F f) (idle : ¬Visits rs f)
    (b : TightBand 1 (count (Visits rs)) rs.length) :
    15 ≤ n ∧ n ≤ 25 ∧ rs.length ≤ 136 ∧
      (∀ j, j ≠ f → (∀ i, F i ≠ j) → work (fun i => i = j) rs ≤ 7) ∧
      (∀ i, work (fun j => j = F i) rs ≤ 12) := by
  obtain ⟨l,_,_⟩ := packet_level_five b.toPacketBand
  have u := b.count_bound
  have w := b.word_bound
  simp [free_constant,startFour,General.K,threeDeficit,IntervalBound.tri] at u w
  have size := r.size idle
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro j ne no
    have := r.ordinary j ne no
    omega
  intro i
  have := r.shared i
  omega

theorem short_of_reduced (cases : ReducedCases t) : ShortStage 0 t :=
  short_of_corner (corner_of_packet (packet_of_reduced cases))

open Propagation

theorem six_fs_of_reduced (cap : SlotCapacity.FiveCap)
    (cases : ∀ t, 1 ≤ t → ReducedCases t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_switch cap (fun t pos => short_of_reduced (cases t pos)) schedules n

theorem six_essential_of_reduced (cap : SlotCapacity.FiveCap)
    (cases : ∀ t, 1 ≤ t → ReducedCases t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_positive cap (fun j pos =>
    six_price (short_of_reduced (cases j pos)) (schedules j pos)) t e room

/-- A failure of the original asymmetric claim at level five produces
a bounded counterexample for the single right arm. The number of disks
in the original pair does not occur in these bounds. -/
theorem level_five_witness (fail : ¬ShortStage 0 1) :
    ∃ (n z : Nat) (c : Board n 6) (rs : List (Move n 6)) (P Q B : Fin 6)
      (S : List (Fin 6)) (A : Fin 6) (F : Fin z → Fin n) (f : Fin n),
      Packet c rs P Q B S A F f ∧ ¬Direct S A (c ∘ F) ∧
      (z = 2 ∨ z = 3) ∧ 15 ≤ n ∧ n ≤ 25 ∧ count (Visits rs)+1 = n ∧
      rs.length + 63 < 8*n ∧ rs.length ≤ 136 ∧
      (∀ j, j ≠ f → (∀ i, F i ≠ j) → work (fun i => i = j) rs ≤ 7) ∧
      (∀ i, work (fun j => j = F i) rs ≤ 12) ∧ ¬PacketGain 1 c rs S A F := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply short_of_reduced
  intro n z c rs P Q B S A F f h min max hard tight red
  obtain ⟨lower,upper,len,ordinary,shared⟩ := reduced_level_five red h.idle tight
  have size := red.size h.idle
  have w := tight.word_bound
  simp [free_constant,startFour,IntervalBound.tri] at w
  exact Classical.byContradiction (fun miss => no
    ⟨n,z,c,rs,P,Q,B,S,A,F,f,h,hard,by omega,lower,upper,size,by omega,len,ordinary,shared,miss⟩)

end Hanoi.Replay.Switch
