import HanoiReplayCornerSparse

/-! Reinsert a three-peg replay after an intact opening on low ranks. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n p j m r t z : Nat} {S : List (Fin p)} {A : Fin p} {d : Board z p}
    {F : Fin z → Fin n} {w : Board n p} {xs ys : List (Move n p)} {a : Move n p}

theorem path_stack (v : Board j p) (l : LegalPath w xs) :
    LegalPath (stack w v) (xs.map (renumber (Fin.castAdd j))) ∧
    run (stack w v) (xs.map (renumber (Fin.castAdd j))) = stack (run w xs) v ∧
    word (stack w v) (xs.map (renumber (Fin.castAdd j))) = word w xs := by
  induction xs generalizing w with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨k,last,letters⟩ := ih l.2
    simp only [List.map_cons,renumber,LegalPath,legal_left,place_left,run,word,stack_left,
      last,letters]
    exact ⟨⟨l.1,k⟩,trivial,trivial⟩

theorem Opening.stack (o : Opening S A d F w a xs) (v : Board j p) :
    Opening S A d (Fin.castAdd j ∘ F) (Replay.stack w v)
      (renumber (Fin.castAdd j) a) (xs.map (renumber (Fin.castAdd j))) := by
  obtain ⟨leg,last,letters⟩ := path_stack v o.legal
  rw [List.map_cons] at leg last letters
  have guard : Replay.stack w v (renumber (Fin.castAdd j) a).1 = w a.1 := stack_left ..
  refine ⟨o.tri,o.origin,⟨?_,fun i j lt => o.ranks.order _ _ lt,?_⟩,?_,fun i => o.larger _,
    by rw [guard]; exact o.fromPeg,o.toPeg,by rw [guard]; exact o.away,leg,
    by rw [letters]; exact o.inside,?_,?_,o.resident,by rw [List.length_map,o.length],?_⟩
  · intro i
    simpa using o.ranks.resident i
  · intro i b
    induction b using Fin.addCases with
    | left b =>
      intro lt mem
      rw [stack_left] at mem
      obtain ⟨k,h⟩ := o.ranks.clean i b lt mem
      exact ⟨k,congrArg (Fin.castAdd j) h⟩
    | right b => simp [Fin.lt_def];omega
  · intro i; simp [o.tower]
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,e⟩ := o.packet _ hk
    exact ⟨i,congrArg (Fin.castAdd j) e⟩
  · rw [last,← o.finish]
    funext i; simp
  obtain ⟨L,cost,pay⟩ := o.cover
  refine ⟨L.map (renumber (Fin.castAdd j)),?_,by rwa [List.length_map]⟩
  rw [← List.map_cons]
  intro m hm ne
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨b,cost b hb (by simpa [renumber] using ne),rfl⟩

theorem Opening.low (o : Opening S A d F w a xs) (lo : a.1.val < r) :
    ∀ m ∈ a::xs, m.1.val < r := by
  intro m h
  rcases List.mem_cons.mp h with rfl|v
  · exact lo
  obtain ⟨i,e⟩ := o.packet _ v
  rw [← e]
  exact Nat.lt_trans (o.larger _) lo

theorem Opening.high_nil (o : Opening S A d F w a xs) (lo : a.1.val < r) :
    high r w (a::xs) = [] := by
  apply high_idle
  rintro i ge ⟨m,h,rfl⟩
  exact Nat.not_le_of_lt (o.low lo _ h) ge


theorem Opening.rebase {F : Fin z → Fin (r+m)} {w : Board (r+m) p}
    {a : Move (r+m) p} {xs : List (Move (r+m) p)}
    (o : Opening S A d F w a xs) (lo : a.1.val < r) (v : Board j p) :
    ∃ G b ms, Opening S A d G (Replay.stack (lower w) v) b ms ∧
      run (Replay.stack (lower w) v) (b::ms) = Replay.stack (lower (run w (a::xs))) v ∧
      ms.length = xs.length ∧
      ∀ i : Fin r, Visits (a::xs) (i.castAdd m) → Visits (b::ms) (i.castAdd j) := by
  let R : Fin (r+m) → Fin r := fun i => if h : i.val < r then ⟨i.val,h⟩ else ⟨a.1.val,lo⟩
  have h : Compression (fun i => i.val < r) (Fin.castAdd m) R := by
    refine ⟨fun _ _ h => h,fun i => i.isLt,?_⟩
    intro i lt
    simp [R,lt,Fin.ext_iff]
  have k := h.opening o lo (fun i => Nat.lt_trans (o.larger i) lo)
  have endL := (h.path o.legal (o.low lo)).2.1
  rw [List.map_cons] at endL
  have done := (path_stack v k.legal).2.1
  rw [List.map_cons,endL] at done
  refine ⟨_,_,_,k.stack v,done,by simp,?_⟩
  rintro i ⟨b,hb,e⟩
  rw [← List.map_cons,← List.map_cons]
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩,
    by simp [renumber,e,R,i.isLt]⟩

/-- The gain of any high replay is compatible with the corrected
line if even the opening's first (largest) move lies below the cut. -/
theorem reinsert_low {F : Fin z → Fin (r+m)} {w : Board (r+m) 4}
    {a : Move (r+m) 4} {xs ys : List (Move (r+m) 4)}
    {S : List (Fin 4)} {d : Board z 4} {A : Fin 4} {V : Word 4}
    (line : CorrectedLine t) (o : Opening S A d F w a xs) (lo : a.1.val < r)
    (leg : LegalPath w ((a::xs)++ys)) (all : Covers r ((a::xs)++ys))
    (play : Plays j V) (sub : V.Sublist (high r w ((a::xs)++ys))) :
    2^(t+1)*(r+j) + excess S d A + (high r w ((a::xs)++ys)).length ≤
      ((a::xs)++ys).length + V.length + K 1 t := by
  obtain ⟨v,vs,l,live,rfl⟩ := play
  let u := run w (a::xs)
  obtain ⟨G,b,ms,h,join,len,hit⟩ := o.rebase lo v
  rw [high_append,o.high_nil lo,List.nil_append] at sub ⊢
  obtain ⟨zs,lz,_,size,low,hi⟩ := substitute (lower u) (upper u) ys v vs
    (by rw [stack_lower_upper]; exact ((legalPath_append ..).mp leg).2)
    l (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at size
  have path := (legalPath_append _ (b::ms) zs).mpr ⟨h.legal,by rw [join]; exact lz⟩
  have act (i) : Visits ((b::ms)++zs) i := by
    rw [visits_append]
    induction i using Fin.addCases with
    | left i => exact ((visits_append ..).mp (all (i.castAdd m) i.isLt)).imp (hit i) (low i)
    | right i => exact .inr (hi i (live _))
  have price := line h path act
  dsimp only [u] at size
  simp only [length_word,List.length_append,List.length_cons] at price ⊢
  omega


section Four
variable {S : List (Fin 4)} {A P Q : Fin 4} {d : Board z 4} {w u : Board n 4}
    {xs ys ls : List (Move n 4)} {a : Move n 4} {D : Nat}

theorem ArmCharge.forward (charge : ArmCharge t r u ls Q D) (off : Avoids P (high r u ls))
    (rev : Reversed w ys u ls) :
    Score (2^(t+1)) (high r w ys) (2*2^(t+1)*count (AboveCut r ls)) D := by
  have back : Score (2^(t+1)) (high r u ls) (2*2^(t+1)*count (AboveCut r ls)) D := by
    rcases charge with rfl|⟨rfl,tw⟩
    · exact freeThreeOff t (above_play r rev.back) off
    exact towerThreeOff t (tw.tower rev.back) off
  obtain ⟨k,V,play,sub,cost⟩ := back
  rw [rev.upper] at cost sub
  exact ⟨k,V.reverse,play.reverse,by simpa using sub.reverse,by simpa using cost⟩

theorem arm_from_replay {δ : Nat} (rev : Reversed w ys u ls)
    (hr : r ≤ n) (cover : Covers r ls)
    (pay : Score (2^(t+1)) (high r w ys) (2*2^(t+1)*count (AboveCut r ls)) D)
    (left : ∀ {k V}, Plays k V → List.Sublist V (high r w ys) →
      2^(t+1)*(r+k) + δ + (high r w ys).length ≤ ys.length + V.length + K 1 t) :
    LeftBill t r δ D ls := by
  obtain ⟨k,V,play,sub,cost⟩ := pay
  have low := left play sub
  rw [LeftBill,rev.length,above_total hr cover,Nat.mul_add]
  rw [Nat.mul_add] at low
  rw [Nat.mul_assoc] at cost
  omega

theorem CorrectedLine.low_guard (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (rev : Reversed w ((a::xs)++ys) u ls) (hr : r ≤ n) (cover : Covers r ls)
    (off : Avoids P (high r u ls)) (charge : ArmCharge t r u ls Q D) (lo : a.1.val < r) :
    LeftBill t r (excess S d A) D ls := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  apply arm_from_replay rev hr cover (charge.forward off rev)
  intro k V play sub
  exact reinsert_low line o lo rev.forward (fun i lt => (rev.seen _).mp (cover i lt)) play sub

end Four

end Hanoi.Replay.Switch
