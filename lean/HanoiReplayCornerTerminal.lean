import HanoiReplayCornerRetain

/-! Bounds at the join of the opening and the high suffix. In the
tower case the upper packet must get to a different corner. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n k q r m t : Nat} {S : List (Fin p)} {A Q : Fin p} {d : Board (q+k) p}
    {F : Fin (q+k) → Fin n} {w u : Board n p} {a : Move n p} {xs ys ls : List (Move n p)}

theorem Opening.count_before (o : Opening S A d F w a xs)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val)
    (used : ∀ i, AboveCut r ls i → Visits (a::xs) i) :
    count (AboveCut r ls) ≤ k+1 := by
  let T := AboveCut r ls
  let L := a.1 :: (List.finRange k).map (fun i => F (Fin.natAdd q i))
  have nd := (ranks_sorted T).imp Fin.ne_of_lt
  have le := Grosu.distinct_count (Replay.ranks T) L nd (by
    intro i mem
    have h := mem_ranks.mp mem
    rcases (visits_cons ..).mp (used i h) with e|v
    · exact List.mem_cons.mpr (.inl e.symm)
    obtain ⟨b,hb,eq⟩ := v
    obtain ⟨g,e⟩ := o.packet _ hb
    have f := e.trans eq
    have lo := (cut g).mpr (by rw [f];exact h.1)
    let j : Fin k := ⟨g.val-q,by omega⟩
    have same : Fin.natAdd q j = g := Fin.ext (Nat.add_sub_of_le lo)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,rank_mem _,by rw [same,f]⟩))
  simpa [L,T,count] using le

theorem Opening.half {F : Fin (q+(k+1)) → Fin n} {d : Board (q+(k+1)) p}
    (o : Opening S A d F w a xs) (all : ∀ i, Visits xs (F i)) :
    2^k ≤ saved S (upper (r := q) d) A := by
  have ne : A ≠ upper (r := q) d (Fin.last k) := by
    rw [upper,show Fin.natAdd q (Fin.last k) = Fin.last (q+k) from Fin.ext rfl]
    exact o.last_away ((visits_cons ..).mpr (.inr (all _)))
  have res : Resident S (upper (r := q) d) := fun i => o.resident _
  have h := o.tri.saved_half o.origin (res _) ne (above (upper (r := q) d))
  rwa [base_above] at h

theorem corner_before_move {d : Board k p} {g : Fin n} {D : Fin p} {G : Fin k → Fin n}
    (s : Triangle S) (a : A ∈ S) (res : Resident S d)
    (start : w ∘ G = d) (ord : ∀ i j, i < j → G i < G j)
    (large : ∀ i, r ≤ (G i).val) (small : ∀ i, G i < g)
    (leg : LegalPath w (xs++(g,D)::ys)) (on : Inside S (high r w (xs++(g,D)::ys)))
    (ge : r ≤ g.val) (touch : run w xs g = A ∨ D = A) :
    nearCost S d A ≤ (high r w xs).length := by
  have ⟨l,rest⟩ := (legalPath_append ..).mp leg
  have ⟨x,y⟩ := on_edge (inside_after on) ge
  have ne : run w xs g ≠ D := rest.1.1
  obtain ⟨z,az,dz⟩ := s.other x y ne
  have diff : A ≠ third S (run w xs g) D := touch.elim
    (fun e k => az (e.trans k)) (fun e k => dz (e.trans k))
  have h : Resident S (w ∘ G) := by rw [start];exact res
  have finish (i) : run w xs (G i) = third S (run w xs g) D :=
    third_at_move s rest (inside_after on) ge (small i)
      (on_end (inside_before on) (large i) (h i))
  have cost := selected_cost s z l (inside_before on) G ord large h finish
  rw [start] at cost
  exact Nat.le_trans ((s.near a d).2 _ z diff) cost

theorem Opening.after_guard (o : Opening S A d F w a xs) :
    run w (a::xs) a.1 = a.2 := by
  have idle := run_stationary (place w a.1 a.2) a.1 xs (by
    intro b h e
    obtain ⟨i,f⟩ := o.packet b h
    exact Fin.ne_of_lt (o.larger i) (f.trans e))
  simpa [run,place] using idle


theorem TowerEnd.near_bound (tw : TowerEnd r u ls Q) (o : Opening S A d F w a xs)
    (pos : 0 < k) (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (on : Inside S (high r w ((a::xs)++ys))) :
    nearCost S (upper (r := q) d) A ≤ (high r (run w (a::xs)) ys).length := by
  let G : Fin k → Fin n := fun i => F (Fin.natAdd q i)
  have ord : ∀ i j, i < j → G i < G j :=
    fun i j lt => o.ranks.order _ _ (by simpa [Fin.lt_def] using lt)
  have ge (i) : r ≤ (G i).val := (cut _).mp (Nat.le_add_right ..)
  have small (i) : G i < a.1 := o.larger _
  have large := Nat.le_trans (ge ⟨0,pos⟩) (Nat.le_of_lt (small _))
  have board : run w (a::xs) ∘ G = upper (r := q) d := by rw [← o.finish];rfl
  have res : Resident S (upper (r := q) d) := fun i => o.resident _
  have tail := ((legalPath_append ..).mp rev.forward).2
  have after := inside_after on
  have head : Visits ls a.1 := (rev.seen _).mpr ((visits_append ..).mpr
    (.inl ⟨a,List.mem_cons_self,rfl⟩))
  have hit (i) : AboveCut r ls (G i) := ⟨ge i,(rev.seen _).mpr
    ((visits_append ..).mpr (.inl ((visits_cons ..).mpr (.inr (all _)))))⟩
  have endQ (i) : run (run w (a::xs)) ys (G i) = Q := by
    rw [← run_append,rev.last]
    exact tw.below rev.back (hit i) (small i) head
  by_cases eq : A = Q
  · subst Q
    have later : Visits ys a.1 := by
      apply Classical.byContradiction
      intro no
      have fixed := run_stationary (run w (a::xs)) a.1 ys (fun b hb e => no ⟨_,hb,e⟩)
      have bad : u a.1 ≠ A := by
        rw [← rev.last,run_append,fixed,o.after_guard]
        exact o.away.2.symm
      obtain ⟨B,h⟩ := tw _ ⟨large,head⟩ bad
      rw [rev.upper] at h
      have e := h (edge (w a.1) a.2) (by
        rw [List.mem_reverse,List.cons_append,high,if_neg (Nat.lt_irrefl _)]
        exact List.mem_cons_self)
      exact (edge_cases e).elim (fun z => o.away.1 z.1.symm) (fun z => o.away.2 z.2.symm)
    obtain ⟨pre,D,post,e,idle⟩ := last_occurrence later
    subst ys
    rw [← List.append_assoc] at rev
    have touch := tw.incident rev large idle
    rw [run_append] at touch
    have bound := corner_before_move o.tri o.origin res board ord ge small tail after large touch
    rw [high_append,List.length_append];omega
  have mem : Q ∈ S := by
    rw [← endQ ⟨0,pos⟩]
    exact on_end after (ge _) (by change (run w (a::xs) ∘ G) _ ∈ S;rw [board];exact res _)
  have dist := selected_cost o.tri mem tail after G ord ge (by rw [board];exact res) endQ
  rw [board] at dist
  exact Nat.le_trans ((o.tri.near o.origin _).2 _ mem eq) dist


section Four
variable {S : List (Fin 4)} {A Q : Fin 4} {w u : Board (r+m) 4}
    {xs ys ls : List (Move (r+m) 4)} {a : Move (r+m) 4}

/-- At most the guard and the packet are active upstairs. A new
prefix of length 2^k and one chosen final letter suffice at equality. -/
theorem tower_packet {d : Board (q+(k+1)) 4} {F : Fin (q+(k+1)) → Fin (r+m)}
    (o : Opening S A d F w a xs) (hk : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (cover : Covers r ls)
    (on : Inside S (high r w ((a::xs)++ys))) (tw : TowerEnd r u ls Q)
    (size : count (AboveCut r ls) ≤ k+2) :
    LeftBill t r (excess S d A) (2^(t+1)*(t+2)+1) ls := by
  apply rebuild_arm o (Nat.succ_pos k) cut all rev cover
  have near := tw.near_bound o (Nat.succ_pos k) cut all rev on
  have res : Resident S (upper (r := q) d) := fun i => o.resident _
  have price := o.tri.excess_cost o.origin res
  have cap := o.tri.saved_eq o.origin (upper (r := q) d)
  rw [Nat.pow_succ] at price cap
  have inside := inside_after on
  have leg := ((legalPath_append ..).mp rev.forward).2
  apply Rebuild.edge o.tri o.origin hk (o.half all) inside
    (fun e h => proper _ _ leg e ((high_sub ..).subset h))
  · intro tight
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    change 2 ≤ 2^k at h
    omega
  have total := tower_product t k
  have mul := Nat.mul_le_mul_left (2*2^(t+1)) size
  rw [high_append,List.length_append,(o.cut_length (Nat.succ_pos k) cut).2]
  omega

theorem tower_arm {d : Board (q+k) 4} {F : Fin (q+k) → Fin (r+m)}
    (line : CorrectedLine t) (o : Opening S A d F w a xs) (pos : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (cover : Covers r ls)
    (on : Inside S (high r w ((a::xs)++ys))) (tw : TowerEnd r u ls Q)
    (size : t+3 ≤ count (AboveCut r ls)) :
    LeftBill t r (excess S d A) (2^(t+1)*(t+2)+1) ls := by
  by_cases new : ∃ i, AboveCut r ls i ∧ ¬ Visits (a::xs) i
  · exact tower_fresh line o rev (Nat.le_add_right ..) on tw (by omega) new
  have cap := o.count_before (ls := ls) cut (fun i h => Classical.byContradiction
    (fun no => new ⟨i,h,no⟩))
  cases k with
  | zero => omega
  | succ k => exact tower_packet o (by omega) cut all rev cover on tw cap

/-- Free arms with at most one active rank above the moving packet
can also use a fully new prefix, with no letter needed after the join. -/
theorem free_large_packet {d : Board (q+(k+2)) 4} {F : Fin (q+(k+2)) → Fin (r+m)}
    (o : Opening S A d F w a xs) (hk : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (cover : Covers r ls)
    (size : count (AboveCut r ls) ≤ k+3) :
    LeftBill t r (excess S d A) (2^(t+1)*(t+4)) ls := by
  apply rebuild_arm o (Nat.succ_pos _) cut all rev cover
  have room := o.half all
  rw [Nat.pow_succ] at room
  have pos := Nat.two_pow_pos k
  apply Rebuild.fresh o.tri o.origin hk (by omega)
  have total := free_product t k
  have mul := Nat.mul_le_mul_left (2*2^(t+1)) size
  have res : Resident S (upper (r := q) d) := fun i => o.resident _
  have price := o.tri.excess_eq o.origin res
  rw [high_append,List.length_append,(o.cut_length (Nat.succ_pos _) cut).2]
  omega

end Four

end Hanoi.Replay.Switch
