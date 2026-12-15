import HanoiReplaySwitchPark

/-! A common pair of parking pegs supports a single two-stack
preparation, regardless of the number of upper requests. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Gates

variable {n u k l m : Nat} {c : Board n 6} {P Q B A C : Fin 6} {w : Word 6}

def up (P Q : Fin 6) : Fin 4 → Fin 6 := liftPeg P ∘ liftPeg (omitPeg P Q)

theorem up_down (ne : P ≠ Q) (a : CommonPeg P Q A) : up P Q (down P Q A) = A := by
  simp only [up,down,Function.comp_apply]
  rw [lift_omit _ _ (fun e => a.2 (omit_inj a.1 ne.symm e)),lift_omit _ _ a.1]

theorem down_inj (ne : P ≠ Q) (a : CommonPeg P Q A) (b : CommonPeg P Q B)
    (h : down P Q A = down P Q B) : A = B :=
  (up_down ne a).symm.trans ((congrArg (up P Q) h).trans (up_down ne b))

theorem common_prefix {d : Board n 4} (ne : P ≠ Q) (init : ∀ i, CommonPeg P Q (c i))
    (plan : Reach (down P Q ∘ c) d l) :
    ∃ xs, LegalPath c xs ∧ Avoids P (word c xs) ∧ Avoids Q (word c xs) ∧
      run c xs = up P Q ∘ d ∧ xs.length ≤ l := by
  have off (x) : up P Q x ≠ Q := fun e =>
    lift_off (omitPeg P Q) x (lift_inj P (e.trans (lift_omit P Q ne.symm).symm))
  obtain ⟨ys,h,endp,sz⟩ := plan
  obtain ⟨xs,leg,last,wordeq,_⟩ := relabel (up P Q) (fun _ => True)
    (fun _ _ _ _ e => lift_inj _ (lift_inj _ e)) _ ys h (fun _ => trivial) (fun _ _ => trivial)
  have start : up P Q ∘ (down P Q ∘ c) = c := funext (fun i => up_down ne (init i))
  rw [start] at leg last wordeq
  rw [endp] at last
  refine ⟨xs,leg,?_,?_,last,?_⟩
  · rw [wordeq]; exact relabel_away (up P Q) (fun _ => lift_off P _) _
  · rw [wordeq]; exact relabel_away (up P Q) off _
  · have size := congrArg List.length wordeq
    rw [length_word,List.length_map,length_word] at size
    omega

theorem Service.wait (no : ∀ i, Park P Q w (c i))
    (tail : Service c P Q B [] m) : Service c P Q B w m := by
  induction w with
  | nil => exact tail
  | cons e w ih =>
    obtain ⟨xs,V,rd,xp,xq,last,len⟩ := ih (fun i =>
      ⟨(no i).1,fun a h => (no i).2 a (List.mem_cons_of_mem _ h)⟩)
    exact ⟨xs,_,.see (fun i => (no i).2 _ List.mem_cons_self) rd,xp,xq,last,len⟩

theorem Service.finish (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (no : ∀ i, Park P Q w (c i))
    (plan : Reach (down P Q ∘ c) (fun _ => down P Q B) m) : Service c P Q B w m := by
  obtain ⟨xs,path,op,oq,last,len⟩ := common_path ne (fun i => (no i).1) dst plan
  obtain ⟨V,rd⟩ := (no_requests _ _).mpr path
  exact Service.wait no ⟨xs,V,rd,op,oq,last,len⟩

theorem Service.weaken (svc : Service c P Q B w m) (le : m ≤ l) :
    Service c P Q B w l := by
  obtain ⟨xs,V,rd,xp,xq,last,len⟩ := svc
  exact ⟨xs,V,rd,xp,xq,last,Nat.le_trans len le⟩

theorem Service.pair (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (a : Park P Q w A) (z : Park P Q w C) (diff : A ≠ C)
    (init : ∀ i, CommonPeg P Q (c i))
    (sz : n = u+k) (clear : ∀ i, u ≤ i.val → c i ≠ A)
    (small : n ≤ 6) (direct : limit n ≤ l) (via : 2*(limit u+(2^k-1)) ≤ l) :
    Service c P Q B w l := by
  subst n
  by_cases same : B = A
  · subst B
    obtain ⟨ys,leg,op,oq,last,len⟩ := common_path ne init dst
      ((small_gather _ _ small).weaken direct)
    have tail : Service (n := u+k) (fun _ => A) P Q A w 0 :=
      Service.wait (fun _ => a)
        ⟨[],_,.done _,by simp [word,Avoids],by simp [word,Avoids],rfl,by simp⟩
    simpa using tail.prepend leg op oq last len
  have za : down P Q C ≠ down P Q A := fun h => diff (down_inj ne a.1 z.1 h.symm)
  have ba : down P Q B ≠ down P Q A := fun h => same (down_inj ne dst a.1 h)
  have sm : u ≤ 6 := by omega
  obtain ⟨d,first,park,last⟩ := Packets.park_pair (u := u) (k := k) (a := limit u)
    (down P Q ∘ c) _ _ _ za ba
    (fun i hi h => clear i hi (down_inj ne (init i) a.1 h))
    (fun y => small_gather y _ sm) (small_gather _ _ sm)
  obtain ⟨ys,leg,op,oq,fin,len⟩ := common_prefix ne init first
  have no (i) : Park P Q w ((up P Q ∘ d) i) := by
    rcases park i with h|h
    · simpa only [Function.comp_apply,h,up_down ne a.1] using a
    · simpa only [Function.comp_apply,h,up_down ne z.1] using z
  have inv : down P Q ∘ (up P Q ∘ d) = d := by
    funext i
    rcases park i with h|h
    · simp only [Function.comp_apply,h,up_down ne a.1]
    · simp only [Function.comp_apply,h,up_down ne z.1]
  rw [← inv] at last
  exact ((Service.finish ne dst no last).prepend leg op oq fin len).weaken (by omega)

/-- After keeping u small ranks, at least half of the larger
ranks avoid one of the two parking pegs. -/
theorem pair_choice (c : Board n 6) (parks : TwoPegs P Q w) (ds : List (Fin n))
    (room : 2*k ≤ ds.length+1) :
    ∃ A C, Park P Q w A ∧ Park P Q w C ∧ A ≠ C ∧
      ∃ ys, List.Sublist ys ds ∧ ys.length = k ∧ ∀ i ∈ ys, c i ≠ A := by
  obtain ⟨A,C,a,z,diff⟩ := parks
  let off (T : Fin 6) := fun i => decide (c i ≠ T)
  have le (xs : List (Fin n)) :
      xs.length ≤ (xs.filter (off A)).length + (xs.filter (off C)).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have one : off A i = true ∨ off C i = true := by
        by_cases h : c i = A
        · exact .inr (decide_eq_true (h ▸ diff))
        exact .inl (decide_eq_true h)
      rw [List.filter_cons,List.filter_cons,List.length_cons]
      split <;> split
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · rcases one with h|h <;> contradiction
  have pick (T : Fin 6) (ok : k ≤ (ds.filter (off T)).length) :
      ∃ ys, List.Sublist ys ds ∧ ys.length = k ∧ ∀ i ∈ ys, c i ≠ T := by
    have part := List.take_sublist k (ds.filter (off T))
    refine ⟨_,part.trans List.filter_sublist,by rw [List.length_take,Nat.min_eq_left ok],?_⟩
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp (part.subset h)).2
  by_cases enough : k ≤ (ds.filter (off A)).length
  · exact ⟨A,C,a,z,diff,pick A enough⟩
  exact ⟨C,A,z,a,Ne.symm diff,pick C (by have := le ds; omega)⟩

theorem pair_subset {S : Fin n → Prop} (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (parks : TwoPegs P Q w) (init : ∀ i, S i → CommonPeg P Q (c i))
    (room : u ≤ count S) (many : u+2*k ≤ count S+1) (small : u+k ≤ 6)
    (direct : limit (u+k) ≤ l) (via : 2*(limit u+(2^k-1)) ≤ l) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ count J = u+k ∧
      Service (c ∘ (ranks J).get) P Q B w l := by
  let top := (ranks S).take u
  have topLen : top.length = u := by rw [List.length_take]; exact Nat.min_eq_left room
  have lo : 2*k ≤ ((ranks S).drop u).length + 1 := by
    rw [List.length_drop]
    unfold count at *
    omega
  obtain ⟨A,C,a,z,ne',ys,sub,len,clear⟩ := pair_choice c parks _ lo
  have part : (top++ys).Sublist (ranks S) := by
    simpa only [List.take_append_drop] using sub.append_left ((ranks S).take u)
  let J := fun i => i ∈ top++ys
  have inc (i) (ji : J i) : S i := mem_ranks.mp (part.subset ji)
  have eq : ranks J = top++ys := rank_sublist part
  have size : (ranks J).length = u+k := by rw [eq,List.length_append,topLen,len]
  refine ⟨J,inc,size,?_⟩
  have ini (i) := init _ (inc _ ((members J _).mpr ⟨i,rfl⟩))
  apply Service.pair ne dst a z ne' ini size _ (by omega) (by rwa [size]) via
  intro i hi
  apply clear
  rw [List.get_eq_getElem]
  have tail (j : Nat) (hj : j < (ranks J).length) (lt : u ≤ j) : (ranks J)[j] ∈ ys := by
    revert hj
    rw [eq]
    intro hj
    rw [List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  exact tail _ i.isLt hi


variable {r t j : Nat} {f b : Fin n} {xs left pre mid post : List (Move n 6)}

/-- A packet copied up to launch can spend every move between the
cuts and both moves of each earlier visitor to the private peg. -/
theorem Located.launch_budget {J : Fin n → Prop}
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t)
    (sub : ∀ i, J i → Shares c xs P r i) (free : ∀ i, J i → ¬AtPeg c pre i P)
    (pay : 2^(t+1)*count (Shares c xs P r) + l ≤ 2*2^(t+1)*count J +
      (count (Shares c xs P r) - count J) +
      (2*count (Touched c xs P r pre) + work (fun i => i.val < r) mid)) :
    Budget 0 t xs left (pre++mid) r J (work J pre + l) := by
  let D := fun i => Shares c xs P r i ∧ ¬J i
  have size : count D + count J = count (Shares c xs P r) := remove_size sub
  have credit := work_many (k := 1) (xs := left) (S := D) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have erased := work_mono (A := D) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  apply loc.packet_budget pos sub
  have cost := loc.entries_copies sub free
  omega

def PairFits (t g q m : Nat) :=
  ∃ u k l, u+q ≤ g ∧ u+2*k+q ≤ g+1 ∧ u+k ≤ 6 ∧
    limit (u+k) ≤ l ∧ 2*(limit u+(2^k-1)) ≤ l ∧
    2^(t+1)*g + l ≤ 2*2^(t+1)*(u+k) + (g-(u+k)) + (2*q+m)

theorem Located.pair_fits (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t)
    (parks : TwoPegs P Q (high r (run c pre) mid))
    (fit : PairFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (work (fun i => i.val < r) mid)) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨u,k,l,room,many,sm,direct,via,pay⟩ := fit
  let S := Shares c xs P r
  let D := Touched c xs P r pre
  let T := fun i => S i ∧ ¬D i
  have sz : count T + count D = count S := remove_size (fun _ h => h.1)
  have init (i) (h : T i) : CommonPeg P Q (run c pre i) :=
    ⟨loc.share_exit h.1,fun eq => loc.cut.off.stays (loc.cut.off.start h.1.1.2)
      ⟨pre,mid++post,by rw [loc.cut.split,List.append_assoc],eq⟩⟩
  change u + count D ≤ count S at room
  change u + 2*k + count D ≤ count S+1 at many
  obtain ⟨J,inc,size,service⟩ := pair_subset o.ne ⟨loc.cut.away,loc.cut.other⟩ parks init
    (by omega) (by omega) sm direct via
  have sub (i) (hi : J i) := (inc i hi).1
  have free (i) (hi : J i) : ¬AtPeg c pre i P := fun h => (inc i hi).2 ⟨sub i hi,h⟩
  apply Service.can_clear (start := pre) (rest := mid) rfl sub free service
  exact loc.launch_budget o pos sub free (by rwa [size])

theorem seven_pair {q m : Nat} (early : q ≤ 3) (enough : 6 ≤ 2*q+m) (later : 5 ≤ q+m) :
    PairFits 1 7 q m := by
  by_cases big : q = 3
  · exact ⟨1,2,8,by omega,by omega,by decide,by decide,by decide,by omega⟩
  exact ⟨2,2,12,by omega,by omega,by decide,by decide,by decide,by omega⟩

theorem Located.seven_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tests : ScanTests 1 c left xs P Q r pre mid u 0)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (seven : count (Shares c xs P r) = 7) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  by_cases low : count (Touched c xs P r (pre++mid)) ≤ 4
  · apply loc.final_fits o (Nat.le_refl _)
    rw [seven]
    exact seven_fits low (loc.touch_lower (by have := rg.level_five.1; omega))
  obtain ⟨parks,early,enough⟩ := loc.seven_parks o short rg tests seven (by omega)
  apply loc.pair_fits o (Nat.le_refl _) parks
  rw [seven]
  have late := loc.touched_bounds.1
  have le := work_mono (A := Shares c xs P r) (C := fun i => i.val < r)
    (fun _ h => h.1.1) mid
  exact seven_pair early enough (by omega)

end Hanoi.Replay.Switch
