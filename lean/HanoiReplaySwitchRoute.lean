import HanoiReplaySwitchBounds
import HanoiReplaySwitchIntervals
import HanoiReplayPackets

/-! A route on the common pegs is the motion of a single representative.
Replacing a change of peg by a four-peg tower transfer produces a
clearance for an entire packet of low shares. -/
namespace Hanoi.Replay.Switch
open Essential General Gates

variable {n p k r t : Nat} {P Q A B : Fin p} {w : Word p}

def CommonPeg (P Q A : Fin p) := A ≠ P ∧ A ≠ Q

/-- The choice of the initial peg is external. A change can be made
at any time, including before the first or after the final request. -/
inductive Route (P Q B : Fin p) : Fin p → Word p → Nat → Prop
  | done : Route P Q B B [] 0
  | see {A e w k} (clear : ¬ends e.1 e.2 A) (rest : Route P Q B A w k) :
      Route P Q B A (e::w) k
  | change {A T w k} (free : CommonPeg P Q T) (rest : Route P Q B T w k) :
      Route P Q B A w (k+1)

/-- A schedule with a bound on the number of moves. -/
def Service (c : Board n p) (P Q B : Fin p) (w : Word p) (L : Nat) : Prop :=
  ∃ xs U, Reads c xs (requests w) U ∧ Avoids P (word c xs) ∧ Avoids Q (word c xs) ∧
    run c xs = (fun _ => B) ∧ xs.length ≤ L

theorem read_prepend {c : Board n p} {xs ys : List (Move n p)} {W U : Request p}
    (leg : LegalPath c xs) (read : Reads (run c xs) ys W U) :
    ∃ V, Reads c (xs++ys) W V := by
  induction xs generalizing c with
  | nil => exact ⟨_,read⟩
  | cons a xs ih =>
    obtain ⟨j,D⟩ := a
    obtain ⟨_,v⟩ := ih leg.2 read
    exact ⟨_,.move leg.1 v⟩

theorem Service.prepend {c d : Board n p} {xs : List (Move n p)} {l m : Nat}
    (rest : Service d P Q B w m)
    (leg : LegalPath c xs) (ep : Avoids P (word c xs)) (eq : Avoids Q (word c xs))
    (last : run c xs = d) (len : xs.length ≤ l) :
    Service c P Q B w (l+m) := by
  subst d
  obtain ⟨ys,_,read,yp,yq,fin,cost⟩ := rest
  obtain ⟨V,v⟩ := read_prepend leg read
  refine ⟨_,V,v,?_,?_,?_,?_⟩
  · rw [word_append]; exact ep.append yp
  · rw [word_append]; exact eq.append yq
  · rw [run_append,fin]
  · rw [List.length_append]; omega


theorem relabel_away {q : Nat} (g : Fin q → Fin p) (off : ∀ x, g x ≠ P)
    (v : Word q) : Avoids P (v.map (renameEdge g)) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact Avoids.single (off a.1) (off a.2) _ List.mem_cons_self

def down (P Q : Fin 6) : Fin 6 → Fin 4 := omitPeg (omitPeg P Q) ∘ omitPeg P

/-- Run any four-peg construction on the common pegs. -/
theorem common_path {P Q A : Fin 6} {c : Board n 6} {l : Nat} (ne : P ≠ Q)
    (init : ∀ i, CommonPeg P Q (c i)) (dst : CommonPeg P Q A)
    (plan : Reach (down P Q ∘ c) (fun _ => down P Q A) l) :
    ∃ xs, LegalPath c xs ∧ Avoids P (word c xs) ∧ Avoids Q (word c xs) ∧
      run c xs = (fun _ => A) ∧ xs.length ≤ l := by
  let R := omitPeg P Q
  let g := liftPeg P ∘ liftPeg R
  have inv (a) (ha : CommonPeg P Q a) : g (down P Q a) = a := by
    simp only [g,down,Function.comp_apply,R]
    rw [lift_omit _ _ (fun e => ha.2 (omit_inj ha.1 ne.symm e)), lift_omit _ _ ha.1]
  have off (x) : g x ≠ Q := fun e =>
    lift_off R x (lift_inj P (e.trans (lift_omit P Q ne.symm).symm))
  obtain ⟨ys,h,endp,sz⟩ := plan
  obtain ⟨xs,leg,last,wordeq,_⟩ := relabel g (fun _ => True)
    (fun _ _ _ _ e => lift_inj R (lift_inj P e)) _ ys h (fun _ => trivial) (fun _ _ => trivial)
  have start : g ∘ (down P Q ∘ c) = c := funext (fun i => inv _ (init i))
  rw [start] at leg last wordeq
  rw [endp] at last
  refine ⟨xs,leg,?_,?_,last.trans (funext (fun _ => inv A dst)),?_⟩
  · rw [wordeq]; exact relabel_away g (fun _ => lift_off P _) _
  · rw [wordeq]; exact relabel_away g off _
  · have size := congrArg List.length wordeq
    rw [length_word,List.length_map,length_word] at size
    omega


theorem Route.serve {P Q A B : Fin 6} {w : Word 6} (h : Route P Q B A w k)
    (ne : P ≠ Q) (init : CommonPeg P Q A) (n : Nat) :
    Service (n := n) (fun _ => A) P Q B w (k*frameFour n) := by
  induction h with
  | done =>
    exact ⟨[],_,.done _,by simp [word,Avoids],by simp [word,Avoids],rfl,by simp⟩
  | see clear _ ih =>
    obtain ⟨xs,U,rd,xp,xq,fin,len⟩ := ih init
    exact ⟨xs,_,.see (fun _ => clear) rd,xp,xq,fin,len⟩
  | @change A T w k atT _ ih =>
    have plan := (costs_of_four_plan (frameFour_spec n).1).transfer (down P Q A) (down P Q T)
    obtain ⟨xs,leg,xp,xq,last,len⟩ := common_path (c := fun _ : Fin n => A) ne
      (fun _ => init) atT plan
    rw [Nat.succ_mul,Nat.add_comm]
    exact (ih atT).prepend leg xp xq last len

theorem Route.gather {P Q A B : Fin 6} {w : Word 6} {c : Board n 6}
    (h : Route P Q B A w k) (ne : P ≠ Q) (atA : CommonPeg P Q A)
    (init : ∀ i, CommonPeg P Q (c i)) :
    Service c P Q B w ((2+k)*frameFour n) := by
  obtain ⟨xs,leg,xp,xq,last,len⟩ := common_path ne init atA
    (Packets.gather n (down P Q ∘ c) (down P Q A))
  rw [Nat.add_mul]
  exact (h.serve ne atA n).prepend leg xp xq last len

theorem Service.clearance {J : Fin n → Prop} {c : Board n p} {L : Nat}
    (h : Service (c ∘ (ranks J).get) P Q B w L) :
    ∃ a, Clearance J P Q B c w a ∧ a ≤ L := by
  obtain ⟨xs,U,read,xp,xq,fin,len⟩ := h
  exact ⟨xs.length,⟨xs,U,read,xp,xq,fun i => congrFun fin i,rfl⟩,len⟩


/-- Any representative confined to a single common peg throughout the
requests can finish at B with one final change. -/
theorem incomplete_route (free : CommonPeg P Q B) (few : ¬Complete P Q w) :
    ∃ A, CommonPeg P Q A ∧ Route P Q B A w 1 := by
  obtain ⟨A,hA⟩ := Classical.not_forall.mp few
  obtain ⟨ap,hp⟩ := Classical.not_imp.mp hA
  obtain ⟨aq,bad⟩ := Classical.not_imp.mp hp
  clear hA hp
  refine ⟨A,⟨ap,aq⟩,?_⟩
  clear few
  induction w with
  | nil => exact .change free .done
  | cons e w ih =>
    exact .see (fun h => bad ⟨_,List.mem_cons_self,h⟩)
      (ih (fun ⟨m,mem,h⟩ => bad ⟨m,List.mem_cons_of_mem _ mem,h⟩))

theorem count_subset {J S : Fin n → Prop} (sub : ∀ j, J j → S j) : count J ≤ count S := by
  rw [← count_focus sub]
  exact count_le _

variable {c : Board n 6} {xs left pre mid post start rest : List (Move n 6)}
    {X Y Z D : Fin 6} {f b : Fin n} {J : Fin n → Prop}

/-- The ordinary tower is paid from its own moves before the first cut.
All share moves there and all low moves between the two cuts remain. -/
theorem Located.packet_budget (loc : Located c xs X Y f b pre mid post r Z)
    (pos : 1 ≤ t) (sub : ∀ i, J i → Shares c xs X r i) {a : Nat}
    (pay : 2^(t+1)*count (Shares c xs X r) + a ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left +
        work (Shares c xs X r) pre + work (fun i => i.val < r) mid) :
    Budget 0 t xs left (pre++mid) r J a := by
  have lb := loc.ordinary_line (i := 1) pos (fun j _ => five j)
  rw [show 1+1 = 2 by decide] at lb
  have first (j) (v : Visits pre j) : Visits xs j := by
    rw [loc.cut.split,List.append_assoc]
    exact (visits_append ..).mpr (.inl v)
  have jle := Nat.le_trans (count_subset sub)
    (show count (Shares c xs X r) ≤ count (Low xs r) by rw [loc.group_size]; omega)
  have eq := congrArg (fun x => 2*2^(t+1)*x) (Nat.sub_add_cancel jle)
  dsimp only at eq
  rw [Budget,work_append,loc.group_work first]
  simp only [loc.group_size,Nat.mul_add,Nat.mul_assoc 2,Nat.zero_add] at eq pay ⊢
  omega

/-- Any retained packet can be copied for as long as it avoids the
private peg. This test only charges the shares, so the ordinary lower
bound and all discarded left letters are simultaneously available. -/
theorem Located.copy_budget (loc : Located c xs X Y f b pre mid post r Z)
    (pos : 1 ≤ t) (split : pre++mid = start++rest)
    (sub : ∀ i, J i → Shares c xs X r i) {a : Nat}
    (pay : 2^(t+1)*count (Shares c xs X r) + a ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left) :
    Budget 0 t xs left (pre++mid) r J (work J start + a) := by
  apply loc.packet_budget pos sub
  have cost := work_mono sub (pre++mid)
  rw [split,work_append J,← split,work_append] at cost
  have tail := work_mono (A := Shares c xs X r) (C := fun i => i.val < r)
    (fun _ h => h.1.1) mid
  omega


theorem Service.can_clear
    (split : pre++mid = start++rest)
    (sub : ∀ i, J i → Shares c xs X r i)
    (free : ∀ i, J i → ¬AtPeg c start i X) {L : Nat}
    (h : Service (run c start ∘ (ranks J).get) X Y Z (high r (run c start) rest) L)
    (pay : Budget 0 t xs left (pre++mid) r J (work J start + L)) :
    CanClear 0 t c xs left (pre++mid) r X Y Z := by
  obtain ⟨a,clear,le⟩ := Service.clearance h
  refine ⟨J,start,rest,a,split,fun i hi => (sub i hi).1,free,clear,?_⟩
  unfold Budget at pay ⊢
  omega

theorem Located.route (loc : Located c xs X Y f b pre mid post r Z)
    (ne : X ≠ Y) (split : pre++mid = start++rest)
    (sub : ∀ i, J i → Shares c xs X r i)
    (free : ∀ i, J i → ¬AtPeg c start i X)
    (atD : CommonPeg X Y D) (route : Route X Y Z D (high r (run c start) rest) k)
    (pay : Budget 0 t xs left (pre++mid) r J (work J start + (2+k)*frameFour (count J))) :
    CanClear 0 t c xs left (pre++mid) r X Y Z := by
  apply Service.can_clear split sub free _ pay
  apply route.gather ne atD
  intro j
  let i := (ranks J).get j
  have hi : J i := (members J _).mpr ⟨j,rfl⟩
  exact ⟨fun e => free i hi ⟨start,[],by simp,e⟩,
    fun e => loc.cut.off.stays (loc.cut.off.start (sub i hi).1.2)
      ⟨start,rest++post,by rw [loc.cut.split,split,List.append_assoc],e⟩⟩


theorem Located.untouched (loc : Located c xs X Y f b pre mid post r Z)
    (pos : 1 ≤ t) (ne : X ≠ Y)
    (free : ∀ i, Shares c xs X r i → ¬AtPeg c (pre++mid) i X)
    (fit : 2*frameFour (count (Shares c xs X r)) ≤ 2^(t+1)*count (Shares c xs X r)) :
    CanClear 0 t c xs left (pre++mid) r X Y Z := by
  apply loc.route (start := pre++mid) (rest := []) ne (by simp)
    (fun _ h => h) free ⟨loc.cut.away,loc.cut.other⟩ (.done)
  apply loc.copy_budget (rest := []) pos (by simp) (fun _ h => h)
  rw [Nat.add_zero,Nat.mul_assoc]
  omega

theorem Located.few_requests (loc : Located c xs X Y f b pre mid post r Z)
    (pos : 1 ≤ t) (ne : X ≠ Y) (split : pre++mid = start++rest)
    (sub : ∀ i, J i → Shares c xs X r i)
    (free : ∀ i, J i → ¬AtPeg c start i X)
    (few : ¬Complete X Y (high r (run c start) rest))
    (pay : 2^(t+1)*count (Shares c xs X r) + 3*frameFour (count J) ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left) :
    CanClear 0 t c xs left (pre++mid) r X Y Z := by
  obtain ⟨D,atD,h⟩ := incomplete_route ⟨loc.cut.away,loc.cut.other⟩ few
  exact loc.route ne split sub free atD h (loc.copy_budget pos split sub pay)

end Hanoi.Replay.Switch
