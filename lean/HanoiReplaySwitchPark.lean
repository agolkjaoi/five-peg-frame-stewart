import HanoiReplaySwitchFinal

/-! Two pegs left free by the requests. The ordinary disks stationary
from launch to switch cannot all lie on a single common peg if their
transfer would cost more than the available ordinary prefix. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation GatherBook

variable {n r : Nat} {c : Board n 6} {P Q B A : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)} {S : Fin n → Prop}

def Park (P Q : Fin 6) (w : Word 6) (A : Fin 6) :=
  CommonPeg P Q A ∧ ∀ m ∈ requests w, ¬m A

def TwoPegs (P Q : Fin 6) (w : Word 6) :=
  ∃ A C, Park P Q w A ∧ Park P Q w C ∧ A ≠ C

/-- Charge an actual transfer of the selected disks, deleting the
unused peg. No price assumption is needed for this slope. -/
theorem transfer_line (leg : LegalPath c pre) (off : Avoids Q (word c pre))
    (ne : P ≠ Q) (atA : CommonPeg P Q A)
    (start : ∀ i, S i → c i = P) (finish : ∀ i, S i → run c pre i = A) :
    4*count S ≤ work S pre + 9 := by
  obtain ⟨ys,path⟩ := focusRanks S leg
  have mem j : S ((ranks S).get j) := (members S _).mpr ⟨j,rfl⟩
  have src : c ∘ (ranks S).get = fun _ => P := funext (fun j => start _ (mem j))
  have dst : run (c ∘ (ranks S).get) ys = fun _ => A :=
    path.last.trans (funext (fun j => finish _ (mem j)))
  obtain ⟨zs,l,last,letters,_⟩ := shrink _ _ path.legal (off.sub path.letters)
    (fun j => by rw [src]; exact ne)
  rw [dst,src] at last
  rw [src] at l
  have len := congrArg List.length letters
  rw [List.length_map,length_word,length_word,path.len] at len
  have d := tower_lower 2 (count S) (omitPeg Q P) (omitPeg Q A)
    (fun h => atA.1 (omit_inj atA.2 ne h.symm)) zs l last
  have bound : EssentialLowerBound (count S) 5 (count S) :=
    fun q us => Grosu.disk_count _ _ q us
  have := same_size 2 bound
  omega

theorem Located.park_idle (loc : Located c xs P Q f b pre mid post r B)
    (nz : mid ≠ []) {i : Fin n} (hi : Ordinary c xs P b i) (idle : ¬Visits mid i) :
    Park P Q (high r (run c pre) mid) (run c pre i) := by
  have low : Low xs r i := ⟨loc.ordinary _ hi,hi.2.1⟩
  have leg := ((legalPath_append ..).mp loc.cut.parts.1).2
  have stop := locked i (Nat.le_of_lt low.1) _ _ leg idle
  refine ⟨⟨?_,?_⟩,?_⟩
  · have exit := loc.at_start.2 ⟨i,hi⟩ i low
    cases mid with
    | nil => contradiction
    | cons a mid =>
      have away : i ≠ a.1 := fun eq => idle ⟨_,List.mem_cons_self,eq.symm⟩
      simpa [run_append,run,place,away] using exit
  · exact fun eq => loc.cut.off.stays (loc.cut.off.start low.2)
      ⟨pre,mid++post,by rw [loc.cut.split,List.append_assoc],eq⟩
  · intro m hm hit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    exact hit.elim (fun h => (stop e he).1 h.symm) (fun h => (stop e he).2 h.symm)

/-- If just one common peg is available, the ordinary disks that
move after launch, except possibly the bottom, also moved before it. -/
theorem Located.one_park_cost (loc : Located c xs P Q f b pre mid post r B)
    (ne : P ≠ Q) (nz : mid ≠ []) (park : Park P Q (high r (run c pre) mid) A)
    (few : ¬TwoPegs P Q (high r (run c pre) mid)) :
    4*count (Ordinary c xs P b) ≤ work (Ordinary c xs P b) pre +
      3*work (Ordinary c xs P b) mid + 10 := by
  let O := Ordinary c xs P b
  let D := fun i => O i ∧ Visits mid i
  let I := fun i => O i ∧ ¬D i
  have sub (i) (h : D i) : O i := h.1
  have sz : count I + count D = count O := remove_size sub
  have part : work O pre = work I pre + work D pre := by
    apply work_partition
    · intro i _
      by_cases di : D i
      · exact ⟨fun _ => .inr di,fun _ => sub i di⟩
      simp [I,di]
    exact fun _ h k => h.2 k
  have off := loc.cut.avoids.1
  rw [word_append] at off
  have line := transfer_line (S := I) ((legalPath_append ..).mp loc.cut.parts.1).1
    off.parts.1 ne park.1 (fun _ h => h.1.2.2) (by
      intro i hi
      have p := loc.park_idle nz hi.1 (fun h => hi.2 ⟨hi.1,h⟩)
      exact Classical.byContradiction (fun diff => few ⟨_,_,p,park,diff⟩))
  have after := work_many (S := D) (xs := mid) (k := 1) (fun _ h => work_seen h.2)
  have le := work_mono sub mid
  have before := work_many (S := D) (xs := pre++(mid++post).take 1) (k := 1) (by
    intro i hi
    apply work_seen
    apply Classical.byContradiction
    intro absent
    have away := loc.at_start.2 ⟨i,hi.1⟩ i ⟨loc.ordinary i hi.1,hi.1.2.1⟩
    exact away ((run_stationary _ _ _ (fun a h eq => absent ⟨a,h,eq⟩)).trans hi.1.2.2))
  rw [work_append] at before
  have first := Nat.le_trans (work_le (A := D) ((mid++post).take 1))
    (List.length_take_le 1 _)
  change 4*count O ≤ work O pre + 3*work O mid + 10
  omega

theorem Located.touched_bounds (loc : Located c xs P Q f b pre mid post r B) :
    let S := Shares c xs P r
    let e := count (Touched c xs P r (pre++mid))
    let q := count (Touched c xs P r pre)
    e ≤ q + work S mid ∧ 2*q ≤ work S pre := by
  let S := Shares c xs P r
  let D := Touched c xs P r pre
  let T := Touched c xs P r (pre++mid)
  let L := fun i => T i ∧ ¬D i
  have early (i) (di : D i) : T i := by
    obtain ⟨a,z,eq,hit⟩ := di.2
    exact ⟨di.1,a,z++mid,by rw [eq,List.append_assoc],hit⟩
  have sz : count L + count D = count T := remove_size early
  have before := work_mono (A := D) (C := S) (fun _ h => h.1) pre
  have late := work_many (S := L) (xs := mid) (k := 1) (by
    intro i h
    have hit := h.1.2.split.resolve_left (fun a => h.2 ⟨h.1.1,a⟩)
    exact work_seen (Classical.byContradiction (fun idle =>
      loc.share_exit h.1.1 (hit.start_of_idle idle))))
  have after := work_mono (A := L) (C := S) (fun _ h => h.1.1) mid
  refine ⟨?_,Nat.le_trans loc.entries before⟩
  change count T ≤ count D + work S mid
  omega

theorem seven_fits {e x : Nat} (small : e ≤ 4) (gap : 0 < e → e < x) :
    FinalFits 1 7 e x := by
  by_cases two : e ≤ 2
  · exact ⟨5,by decide,by omega,by simp [limit]; omega⟩
  by_cases three : e = 3
  · exact ⟨4,by decide,by omega,by simp [limit]; omega⟩
  exact ⟨3,by decide,by omega,by simp [limit]; omega⟩

theorem Located.seven_parks {u : Nat} (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (tests : ScanTests 1 c left xs P Q r pre mid u 0)
    (seven : count (Shares c xs P r) = 7)
    (many : 5 ≤ count (Touched c xs P r (pre++mid))) :
    TwoPegs P Q (high r (run c pre) mid) ∧
      count (Touched c xs P r pre) ≤ 3 ∧
      6 ≤ 2*count (Touched c xs P r pre) + work (fun i => i.val < r) mid := by
  have lim := loc.scan_bound o short tests.before
  rw [seven] at lim
  obtain ⟨ent,ear⟩ := loc.touched_bounds
  have nz : mid ≠ [] := by
    intro h
    rw [h,List.append_nil] at many
    omega
  have cap := rg.level_five
  have one := loc.started_mid (by omega) nz
  have m := loc.group_work (ys := mid) (fun i h => by
    rw [loc.cut.split,visits_append,visits_append]
    exact .inl (.inr h))
  refine ⟨?_,by omega,by omega⟩
  apply Classical.byContradiction
  intro few
  obtain ⟨A,a,free⟩ := tests.after.missed_peg
  have line := loc.one_park_cost o.ne nz (A := A) ⟨a,free⟩ few
  have part := loc.group_work (ys := pre) (fun i h => by
    rw [loc.cut.split,List.append_assoc,visits_append]
    exact .inl h)
  have upper := cap.2.2.2.2.2.2
  rw [work_append,part,seven] at upper
  omega

end Hanoi.Replay.Switch
