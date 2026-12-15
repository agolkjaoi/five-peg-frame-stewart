import HanoiGatherSelect

/-! Charging a final gathering after copying through the switch.
Discarding a low share pays for its moves on the original left
and for all of its right moves before the switch. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Gates

variable {n p t k r : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)} {S D J : Fin n → Prop}

theorem single_work (i : Fin n) (ys : List (Move n p)) :
    work (fun j => j = i) ys = movesOf [i] ys := by
  apply List.countP_congr
  intro m _
  simp

theorem extra_work {ys : List (Move n p)} (sub : ∀ i, D i → S i)
    (all : ∀ i, S i → Visits ys i)
    (two : ∀ i, D i → 2 ≤ work (fun j => j = i) ys) :
    count S + count D ≤ work S ys := by
  have rest := work_many (xs := ys) (k := 1) (S := fun i => S i ∧ ¬D i)
    (fun _ h => work_seen (all _ h.1))
  have total := remove_size sub
  have extra := work_many two
  have part : work S ys = work (fun i => S i ∧ ¬D i) ys + work D ys := by
    apply work_partition
    · intro i _
      by_cases di : D i
      · exact ⟨fun _ => .inr di,fun _ => sub i di⟩
      simp [di]
    exact fun _ no yes => no.2 yes
  omega

theorem Located.final_budget (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (sub : ∀ i, J i → Shares c xs P r i)
    (pay : 2^(t+1)*count (Shares c xs P r) + k ≤ 2*2^(t+1)*count J +
      work (fun i => Shares c xs P r i ∧ ¬J i) (left++(pre++mid)) +
      work (Ordinary c xs P b) mid) :
    Budget 0 t xs left (pre++mid) r J (work J (pre++mid) + k) := by
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have erased := work_mono (A := E) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  have part : work (Shares c xs P r) (pre++mid) =
      work E (pre++mid) + work J (pre++mid) := by
    apply work_partition
    · intro i _
      by_cases ji : J i
      · exact ⟨fun _ => .inr ji,fun _ => sub _ ji⟩
      simp [E,ji]
    exact fun _ no yes => no.2 yes
  have all (i) (hit : Visits mid i) : Visits xs i := by
    rw [loc.cut.split,visits_append,visits_append]
    exact .inl (.inr hit)
  apply loc.packet_budget pos sub
  rw [loc.group_work all]
  rw [work_append (Shares c xs P r)] at part
  rw [work_append _ left] at pay
  unfold E at part erased
  omega

theorem Located.final_gather (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q) (sub : ∀ i, J i → Shares c xs P r i)
    (free : ∀ i, J i → ¬AtPeg c (pre++mid) i P)
    (gather : Reach (down P Q ∘ run c (pre++mid) ∘ (ranks J).get)
      (fun _ => down P Q B) k)
    (pay : 2^(t+1)*count (Shares c xs P r) + k ≤ 2*2^(t+1)*count J +
      work (fun i => Shares c xs P r i ∧ ¬J i) (left++(pre++mid)) +
      work (Ordinary c xs P b) mid) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  have init (j : Fin (ranks J).length) :
      CommonPeg P Q ((run c (pre++mid) ∘ (ranks J).get) j) := by
    let i := (ranks J).get j
    have ji : J i := (members J i).mpr ⟨j,rfl⟩
    exact ⟨fun eq => free i ji ⟨pre++mid,[],by simp,eq⟩,
      fun eq => loc.cut.off.stays (loc.cut.off.start (sub i ji).1.2)
        ⟨_,_,loc.cut.split,eq⟩⟩
  obtain ⟨ys,path,op,oq,last,len⟩ := common_path ne init
    ⟨loc.cut.away,loc.cut.other⟩ gather
  obtain ⟨U,rd⟩ := (no_requests _ _).mpr path
  exact Service.can_clear (start := pre++mid) (rest := []) (by simp) sub free
    ⟨ys,U,rd,op,oq,last,len⟩ (loc.final_budget pos sub pay)

/-- Choose six disks. If two disks cost extra, omit both. Otherwise
the one-move disks are still on their original pegs and have distinct
destinations from a common source. They occupy each peg at most four
times, just the hypothesis of the window check. -/
theorem select_nine {front : List (Move n 6)} (ne : P ≠ Q)
    (leg : LegalPath c left) (off : Avoids P (word c left))
    (seen : ∀ i, S i → Visits left i) (away : ∀ i, S i → c i ≠ Q)
    (size : count S = 9) (B : Fin 6) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ count J = 6 ∧
      ∃ d, Reach (down P Q ∘ run c front ∘ (ranks J).get) (fun _ => down P Q B) d ∧
        d ≤ 12 + work (fun i => S i ∧ ¬J i) (left++front) := by
  let D := fun i => S i ∧ 2 ≤ work (fun j => j = i) (left++front)
  let T := fun i => S i ∧ ¬D i
  have live (i) (si : S i) : Visits (left++front) i :=
    (visits_append ..).mpr (.inl (seen i si))
  have paid (J E : Fin n → Prop) (js : ∀ i, J i → S i) (j6 : count J = 6)
      (ed : ∀ i, E i → D i) (no : ∀ i, E i → ¬J i) :
      3 + count E ≤ work (fun i => S i ∧ ¬J i) (left++front) := by
    have h := extra_work (S := fun i => S i ∧ ¬J i)
      (fun i e => And.intro (ed i e).1 (no i e)) (fun i s => live i s.1)
      (fun i e => (ed i e).2)
    have := remove_size js
    omega
  by_cases many : 2 ≤ count D
  · obtain ⟨E,ed,e2⟩ := choose_size many
    have leftOver := remove_size (S := S) (fun i e => (ed i e).1)
    obtain ⟨J,sub,j6⟩ := choose_size (S := fun i => S i ∧ ¬E i) (d := 6) (by omega)
    have js (i) (ji : J i) := (sub i ji).1
    have credit := paid J E js j6 ed (fun i ei ji => (sub i ji).2 ei)
    refine ⟨J,js,j6,17,?_,by omega⟩
    have lim : limit (ranks J).length = 17 := by
      change limit (count J) = 17
      rw [j6]; rfl
    rw [← lim]
    exact small_gather _ _ (Nat.le_of_eq j6)
  have simple (i) (ti : T i) :
      movesOf [i] left = 1 ∧ run c front i = c i := by
    have hi : ¬2 ≤ work (fun j => j = i) (left++front) := fun h => ti.2 ⟨ti.1,h⟩
    rw [work_append,single_work,single_work] at hi
    have lo := work_seen (seen i ti.1)
    rw [single_work] at lo
    exact ⟨by omega,Grosu.stationary_of_zero _ _ _ (by omega)⟩
  have cap := row_cap (S := T) ne leg off (fun i ti => (simple i ti).1)
    (fun i ti => seen i ti.1) (fun i ti => away i ti.1) (down P Q B)
  let f := home (down P Q B) ∘ (down P Q ∘ run c front)
  have start : (ranks T).map f = (ranks T).map (home (down P Q B) ∘ (down P Q ∘ c)) := by
    apply List.map_congr_left
    intro i m
    simp only [f,Function.comp_apply,(simple i (mem_ranks.mp m)).2]
  have td : count T + count D = 9 := (remove_size (S := S) (D := D) (fun _ di => di.1)).trans size
  have pick : FindSix ((ranks T).map f) (15 + count D) := by
    rw [start]
    by_cases zero : count D = 0
    · rw [zero]
      apply six_from_nine _ cap
      rw [List.length_map]
      change count T = 9
      omega
    rw [show count D = 1 by omega]
    apply six_from_eight _ cap
    rw [List.length_map]
    change count T = 8
    omega
  obtain ⟨J,sub,j6,gather⟩ := selected (S := T) (c := down P Q ∘ run c front)
    (a := down P Q B) pick
  have js (i) (ji : J i) := (sub i ji).1
  have credit := paid J D js j6 (fun _ h => h) (fun i di ji => (sub i ji).2 di)
  exact ⟨J,js,j6,_,gather,by omega⟩

theorem Located.nine_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (h : Scan P Q r c pre k) (nine : count (Shares c xs P r) = 9) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  have free := loc.nine_free o short tight h nine
  obtain ⟨J,sub,j6,d,gather,le⟩ := select_nine (front := pre++mid)
    (S := Shares c xs P r) o.ne o.l o.offP
    (fun i si => o.shared (Nat.le_trans loc.bound loc.upper) i si.1 si.2)
    (fun _ si => o.offQ.start si.1.2) nine B
  apply loc.final_gather (Nat.le_refl _) o.ne sub (fun i ji => free i (sub i ji)) gather
  rw [nine,j6]
  omega

end Hanoi.Replay.Switch
