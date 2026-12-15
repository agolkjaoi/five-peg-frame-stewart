import HanoiReplayFinite

/-!
First departures and last uses on one arm of a replay pair.
The rank cut is in the *original* board. Stationary disks below it are
not part of the low group. A split into lists places the cut just before
the head of the second list, so that this move still counts as live.
-/
namespace Hanoi.Replay.Switch
open Essential

variable {n p : Nat} {c : Board n p} {P Q : Fin p} {f b : Fin n}
  {xs ys pre mid post : List (Move n p)}

def Low (xs : List (Move n p)) (r : Nat) (i : Fin n) : Prop :=
  i.val < r ∧ Visits xs i

def Live (xs : List (Move n p)) (r : Nat) (tail : List (Move n p)) : Prop :=
  ∀ i, Low xs r i → Visits tail i

/-- An ordinary disk first departs too late for some smaller active disk. -/
def Late (c : Board n p) (xs : List (Move n p)) (P : Fin p) (b : Fin n) : Prop :=
  c b = P ∧ ∃ us D vs, xs = us ++ (b,D)::vs ∧ ¬Visits us b ∧
    ¬Live xs b.val ((b,D)::vs)

/-- The first late departure, or a fixed disk on a common peg. In the
fixed case the whole path is available for choosing the first cut. -/
structure Boundary (c : Board n p) (xs : List (Move n p)) (P : Fin p)
    (f b : Fin n) (front back : List (Move n p)) : Prop where
  split : xs = front ++ back
  bound : b ≤ f
  early : ∀ i, i < b → ¬Late c xs P i
  stop : (b = f ∧ back = [] ∧ ¬Visits xs f ∧ c f ≠ P) ∨
    (c b = P ∧ ¬Visits front b ∧ ¬Live xs b.val back ∧ ∃ D vs, back = (b,D)::vs)

theorem boundary (P : Fin p) (idle : ¬Visits xs f) (away : c f ≠ P) :
    ∃ b front back, Boundary c xs P f b front back := by
  by_cases ex : ∃ i, i < f ∧ Late c xs P i
  · obtain ⟨d,lt,late⟩ := ex
    obtain ⟨_,⟨i,rfl,sm,h⟩,min⟩ := least_witness
      (A := fun r => ∃ i : Fin n, i.val = r ∧ i < f ∧ Late c xs P i)
      ⟨_,d,rfl,lt,late⟩
    obtain ⟨onP,us,D,vs,eq,fix,miss⟩ := h
    refine ⟨i,us,_,eq,Fin.le_of_lt sm,?_,.inr ⟨onP,fix,miss,D,vs,rfl⟩⟩
    intro j ji h
    have := min _ ⟨j,rfl,Fin.lt_trans ji sm,h⟩
    omega
  exact ⟨f,xs,[],List.append_nil xs |>.symm,Fin.le_refl _,
    fun i lt h => ex ⟨i,lt,h⟩,.inl ⟨rfl,rfl,idle,away⟩⟩

def Ordinary (c : Board n p) (xs : List (Move n p)) (P : Fin p)
    (b i : Fin n) : Prop := i < b ∧ Visits xs i ∧ c i = P

theorem Boundary.started (h : Boundary c xs P f b pre post) (leg : LegalPath c xs)
    {i : Fin n} (hi : Ordinary c xs P b i) : Visits pre i := by
  rcases h.stop with ⟨_,nil,_,_⟩ | ⟨onP,fix,_,D,vs,eq⟩
  · have v := hi.2.1
    rwa [h.split,nil,List.append_nil] at v
  apply Classical.byContradiction
  intro no
  rw [h.split,eq] at leg
  have step : Legal (run c pre) (b,D) := ((legalPath_append ..).mp leg).2.1
  have ii := run_stationary c i pre (fun a ha e => no ⟨a,ha,e⟩)
  have bb := run_stationary c b pre (fun a ha e => fix ⟨a,ha,e⟩)
  exact (step.2 i hi.1).1 (by simp only [ii,bb,hi.2.2,onP])

/-- The first cut t. It precedes the departure itself, also when it is
the first move of the path. -/
def Launch (c : Board n p) (xs : List (Move n p)) (P : Fin p) (b : Fin n)
    (pre rest : List (Move n p)) : Prop :=
  (pre = [] ∧ ∀ i, ¬Ordinary c xs P b i) ∨
    ∃ d D vs, Ordinary c xs P b d ∧ (∀ i, Ordinary c xs P b i → i ≤ d) ∧
      rest = (d,D)::vs ∧ ¬Visits pre d ∧ Live xs d.val rest

theorem Boundary.launch (h : Boundary c xs P f b pre post) (leg : LegalPath c xs) :
    ∃ us vs, pre = us ++ vs ∧ Launch c xs P b us (vs ++ post) := by
  by_cases ex : ∃ d, Ordinary c xs P b d
  case neg => exact ⟨[],pre,rfl,.inl ⟨rfl,fun i hi => ex ⟨i,hi⟩⟩⟩
  obtain ⟨e,he⟩ := ex
  obtain ⟨_,⟨d,rfl,hd⟩,min⟩ := least_witness
    (A := fun r => ∃ i : Fin n, n - i.val = r ∧ Ordinary c xs P b i) ⟨_,e,rfl,he⟩
  obtain ⟨us,D,vs,eq,fix⟩ := first_disk_move _ _ (h.started leg hd)
  have no : ¬Visits us d := fun ⟨a,ha,ea⟩ => fix a ha ea
  refine ⟨us,(d,D)::vs,eq,.inr ⟨d,D,vs++post,hd,?_,rfl,no,?_⟩⟩
  · intro i hi
    have := min _ ⟨i,rfl,hi⟩
    omega
  · intro i hi
    apply Classical.byContradiction
    intro missed
    exact h.early _ hd.1 ⟨hd.2.2,us,D,vs++post,by rw [h.split,eq,List.append_assoc]; rfl,
      no,fun live => missed (live i hi)⟩

/-- At t every finished low disk is larger than the departing bottom.
The private peg is empty in the low projection immediately afterwards. -/
theorem launch_clear (leg : LegalPath c (pre ++ post))
    (l : Launch c xs P b pre post) :
    (∀ i, Low xs b.val i → ¬Visits post i → c i ≠ P ∧ run c pre i ≠ P) ∧
    ((∃ j, Ordinary c xs P b j) →
      ∀ i, Low xs b.val i → run c (pre ++ post.take 1) i ≠ P) := by
  rcases l with ⟨nil,empty⟩ | ⟨d,D,vs,hd,max,rfl,fixed,live⟩
  · subst pre
    exact ⟨fun i hi _ => ⟨fun e => empty i ⟨hi.1,hi.2,e⟩,
      fun e => empty i ⟨hi.1,hi.2,e⟩⟩,fun ⟨j,hj⟩ => False.elim (empty j hj)⟩
  obtain ⟨front,tail⟩ := (legalPath_append ..).mp leg
  have src := (run_stationary c d pre (fun a ha e => fixed ⟨a,ha,e⟩)).trans hd.2.2
  have larger (i : Fin n) (lo : Low xs b.val i) (gt : d < i) :
      c i ≠ P ∧ run c pre i ≠ P := by
    have away : c i ≠ P := fun e => Fin.not_le.mpr gt (max i ⟨lo.1,lo.2,e⟩)
    refine ⟨away,?_⟩
    rw [← hd.2.2]
    exact blocked_larger_stays_off c gt pre front
      (fun a ha e => fixed ⟨a,ha,e⟩) (by rw [hd.2.2]; exact away)
  constructor
  · intro i lo done
    have ne : i ≠ d := by rintro rfl; exact done ⟨_,List.mem_cons_self,rfl⟩
    have ge : ¬i < d := fun lt => done (live i ⟨lt,lo.2⟩)
    exact larger i lo (by omega)
  · intro _ i lo
    rw [run_append]
    have step : Legal (run c pre) (d,D) := tail.1
    by_cases h : i = d
    · subst i
      simpa [run,place,src] using Ne.symm step.1
    have off : run c pre i ≠ P := by
      by_cases lt : i < d
      · rw [← src]; exact (step.2 i lt).1
      exact (larger i lo (by omega)).2
    simpa [run,place,h] using off

/-- If liveness is lost before the boundary, stop *on* the first
last move. Its disk is still live, and fixed afterwards. -/
theorem last_live {r : Nat} (ok : Live xs r (mid ++ post)) (bad : ¬Live xs r post) :
    ∃ us i D vs, mid = us ++ (i,D)::vs ∧ Low xs r i ∧
      Live xs r ((i,D)::(vs ++ post)) ∧ ¬Visits (vs ++ post) i := by
  induction mid with
  | nil => exact False.elim (bad ok)
  | cons a ms ih =>
    by_cases keep : Live xs r (ms ++ post)
    · obtain ⟨us,i,D,vs,e,h⟩ := ih keep
      exact ⟨a::us,i,D,vs,by simp [e],h⟩
    obtain ⟨i,hi,done⟩ : ∃ i, Low xs r i ∧ ¬Visits (ms ++ post) i := by
      apply Classical.byContradiction
      intro no
      exact keep (fun i hi => Classical.byContradiction (fun h => no ⟨i,hi,h⟩))
    have e := ((visits_cons a (ms++post) i).mp (ok i hi)).resolve_right done
    exact ⟨[],i,a.2,ms,by simp [← e],hi,by rw [← e]; exact ok,done⟩

/-- Upper moves before v avoid P and those from v avoid B. -/
structure Cut (c : Board n p) (xs : List (Move n p)) (P Q : Fin p) (r : Nat)
    (pre post : List (Move n p)) (B : Fin p) : Prop where
  split : xs = pre ++ post
  legal : LegalPath c xs
  off : Avoids Q (word c xs)
  bound : r ≤ n
  before : Avoids P (high r c pre)
  after : Avoids B (high r (run c pre) post)
  away : B ≠ P
  other : B ≠ Q
  live : Live xs r post

theorem Cut.parts {r : Nat} {B : Fin p} (h : Cut c xs P Q r pre post B) :
    LegalPath c pre ∧ LegalPath (run c pre) post :=
  (legalPath_append ..).mp (h.split ▸ h.legal)

theorem Cut.avoids {r : Nat} {B : Fin p} (h : Cut c xs P Q r pre post B) :
    Avoids Q (word c pre) ∧ Avoids Q (word (run c pre) post) := by
  have off := h.off
  rw [h.split,word_append] at off
  exact off.parts

/-- The boundary τ is t in the fixed case. Otherwise it is the first
departure of b, strictly after v. -/
def Timing (c : Board n p) (xs : List (Move n p)) (P : Fin p) (f b : Fin n)
    (pre mid post : List (Move n p)) : Prop :=
  (b = f ∧ mid = []) ∨
    (c b = P ∧ ∃ rest D vs, post = rest ++ (b,D)::vs ∧ rest ≠ [] ∧
      ¬Visits (pre ++ mid ++ rest) b ∧ ¬Live xs b.val ((b,D)::vs))

/-- r may be lowered from b when a share has already finished at t.
No active ordinary disk is lost by this change. -/
structure Located (c : Board n p) (xs : List (Move n p)) (P Q : Fin p) (f b : Fin n)
    (pre mid post : List (Move n p)) (r : Nat) (B : Fin p) : Prop where
  start : Launch c xs P b pre (mid ++ post)
  cut : Cut c xs P Q r (pre ++ mid) post B
  bound : r ≤ b.val
  upper : b ≤ f
  early : ∀ i, i < b → ¬Late c xs P i
  ordinary : ∀ i, Ordinary c xs P b i → i.val < r
  time : Timing c xs P f b pre mid post

theorem Located.at_start {r : Nat} {B : Fin p}
    (h : Located c xs P Q f b pre mid post r B) :
    Live xs r (mid ++ post) ∧
    ((∃ i, Ordinary c xs P b i) →
      ∀ i, Low xs r i → run c (pre ++ (mid ++ post).take 1) i ≠ P) := by
  have leg := h.cut.legal
  rw [h.cut.split,List.append_assoc] at leg
  exact ⟨fun i hi => (visits_append ..).mpr (.inr (h.cut.live i hi)),
    fun ex i hi => (launch_clear leg h.start).2 ex i ⟨Nat.lt_of_lt_of_le hi.1 h.bound,hi.2⟩⟩

/-- The first cut t and the switch v from §§2–3 of the two-cut
argument. The inactive disk f can be any fixed common resident. -/
theorem locate (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (idle : ¬Visits xs f) (fp : c f ≠ P) (fq : c f ≠ Q) :
    ∃ b pre mid post r B, Located c xs P Q f b pre mid post r B := by
  obtain ⟨b,front,back,h⟩ := boundary P idle fp
  obtain ⟨us,ms,e,l⟩ := h.launch leg
  subst front
  have eq : xs = us ++ (ms ++ back) := h.split.trans (List.append_assoc ..)
  have path : LegalPath c (us ++ (ms ++ back)) := eq ▸ leg
  have step := (legalPath_append ..).mp path
  have moment : Timing c xs P f b us [] (ms ++ back) := by
    rcases h.stop with ⟨e,_⟩ | ⟨atP,fix,bad,D,vs,eb⟩
    · exact .inl ⟨e,rfl⟩
    · subst back
      refine .inr ⟨atP,ms,D,vs,rfl,?_,by simpa using fix,bad⟩
      intro nil
      subst ms
      rcases l with ⟨e,_⟩ | ⟨d,T,rs,hd,_,head,_⟩
      · subst us
        apply bad
        intro i hi
        have v := hi.2
        rwa [eq,List.nil_append,List.nil_append] at v
      · have same : b = d := (Prod.mk.inj (List.cons.inj head).1).1
        exact Fin.ne_of_lt hd.1 same.symm
  by_cases ready : Live xs b.val (ms ++ back)
  case neg =>
    obtain ⟨i,hi,done⟩ : ∃ i, Low xs b.val i ∧ ¬Visits (ms ++ back) i := by
      apply Classical.byContradiction
      intro no
      exact ready (fun i hi => Classical.byContradiction (fun h => no ⟨i,hi,h⟩))
    obtain ⟨_,⟨a,rfl,ha,stop⟩,least⟩ := least_witness
      (A := fun r => ∃ a : Fin n, a.val = r ∧ Low xs b.val a ∧ ¬Visits (ms ++ back) a)
      ⟨_,i,rfl,hi,done⟩
    have minLive : Live xs a.val (ms ++ back) := by
      intro j hj
      apply Classical.byContradiction
      intro miss
      exact Nat.not_le_of_lt hj.1 (least _ ⟨j,rfl,⟨Nat.lt_trans hj.1 ha.1,hj.2⟩,miss⟩)
    have preOff : Avoids P (high a.val c us) ∧
        ∀ j, Ordinary c xs P b j → j.val < a.val := by
      rcases l with ⟨nil,no⟩ | ⟨d,D,vs,hd,max,s,fix,live⟩
      · exact ⟨by simp [nil,high,Avoids],fun j hj => False.elim (no j hj)⟩
      · have gt : d < a := by
          have ge : ¬a < d := fun lt => stop (live _ ⟨lt,ha.2⟩)
          have ne : a ≠ d := by
            rintro rfl
            apply stop
            rw [s]; exact ⟨_,List.mem_cons_self,rfl⟩
          omega
        exact ⟨hd.2.2 ▸ locked d (Fin.le_of_lt gt) c us step.1 fix,
          fun j hj => Fin.lt_of_le_of_lt (max j hj) gt⟩
    have away := (launch_clear path l).1 a ha stop
    have other : run c us a ≠ Q := fun e => off.stays (off.start ha.2) ⟨_,_,eq,e⟩
    refine ⟨b,us,[],ms++back,a.val,run c us a,l,?_,Nat.le_of_lt ha.1,h.bound,
      h.early,preOff.2,moment⟩
    rw [List.append_nil]
    exact ⟨eq,leg,off,Nat.le_of_lt a.isLt,preOff.1,
      locked _ (Nat.le_refl _) _ _ step.2 stop,away.2,other,minLive⟩
  rcases h.stop with ⟨rfl,_,fix,away⟩ | ⟨atP,fix,bad,D,vs,eb⟩
  · rw [eq,visits_append] at fix
    have preOff : Avoids P (high b.val c us) := by
      rcases l with ⟨nil,_⟩ | ⟨d,D,vs,hd,_,_,fix,_⟩
      · simp [nil,high,Avoids]
      · rw [← hd.2.2]
        exact locked _ (Fin.le_of_lt hd.1) _ _ step.1 fix
    have src := run_stationary c b us (fun a ha e => fix (.inl ⟨a,ha,e⟩))
    refine ⟨b,us,[],ms++back,b.val,c b,l,?_,Nat.le_refl _,h.bound,h.early,
      fun _ hj => hj.1,moment⟩
    rw [List.append_nil]
    refine ⟨eq,leg,off,Nat.le_of_lt b.isLt,preOff,?_,away,fq,ready⟩
    rw [← src]
    exact locked _ (Nat.le_refl _) _ _ step.2 (fun v => fix (.inr v))
  · obtain ⟨ws,i,T,rs,em,lo,live,done⟩ := last_live ready bad
    subst ms
    subst back
    let zs := rs ++ (b,D)::vs
    have split : xs = us ++ ws ++ (i,T)::zs := by simp [zs,eq]
    have all : LegalPath c (us ++ ws ++ (i,T)::zs) := split ▸ leg
    obtain ⟨before,after⟩ := (legalPath_append ..).mp all
    have fixed : ¬Visits (us ++ ws) b := by
      rw [← List.append_assoc,visits_append] at fix
      exact fun v => fix (.inl v)
    have beforeP : Avoids P (high b.val c (us ++ ws)) := by
      rw [← atP]
      exact locked _ (Nat.le_refl _) _ _ before fixed
    let d := place (run c (us ++ ws)) i T
    have di : d i = T := by simp [d,place]
    have db : d b = P := by
      have ne : b ≠ i := by have := lo.1; omega
      simpa [d,place,ne] using (run_stationary c b _ (fun a ha e => fixed ⟨a,ha,e⟩)).trans atP
    have tail : LegalPath d zs := after.2
    have tp : T ≠ P := by
      rw [← di]
      exact fun e => (barrier _ _ lo.1 d _ tail done).1 (db.trans e.symm)
        ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
    have tq : T ≠ Q := off.dests _ (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have afterT : Avoids T (high b.val (run c (us ++ ws)) ((i,T)::zs)) := by
      rw [high,if_pos lo.1]
      have hT := locked i (Nat.le_of_lt lo.1) d _ tail done
      rw [di] at hT
      exact hT
    refine ⟨b,us,ws,_,b.val,T,?_,⟨split,leg,off,Nat.le_of_lt b.isLt,beforeP,afterT,
      tp,tq,live⟩,Nat.le_refl _,h.bound,h.early,fun _ hj => hj.1,
      .inr ⟨atP,(i,T)::rs,D,vs,rfl,by simp,?_,bad⟩⟩
    · rw [List.append_assoc] at l
      exact l
    · rwa [List.append_assoc]

end Hanoi.Replay.Switch
