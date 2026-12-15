import HanoiReplayCornerProject

/-! Interleave a packet on three pegs with any legal sequence of larger
moves using these pegs. Read the sequence from the prescribed join
backwards. A visit to all three pegs forces every packet disk to move. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n q r j : Nat} {S : List (Fin p)} {A : Fin p}
    {c : Board r p} {v : Board j p} {J : Fin q → Fin r} {xs : List (Move j p)}

/-- Exactly the packet ranks occupy the three common pegs.
Private ranks may occur anywhere in the size order. -/
structure Layout (S : List (Fin p)) (c : Board r p) (J : Fin q → Fin r) : Prop where
  ord : ∀ i k, i < k → J i < J k
  resident : Resident S (c ∘ J)
  full : ∀ i, c i ∈ S → ∃ k, J k = i

theorem Layout.gather (h : Layout S c J) (s : Triangle S) (a : A ∈ S) :
    ∃ ms, LegalPath c ms ∧ Layout S (run c ms) J ∧
      (∀ i, run c ms i ∈ S → run c ms i = A) ∧ ms.length+1 ≤ 2^q := by
  obtain ⟨us,l,len⟩ := s.land h.resident a
  obtain ⟨ms,leg,w,_,last,stay,_⟩ := mount_path J h.ord (d := c) (u := c ∘ J)
    (fun _ => rfl) (fun _ i _ => h.full i) l.legal l.inside
  have full (i) (mem : run c ms i ∈ S) : ∃ k, J k = i := by
    apply Classical.byContradiction
    intro no
    rw [stay i (fun k e => no ⟨k,e⟩)] at mem
    exact no (h.full i mem)
  have atA (k) : run c ms (J k) = A := by rw [last,l.last]
  refine ⟨ms,leg,⟨h.ord,fun i => by simpa only [Function.comp_apply,atA] using a,full⟩,?_,?_⟩
  · intro i mem
    obtain ⟨k,rfl⟩ := full i mem
    exact atA k
  have cost := congrArg List.length w
  rw [length_word,length_word,len] at cost
  rw [cost];exact dist_bound S _ _

/-- Every high letter can be preceded by a gathering to its unused
peg. This includes successive letters on the same edge. -/
theorem Layout.interleave (h : Layout S c J) (s : Triangle S)
    (leg : LegalPath v xs) (inside : Inside S (word v xs)) :
    ∃ ms, LegalPath (stack c v) ms ∧ high r (stack c v) ms = word v xs ∧
      (∀ i, Visits xs i → Visits ms (Fin.natAdd r i)) ∧
      ms.length ≤ 2^q * xs.length := by
  induction xs generalizing v c with
  | nil => exact ⟨[],trivial,rfl,fun _ e => by simp [Visits] at e,Nat.zero_le _⟩
  | cons b xs ih =>
    obtain ⟨i,B⟩ := b
    have src : v i ∈ S := Classical.byContradiction (fun no => (inside _ no).step.1.1 rfl)
    have dst : B ∈ S := Inside.dest inside
    have ne : v i ≠ B := leg.1.1
    obtain ⟨A,a,va,ba⟩ := spare s.nd s.size src dst ne
    obtain ⟨us,l,k,endA,cost⟩ := h.gather s a
    obtain ⟨vs,lv,letters,hit,len⟩ := ih k leg.2 (fun _ no => (inside _ no).step.2)
    obtain ⟨ls,join,_⟩ := path_stack v l
    let bs := us.map (renumber (Fin.castAdd j))
    have empty : high r (stack c v) bs = [] := by
      apply high_idle
      rintro d ge ⟨b,hb,rfl⟩
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.not_le_of_lt m.1.isLt ge
    have step : Legal (stack (run c us) v) (Fin.natAdd r i,B) := by
      rw [legal_right]
      refine ⟨leg.1,fun d => ⟨?_,?_⟩⟩
      · intro e
        exact va (e.symm.trans (endA d (e.symm ▸ src)))
      · intro e
        exact ba (e.symm.trans (endA d (e.symm ▸ dst)))
    refine ⟨bs ++ (Fin.natAdd r i,B)::vs,(legalPath_append ..).mpr ⟨ls,?_⟩,?_,?_,?_⟩
    · change LegalPath (run _ (us.map _)) _
      rw [join]
      exact ⟨step,by simp only [place_right];exact lv⟩
    · rw [high_append,empty,List.nil_append]
      simp only [bs,join,high,if_neg (show ¬ (Fin.natAdd r i).val < r by simp),stack_right,
        place_right,word,letters]
    · intro d v
      apply (visits_append ..).mpr
      exact .inr ((visits_cons ..).mpr (((visits_cons ..).mp v).imp (congrArg (Fin.natAdd r)) (hit d)))
    simp only [bs,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    omega


/-- An empty choice or an affordable sequence that uses every peg.
The order of the three pairs is unrestricted. -/
def Fits (S : List (Fin p)) (budget : Nat) (U : Word p) :=
  U = [] ∨ U.length ≤ budget ∧ ∀ A ∈ S, ¬Avoids A U

theorem Layout.activate (h : Layout S c J) (s : Triangle S) :
    ∃ us, LegalPath c us ∧ (∀ i, Visits us (J i)) ∧ us.length + 1 ≤ 2^q := by
  cases q with
  | zero => exact ⟨[],trivial,fun i => Fin.elim0 i,Nat.le_refl _⟩
  | succ q =>
    obtain ⟨us,l,inside,act,len⟩ := s.activate h.resident
    obtain ⟨ms,leg,eq,hit,_⟩ := mount_path J h.ord (d := c) (u := c ∘ J)
      (fun _ => rfl) (fun _ i _ => h.full i) l inside
    have size := congrArg List.length eq
    rw [length_word,length_word] at size
    have := Nat.two_pow_pos q
    exact ⟨_,leg,fun i => hit _ (act i),by rw [Nat.pow_succ];omega⟩

theorem Layout.backward {budget : Nat} (h : Layout S c J) (s : Triangle S)
    (leg : LegalPath v xs) (inside : Inside S (word v xs)) (pos : 0 < budget)
    (ok : Fits S budget (word v xs)) :
    ∃ ms, LegalPath (stack c v) ms ∧ (∀ i, Visits ms ((J i).castAdd j)) ∧
      (∀ i, Visits xs i → Visits ms (Fin.natAdd r i)) ∧
      ms.length + budget ≤ xs.length + 2^q * budget := by
  rcases ok with empty|⟨size,full⟩
  · have e := congrArg List.length empty
    rw [length_word,List.length_nil] at e
    obtain ⟨us,l,act,len⟩ := h.activate s
    have cost := Nat.mul_le_mul_right budget len
    rw [Nat.add_mul,Nat.one_mul] at cost
    have low := Nat.mul_le_mul_left us.length pos
    rw [Nat.mul_one] at low
    refine ⟨_,(path_stack v l).1,?_,?_,by rw [List.length_map]; omega⟩
    · intro i
      obtain ⟨m,hm,eq⟩ := act i
      exact ⟨_,List.mem_map.mpr ⟨m,hm,rfl⟩,congrArg (Fin.castAdd j) eq⟩
    intro i hit
    rw [List.length_eq_zero_iff.mp e] at hit
    simp [Visits] at hit
  obtain ⟨ms,l,letters,act,len⟩ := h.interleave s leg inside
  refine ⟨ms,l,?_,act,?_⟩
  · intro i
    apply Classical.byContradiction
    intro no
    have lock := locked ((J i).castAdd j) (Nat.le_of_lt (J i).isLt) _ ms l no
    rw [stack_left,letters] at lock
    exact full _ (h.resident i) lock
  rw [length_word] at size
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le size
  rw [e,Nat.mul_add]
  have low := Nat.mul_le_mul_right d (Nat.two_pow_pos q)
  rw [Nat.one_mul] at low
  omega

theorem Layout.replace {budget : Nat} (h : Layout S c J) (s : Triangle S)
    (leg : LegalPath v xs) (inside : Inside S (word v xs)) (pos : 0 < budget)
    (ok : Fits S budget (word v xs)) :
    ∃ b ms, LegalPath b ms ∧ run b ms = stack c (run v xs) ∧
      (∀ i, Visits ms ((J i).castAdd j)) ∧
      (∀ i, Visits xs i → Visits ms (Fin.natAdd r i)) ∧
      ms.length + budget ≤ xs.length + 2^q * budget := by
  obtain ⟨ys,rev⟩ := reverse_exact leg
  have fits : Fits S budget (word (run v xs) ys) := by
    rw [rev.letters]
    rcases ok with nil|⟨len,all⟩
    · exact .inl (by simp [nil])
    exact .inr ⟨by rwa [List.length_reverse],fun i hi off =>
      all i hi (by simpa using off.reverse)⟩
  obtain ⟨us,l,low,high,cost⟩ := h.backward s rev.back
    (by rw [rev.letters];exact fun _ no => (inside _ no).reverse) pos fits
  obtain ⟨ms,back⟩ := reverse_exact l
  exact ⟨_,ms,back.back,back.first,fun i => (back.seen _).mpr (low i),
    fun i v => (back.seen _).mpr (high i ((rev.seen _).mpr v)),
    by rwa [back.length,← rev.length]⟩


section Split
variable {m k : Nat} {F : Fin (q+k) → Fin (r+m)} {w : Board (r+m) p}
    {a : Move (r+m) p} {us : List (Move (r+m) p)} {d : Board (q+k) p}

/-- The join board on the low ranks is full on the common triangle.
The first high packet disk rules out a private rank on the triangle
below it, even if that rank never moves in the opening. -/
theorem Opening.layout (o : Opening S A d F w a us) (pos : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) :
    ∃ J : Fin q → Fin r, Layout S (lower (run w (a::us))) J ∧
      ∀ i : Fin r, Visits us (i.castAdd m) → ∃ b, J b = i := by
  have low (i : Fin q) : (F (i.castAdd k)).val < r :=
    Nat.lt_of_not_ge (fun ge => Nat.not_le_of_lt i.isLt ((cut _).mpr ge))
  let J : Fin q → Fin r := fun i => ⟨(F (i.castAdd k)).val,low i⟩
  have back (i) : (J i).castAdd m = F (i.castAdd k) := Fin.ext rfl
  have lift (i : Fin r) (eq : ∃ b, F b = i.castAdd m) : ∃ b, J b = i := by
    obtain ⟨b,h⟩ := eq
    have e : b.val < q := by
      apply Nat.lt_of_not_ge
      intro g
      have large := (cut b).mp g
      rw [h] at large
      exact Nat.not_le_of_lt i.isLt large
    let u : Fin q := ⟨b.val,e⟩
    have same : u.castAdd k = b := Fin.ext rfl
    have z := back u
    rw [same,h] at z
    have v := congrArg Fin.val z
    exact ⟨u,Fin.ext v⟩
  have hit (i : Fin r) (v : Visits us (i.castAdd m)) : ∃ b, J b = i := by
    obtain ⟨b,mem,e⟩ := v
    obtain ⟨t,eq⟩ := o.packet b mem
    exact lift i ⟨t,eq.trans e⟩
  refine ⟨J,⟨fun _ _ lt => o.ranks.order _ _ lt,?_,?_⟩,hit⟩
  · intro i
    change run w (a::us) ((J i).castAdd m) ∈ S
    rw [back]
    have live := o.resident (i.castAdd k)
    rw [← o.finish] at live
    exact live
  intro i mem
  by_cases moved : Visits us (i.castAdd m)
  · exact hit i moved
  let b : Fin (q+k) := ⟨q,by omega⟩
  have lt : i.castAdd m < F b := Nat.lt_of_lt_of_le i.isLt ((cut b).mp (Nat.le_refl _))
  have idle := run_stationary w (i.castAdd m) (a::us) (by
    intro x hx e
    rcases List.mem_cons.mp hx with rfl|v
    · exact Fin.ne_of_gt (Nat.lt_trans lt (o.larger _)) e
    exact moved ⟨_,v,e⟩)
  change run w (a::us) (i.castAdd m) ∈ S at mem
  rw [idle] at mem
  exact lift i (o.ranks.clean b _ lt mem)

theorem Opening.positive_saved (o : Opening S A d F w a us) (pos : 0 < k)
    (all : ∀ i, Visits us (F i)) : 0 < saved S (upper (r := q) d) A := by
  cases k with
  | zero => omega
  | succ k =>
    have ne : A ≠ upper (r := q) d (Fin.last k) := by
      rw [upper,show Fin.natAdd q (Fin.last k) = Fin.last (q+k) from Fin.ext rfl]
      exact o.last_away ((visits_cons ..).mpr (.inr (all _)))
    have res : Resident S (upper (r := q) d) := fun i => o.resident _
    have h := o.tri.saved_half o.origin (res _) ne (above (upper (r := q) d))
    rw [base_above] at h
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos k) h

end Split

end Hanoi.Replay.Switch
