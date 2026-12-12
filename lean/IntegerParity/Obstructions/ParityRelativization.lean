import Std

namespace ParityRel

structure Frame (W A : Type) where
  sat : W → A → Prop
  count : W → Nat

def Accepts (F : Frame W A) (S : A → Prop) (w : W) := ∀ a, S a → F.sat w a
def Valid (F : Frame W A) (S : A → Prop) := ∀ w, Accepts F S w → 0 < F.count w
def Hits (F : Frame W A) (S : A → Prop) :=
  ∀ w, F.count w = 0 → ∃ a, S a ∧ ¬ F.sat w a

theorem noRelativeProof (F : Frame W A) (S : A → Prop) (w : W)
    (hz : F.count w = 0) (h : Accepts F S w) : ¬ Valid F S := by
  intro proof
  have pos := proof w h
  omega

theorem valid_iff_hits (F : Frame W A) (S : A → Prop) : Valid F S ↔ Hits F S := by
  classical
  constructor
  · intro hv w h0
    apply Classical.byContradiction
    intro hn
    apply (fun ha => noRelativeProof F S w h0 ha hv)
    intro a ha
    apply Classical.byContradiction
    intro hna
    exact hn ⟨a, ha, hna⟩
  · intro hh w hgood
    apply Classical.byContradiction
    intro hn
    have hz : F.count w = 0 := by omega
    obtain ⟨a,ha,hna⟩ := hh w hz
    exact hna (hgood a ha)

def Minimal (F : Frame W A) (S : A → Prop) :=
  Hits F S ∧ ∀ T : A → Prop, (∀ a, T a → S a) → Hits F T → ∀ a, S a → T a

theorem minimal_iff_private (F : Frame W A) (S : A → Prop) :
    Minimal F S ↔ Hits F S ∧ ∀ a, S a → ∃ w, F.count w = 0 ∧ ¬ F.sat w a ∧
      (∀ b, S b → b ≠ a → F.sat w b) := by
  classical
  constructor
  · rintro ⟨hs,hm⟩
    refine ⟨hs, ?_⟩
    intro a ha
    let T : A → Prop := fun b => S b ∧ b ≠ a
    have nt : ¬ Hits F T := by
      intro ht
      exact (hm T (fun _ h => h.1) ht a ha).2 rfl
    have witness : ∃ w, F.count w = 0 ∧ Accepts F T w := by
      apply Classical.byContradiction
      intro h
      apply nt
      intro w hz
      apply Classical.byContradiction
      intro hn
      apply h
      refine ⟨w,hz,?_⟩
      intro b hb
      apply Classical.byContradiction
      intro hb'
      exact hn ⟨b,hb,hb'⟩
    obtain ⟨w,hz,hw⟩ := witness
    have hna : ¬ F.sat w a := by
      intro ok
      obtain ⟨b,hb,hbad⟩ := hs w hz
      by_cases he : b = a
      · exact hbad (he ▸ ok)
      · exact hbad (hw b ⟨hb,he⟩)
    exact ⟨w,hz,hna,fun b hb hne => hw b ⟨hb,hne⟩⟩
  · rintro ⟨hs,hpriv⟩
    refine ⟨hs, ?_⟩
    intro T sub hit a ha
    obtain ⟨w,hz,_,others⟩ := hpriv a ha
    obtain ⟨b,ht,hbad⟩ := hit w hz
    by_cases e : b = a
    · exact e ▸ ht
    · exact False.elim (hbad (others b (sub b ht) e))

noncomputable def privateWorld {F : Frame W A} {S : A → Prop}
    (h : Minimal F S) (a : A) (ha : S a) : W :=
  Classical.choose ((minimal_iff_private F S).mp h |>.2 a ha)

theorem privateWorld_spec {F : Frame W A} {S : A → Prop}
    (h : Minimal F S) (a : A) (ha : S a) :
    F.count (privateWorld h a ha) = 0 ∧ ¬ F.sat (privateWorld h a ha) a ∧
      ∀ b, S b → b ≠ a → F.sat (privateWorld h a ha) b :=
  Classical.choose_spec ((minimal_iff_private F S).mp h |>.2 a ha)

def ObsClass (f : W → Y) := Quot (fun x y => f x = f y)
def obs (f : W → Y) (w : W) : ObsClass f := Quot.mk _ w
theorem observed_no_certificate (f : W → Y) (good bad : W) (e : f good = f bad)
    (cert : ObsClass f → Prop) (hc : cert (obs f good))
    (r : W → Nat) (hz : r bad = 0) : ¬ (∀ w, cert (obs f w) → 0 < r w) := by
  intro sound
  have eqc : obs f good = obs f bad := Quot.sound e
  have badPos := sound bad (eqc ▸ hc)
  omega

def oriented : Bool → Nat × Nat
  | true => (2,0)
  | false => (0,2)

def orbitLin (xs : List (Int × Bool)) : Int :=
  (xs.map (fun z => ((oriented z.2).1 : Int) * z.1 + ((oriented z.2).2 : Int) * z.1)).sum
def realLin (xs : List (Int × Bool)) : Int := (xs.map (fun z => z.1 + z.1)).sum
def orientedPairs (xs : List (Int × Bool)) : Nat :=
  (xs.map (fun z => 2 * (oriented z.2).1 * (oriented z.2).2)).sum

theorem oriented_symm_zero (xs : List (Int × Bool)) :
    orbitLin xs = realLin xs ∧ orientedPairs xs = 0 := by
  induction xs with
  | nil => decide
  | cons z xs ih =>
    obtain ⟨s,b⟩ := z
    obtain ⟨e,h⟩ := ih
    cases b <;> simp_all [orbitLin,realLin,orientedPairs,oriented,Int.two_mul]

def tilt (xs : List (Int × Int × Bool)) : Int :=
  (xs.map fun (u,v,b) => if b then u-v else v-u).sum
def flip (xs : List (Int × Int × Bool)) := xs.map fun (u,v,b) => (u,v,!b)
theorem tilt_flip (xs : List (Int × Int × Bool)) : tilt (flip xs) = -tilt xs := by
  induction xs with
  | nil => decide
  | cons z xs ih =>
    obtain ⟨u,v,b⟩ := z
    cases b <;> simp [tilt,flip] at ih ⊢ <;> omega

theorem no_strict_one_sided (xs : List (Int × Int × Bool)) :
    ¬(0 < tilt xs ∧ 0 < tilt (flip xs)) ∧ ¬(tilt xs < 0 ∧ tilt (flip xs) < 0) := by
  rw [tilt_flip]; omega

inductive ModelTag where
  | truePrime | rnd | del01 | swap01 | sharp | beurlingL1
  deriving DecidableEq, Repr
inductive Test where
  | mass | binary | primeSupport | reflect | bv | twist | ck | finitePoly | reciprocity
  deriving DecidableEq, Repr

structure Panel (N : Nat) where
  theories : ModelTag → Test → Prop
  reps : ModelTag → Nat
def Panel.frame (m : Panel N) : Frame ModelTag Test := ⟨m.theories,m.reps⟩
theorem panel_barrier (m : Panel N) (S : Test → Prop) (w : ModelTag)
    (h0 : m.reps w = 0) (h : Accepts m.frame S w) : ¬ Valid m.frame S :=
  noRelativeProof _ _ _ h0 h

structure Mask where
  m : Bool
  b : Bool
  p : Bool
  r : Bool
  deriving DecidableEq, Repr
def miss (u v : Mask) : Bool :=
  (u.m && !v.m) || (u.b && !v.b) || (u.p && !v.p) || (u.r && !v.r)
def rows : List Mask := [⟨true,false,true,true⟩, ⟨false,true,true,false⟩,
                         ⟨true,true,false,false⟩, ⟨false,false,true,false⟩,
                         ⟨false,false,true,false⟩, ⟨false,false,true,false⟩]
def covers (u : Mask) := rows.all (miss u)
def sub (u v : Mask) : Bool :=
  (!u.m || v.m) && (!u.b || v.b) && (!u.p || v.p) && (!u.r || v.r)
def allMasks : List Mask := [false,true].flatMap fun m => [false,true].flatMap fun b =>
  [false,true].flatMap fun p => [false,true].map fun r => ⟨m,b,p,r⟩
def minCover (u : Mask) := covers u && allMasks.all (fun v => !(sub v u && v != u && covers v))
theorem finite_hits_exact (u : Mask) :
    covers u = (u.b && (u.r || (u.m && u.p))) := by
  rcases u with ⟨a,b,c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem finite_minimal_exact : allMasks.filter minCover =
    [⟨false,true,false,true⟩,⟨true,true,true,false⟩] := by decide

inductive Derives (F : Frame W A) (S : A → Prop) : (W → Prop) → Prop
  | premise (a : A) (ha : S a) : Derives F S (fun w => F.sat w a)
  | uniform (P : W → Prop) (h : ∀ w, P w) : Derives F S P
  | conj {P Q} : Derives F S P → Derives F S Q → Derives F S (fun w => P w ∧ Q w)
  | mp {P Q} : Derives F S (fun w => P w → Q w) → Derives F S P → Derives F S Q

theorem derives_sound (F : Frame W A) (S : A → Prop) {P : W → Prop}
    (d : Derives F S P) (w : W) (h : Accepts F S w) : P w := by
  induction d with
  | premise a ha => exact h a ha
  | uniform _ hp => exact hp w
  | conj _ _ ih jh => exact ⟨ih,jh⟩
  | mp _ _ ih jh => exact ih jh

theorem no_derivation (F : Frame W A) (S : A → Prop) (w : W)
    (z : F.count w = 0) (h : Accepts F S w) :
    ¬ Derives F S (fun x => 0 < F.count x) := by
  intro d
  exact noRelativeProof F S w z h (fun x hx => derives_sound F S d x hx)

theorem full_binary_orbit {u v : Nat} (hu : u ≤ 1) (hv : v ≤ 1) (h : u+v=2) :
    u*v = 1 := by
  have eu : u=1 := by omega
  have ev : v=1 := by omega
  simp [eu,ev]

def intReps (N : Nat) (w : Nat → Nat) : Nat :=
  ((List.range (N-1)).map (fun i => w (i+1) * w (N-(i+1)))).sum
structure Oracle (N : Nat) where
  weight : Nat → Nat
  accepts : Test → Prop
def oracleFrame (N : Nat) : Frame (Oracle N) Test :=
  ⟨fun w => w.accepts,fun w => intReps N w.weight⟩
theorem oracle_no_derivation (w : Oracle N) (S : Test → Prop)
    (hz : intReps N w.weight = 0) (hs : ∀ a, S a → w.accepts a) :
    ¬ Derives (oracleFrame N) S (fun u => intReps N u.weight > 0) :=
  no_derivation _ _ _ hz hs

def true16 (i : Nat) : Nat := if [2,3,5,7,11,13].contains i then 1 else 0
def rnd16 (i : Nat) : Nat :=
  if [3,5].contains i then 2 else if [2,7].contains i then 1 else 0
theorem n16_counts : intReps 16 true16 = 4 ∧ intReps 16 rnd16 = 0 := by decide
theorem n16_orbits : ((List.range 15).all (fun i =>
    rnd16 (i+1) + rnd16 (16-(i+1)) == true16 (i+1) + true16 (16-(i+1)))) = true := by decide

def leftMass (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def rightMass (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum
theorem dominated_sum_le (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, x.1 ≤ x.2) : leftMass xs ≤ rightMass xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp [leftMass,rightMass] at b ⊢
    omega
theorem dominated_equal_mass (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, x.1 ≤ x.2) (e : leftMass xs = rightMass xs) :
    ∀ y ∈ xs, y.1 = y.2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail : ∀ y ∈ xs, y.1 ≤ y.2 := fun y hy => h y (by simp [hy])
    have le := dominated_sum_le xs tail
    have split : x.1 + leftMass xs = x.2 + rightMass xs := by
      simpa [leftMass,rightMass] using e
    have he : x.1 = x.2 := by omega
    have te : leftMass xs = rightMass xs := by omega
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · exact hy ▸ he
    · exact ih tail te y hy

#print axioms dominated_sum_le
#print axioms dominated_equal_mass

#print axioms derives_sound
#print axioms no_derivation
#print axioms full_binary_orbit
#print axioms oracle_no_derivation
#print axioms n16_counts
#print axioms n16_orbits

#print axioms noRelativeProof
#print axioms valid_iff_hits
#print axioms minimal_iff_private
#print axioms privateWorld_spec
#print axioms observed_no_certificate
#print axioms oriented_symm_zero
#print axioms tilt_flip
#print axioms no_strict_one_sided
#print axioms panel_barrier
#print axioms finite_hits_exact
#print axioms finite_minimal_exact
end ParityRel
