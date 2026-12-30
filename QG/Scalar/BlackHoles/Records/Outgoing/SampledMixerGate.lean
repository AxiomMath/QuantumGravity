import QG.Scalar.BlackHoles.Records.Outgoing.FieldGram
import QG.Scalar.BlackHoles.Records.Histories.Mixer
import QG.Scalar.BlackHoles.Records.Outgoing.CoordinateGates

/-! Realize every sampled mixer on the physical kit, including the work
and guide spectators. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven


variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private abbrev MixerBlock (t : Schedule F d R s₀) :=
  Option (Fin (s₀+1)) × Bool × PortOccupations t

private abbrev mixerDimension (b : MixerBlock t) : ℕ :=
  match b.1 with
  | none => 1
  | some s => D d R s.val

private abbrev MixerCoordinate (t : Schedule F d R s₀) :=
  Σ b : MixerBlock t, Fin (mixerDimension b)

private def mixerLevel (o : Option (Fin (s₀+1))) :
    Fin (match o with | none => 1 | some s => D d R s.val) → Option (LevelIndex d R s₀) :=
  match o with
  | none => fun _ => none
  | some s => fun i => some ⟨s,i⟩

private abbrev MixerSpectators (H : HousingTensor G) (P : PortBank T) :=
  H.modes.E × P.spectators.E × E.frame.body.E

private def mixerColumn (i : MixerCoordinate t) (a : MixerSpectators H P) :
    JointColumn H P :=
  ⟨mixerLevel i.1.1 i.2, i.1.2.1, i.1.2.2, a.1, a.2.1, a.2.2⟩

private def mixerTag (i : MixerCoordinate t) :
    Option (LevelIndex d R s₀) × Bool × PortOccupations t :=
  (mixerLevel i.1.1 i.2, i.1.2)

private def tagCoordinate :
    Option (LevelIndex d R s₀) × Bool × PortOccupations t → MixerCoordinate t
  | (none, a, n) => ⟨(none,a,n), 0⟩
  | (some ⟨s,i⟩, a, n) => ⟨(some s,a,n), i⟩

private theorem mixerTag_leftInverse :
    Function.LeftInverse (tagCoordinate (t := t)) mixerTag := by
  rintro ⟨⟨r,a,n⟩,i⟩
  cases r
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · rfl

private theorem mixerColumn_gram (i j : MixerCoordinate t) (a b : MixerSpectators H P) :
    ⟪(mixerColumn i a).vector, (mixerColumn j b).vector⟫_ℂ =
      if i = j then ⟪a.1,b.1⟫_ℂ * (⟪a.2.1,b.2.1⟫_ℂ * ⟪a.2.2,b.2.2⟫_ℂ) else 0 := by
  rw [jointColumn_inner]
  change (if mixerTag i = mixerTag j then _ else _) = _
  simp only [mixerTag_leftInverse.injective.eq_iff]
  rfl

private def sampledMixerUnitary (u : t.Port) (z : Draw t) :
    ∀ b : MixerBlock t, Matrix.unitaryGroup (Fin (mixerDimension b)) ℂ
  | (none, _, _) => (1 : Matrix.unitaryGroup (Fin 1) ℂ)
  | (some s, false, _) => (1 : Matrix.unitaryGroup (Fin (D d R s.val)) ℂ)
  | (some s, true, _) => ⟨mixer t u z s.val, mixer_unitary t u z s.val⟩

private abbrev sampledMixerMatrix (u : t.Port) (z : Draw t) (b : MixerBlock t) :
    Matrix (Fin (mixerDimension b)) (Fin (mixerDimension b)) ℂ :=
  (sampledMixerUnitary u z b).val

private theorem coordinateAction_identity (i : MixerCoordinate t)
    (a : MixerSpectators H P) (u : t.Port) (z : Draw t)
    (h : sampledMixerMatrix u z i.1 = 1) :
    coordinateAction (fun j s => (mixerColumn j s).vector) (sampledMixerMatrix u z) i a =
      (mixerColumn i a).vector := by
  simp only [coordinateAction, h, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private theorem mixerColumn_apply (a : JointColumn H P) (u : t.Port) (z : Draw t) :
    let j := tagCoordinate (a.level,a.armed,a.number)
    let s : MixerSpectators H P := (a.soft,a.rest,a.rotor)
    (mixerColumn j s).vector = a.vector ∧
      coordinateAction (fun k v => (mixerColumn k v).vector) (sampledMixerMatrix u z) j s =
        a.mixed u z := by
  rcases a with ⟨r,b,n,a,g,w⟩
  cases r with
  | none =>
    refine ⟨rfl, ?_⟩
    rw [coordinateAction_identity _ _ _ _ rfl]
    rfl
  | some r =>
    rcases r with ⟨s,i⟩
    cases b
    · refine ⟨rfl, ?_⟩
      rw [coordinateAction_identity _ _ _ _ rfl]
      rfl
    · exact ⟨rfl, rfl⟩

/-- Install the exact sampled mixer on the original kit for one port and
draw, with identity on the complement of the complete columns. -/
theorem sampledMixerGate_exists (H : HousingTensor G) (P : PortBank T)
    (u : t.Port) (z : Draw t) :
    ∃ U : Unitary E.kit.H E.kit.H,
      (∀ a : JointColumn H P, U a.vector = a.mixed u z) ∧
      ∀ w, (∀ a : JointColumn H P, ⟪a.vector,w⟫_ℂ = 0) → U w = w := by
  obtain ⟨U,hU,hfix⟩ := coordinateUnitary_exists
    (fun j a => (mixerColumn (H := H) (P := P) j a).vector)
    (fun _ a b => ⟪a.1,b.1⟫_ℂ * (⟪a.2.1,b.2.1⟫_ℂ * ⟪a.2.2,b.2.2⟫_ℂ))
    mixerColumn_gram (sampledMixerMatrix u z) (fun b => (sampledMixerUnitary u z b).property)
  refine ⟨U, ?_, fun w hw => hfix w (fun i a => hw (mixerColumn i a))⟩
  intro a
  obtain ⟨hs, ht⟩ := mixerColumn_apply a u z
  exact (congrArg U hs.symm).trans ((hU _ _).trans ht)

/-- The hardware can preselect a mixer for every local instruction word. -/
def sampledMixerPulse (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) :
    Pulse E.kit.H :=
  positivePulse (sampledMixerGate_exists H P u z).choose hab φ hφ

theorem sampledMixerPulse_applied (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (sampledMixerPulse H P u z hab φ hφ) (JointColumn.mixed u z) δ :=
  positivePulse_jointColumn_applied _ hab φ hφ hδ (sampledMixerGate_exists H P u z).choose_spec.1

def sampledMixerPulse_tracks (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (sampledMixerPulse H P u z hab φ hφ) (JointColumn.mixed u z) δ :=
  positivePulse_logTracks _ hab φ hφ hδ (sampledMixerGate_exists H P u z).choose_spec.1
    (sampledMixerGate_exists H P u z).choose_spec.2

/-- Select the mixer by the word at the single physical port. The constant
draw is used only to instantiate the finite synthesis. -/
def wordMixerPulse (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (word : QG.Canonical.AppliedControls.Word t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) :
    Pulse E.kit.H :=
  sampledMixerPulse H P u (fun _ => word) hab φ hφ

theorem mixed_localWord (u : t.Port) (z : Draw t) :
    JointColumn.mixed (H := H) (P := P) u (fun _ => z u) = JointColumn.mixed u z := by
  funext a
  have h (s : ℕ) : mixer t u (fun _ => z u) s = mixer t u z s := rfl
  unfold JointColumn.mixed
  split
  · rfl
  · simp only [h]

theorem wordMixerPulse_applied (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (wordMixerPulse H P u (z u) hab φ hφ) (JointColumn.mixed u z) δ := by
  rw [← mixed_localWord u z]
  exact sampledMixerPulse_applied H P u (fun _ => z u) hab φ hφ hδ

def wordMixerPulse_tracks (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (wordMixerPulse H P u (z u) hab φ hφ) (JointColumn.mixed u z) δ := by
  rw [← mixed_localWord u z]
  exact sampledMixerPulse_tracks H P u (fun _ => z u) hab φ hφ hδ

theorem wordMixerPulse_sameEnvelope (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z z' : QG.Canonical.AppliedControls.Word t) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) :
    sameEnvelope (wordMixerPulse H P u z hab φ hφ) (wordMixerPulse H P u z' hab φ hφ) :=
  positivePulse_sameEnvelope _ _ hab φ hφ

end QG.Scalar.Records
