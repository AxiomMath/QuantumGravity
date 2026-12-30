import QG.Scalar.Integration.Propagation.RegisteredHardPreparations
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice

/-! Whole reference factors for the preselection of both ends of the
radial product. Include all particle calibrations with the prescribed
common data, both signs of every label, and the whole wait interval. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Fields Scattering Scattering.AnnularFrame Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- The same finite Fourier seminorm serves every layer. -/
def labelOrder (c : Constants) : ℕ := (compactReferenceLabels c).choose

def labels (c : Constants) (B : ℝ≥0) : Set Label :=
  {z | ∀ j, Approximation.envelope (labelOrder c) (labelOrder c)
    (continuationFourierSlot j z) ≤ (B : ℝ) + 1}

def amplitudes (c : Constants) (B : ℝ≥0) : Set screenSpace :=
  closure (labelVector c '' labels c B)

theorem amplitudes_compact (c : Constants) (B : ℝ≥0) : IsCompact (amplitudes c B) :=
  (compactReferenceLabels c).choose_spec (labels c B) ((B : ℝ) + 1)
    (by positivity) fun _ h => h

/-- Conjugating back to the cut makes this the raw Weyl even when
the packets are already equipped with the chosen comparison. -/
def rawWeyl (w : Field x) (f : screenSpace) : Unitary x.H x.H :=
  (x.J.trans (completedCutWeyl w f)).trans x.J.symm

theorem rawWeyl_label (w : Field x) (z : Label) :
    rawWeyl w (labelVector c z) = x.θ.boundary.cut.W z := by
  ext v
  change x.J.symm (completedCutWeyl w (labelVector c z) (x.J v)) = _
  rw [completedCutWeyl_on_amplitude w (amplitude_valid c.quantum z) _ rfl,
    w.extend, Realized.kick, x.Q.fields, x.J.symm_apply_apply]
  rw [show x.θ.identify.field.symm (x.J v) = v from x.J.symm_apply_apply _]

def weyls (w : Field x) (B : ℝ≥0) : Set (Unitary x.H x.H) :=
  rawWeyl w '' (amplitudes c B ∪ Neg.neg '' amplitudes c B)

theorem weyls_precompact (w : Field x) (B : ℝ≥0) :
    PrecompactUnitaryFamily (weyls w B) := by
  intro v
  have h := (cutWeylFamily_precompact w (amplitudes_compact c B) (x.J v)).image
    x.J.symm.isometry.uniformContinuous
  refine h.subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨_, ⟨completedCutWeyl w f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩

theorem mem_weyls (w : Field x) {B : ℝ≥0} {z : Label} (hz : z ∈ labels c B) :
    x.θ.boundary.cut.W z ∈ weyls w B ∧ x.θ.boundary.cut.W (-z) ∈ weyls w B :=
  ⟨⟨_, Or.inl (subset_closure ⟨z, hz, rfl⟩), rawWeyl_label w z⟩,
    ⟨_, Or.inr ⟨_, subset_closure ⟨z, hz, rfl⟩, (map_neg (labelVector c) z).symm⟩,
      rawWeyl_label w (-z)⟩⟩

/-- Dilation and its inverse on an enlarged interval containing the
lengths for this layer and its two neighbours. -/
def scales (i : ℕ) : Set ℝ :=
  Icc ((2 : ℝ) ^ (2 * (i+3)))⁻¹ ((2 : ℝ) ^ (2 * (i+3)))

theorem dilations_precompact (x : Realized c) (i : ℕ) :
    PrecompactUnitaryFamily (x.F.scaling '' scales i) :=
  physicalLayerScalingFamily_precompact x isCompact_Icc
    (fun _ h => lt_of_lt_of_le (by positivity) h.1)

variable {W : Windows} {start σ : ℝ} {first : ℕ} {T : Table c}

/-- Keep all later threshold choices with the same first power,
carrier, cutoff, table, high threshold and fast threshold. -/
def continuations (W : Windows) (start σ : ℝ) (first : ℕ) (T : Table c) :=
  {a : Σ Y : Windows, Calibration c Y start σ first T //
    a.1.high = W.high ∧ a.1.fastStart = W.fastStart ∧
    ∀ r ≥ (2 : ℝ)^first, (a.1.stage r : ℝ) ≤ 1 + Real.log (1+r)}

def particles (W : Windows) (start σ : ℝ) (first : ℕ) (T : Table c) :
    Set (Unitary completedHilbert completedHilbert) :=
  range (fun a : continuations W start σ first T => a.val.2.particle.map) ∪
    range (fun a : continuations W start σ first T => a.val.2.particle.map.symm)

theorem particles_precompact (W : Windows) (start σ : ℝ) (first : ℕ) (T : Table c) :
    PrecompactUnitaryFamily (particles W start σ first T) :=
  Calibration.precompact (fun a : continuations W start σ first T => a.val.1)
    (fun a => a.val.2) (fun a b => a.property.1.trans b.property.1.symm)
    (fun a b => a.property.2.1.trans b.property.2.1.symm) (fun a => a.property.2.2)

theorem mem_particles (A : Calibration c W start σ first T)
    (hs : ∀ r ≥ (2 : ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) :
    A.particle.map ∈ particles W start σ first T ∧
      A.particle.map.symm ∈ particles W start σ first T := by
  let a : continuations W start σ first T := ⟨⟨W, A⟩, rfl, rfl, hs⟩
  exact ⟨Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩⟩

end QG.Scalar.Integration.RegisteredContinuation
