import QG.Canonical.Faces
import QG.Boson.AmpSpace
import QG.Boson.Labels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The localized master Cauchy pairing on the original Ward source and the
transport of both quadratures to the original at-mark generators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null

/-- The two dimensionless equatorial master entries. In coupled modes the
momentum is the canonical entry, including the connection term. -/
abbrev FaceMasterCauchy := Profile × Profile

/-- The equatorial current in conformal radius. Both physical master entries
are included, and the sum uses the original real modes. -/
def faceMasterCauchySigma (B : ℝ) (y z : FaceMasterCauchy) : ℝ :=
  ∑' j : ModeIndex, ∫ r in Ioo 0 B,
    (y.1 j r * z.2 j r - y.2 j r * z.1 j r)

/-- Apply the same radial cutoff to both entries. -/
def faceMasterCauchyCut (χ : ℝ → ℝ) (y : FaceMasterCauchy) : FaceMasterCauchy :=
  (fun j r => χ r * y.1 j r, fun j r => χ r * y.2 j r)

/-- The local current puts the cutoff on either entry with exactly the same sign. -/
theorem faceMasterCauchySigma_cut (B : ℝ) (χ : ℝ → ℝ) (y z : FaceMasterCauchy) :
    faceMasterCauchySigma B (faceMasterCauchyCut χ y) z =
      faceMasterCauchySigma B y (faceMasterCauchyCut χ z) := by
  apply tsum_congr
  intro j
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp [faceMasterCauchyCut]; ring

/-- A cutoff equal to one on the original compact label's two supports does
not alter the master pairing. -/
theorem faceMasterCauchySigma_cut_left (B : ℝ) (χ : ℝ → ℝ) (y z : FaceMasterCauchy)
    (hχ : ∀ j r, z.1 j r ≠ 0 ∨ z.2 j r ≠ 0 → χ r = 1) :
    faceMasterCauchySigma B (faceMasterCauchyCut χ y) z = faceMasterCauchySigma B y z := by
  rw [faceMasterCauchySigma_cut]
  congr 1
  apply Prod.ext <;> funext j r
  · by_cases h : z.1 j r = 0
    · simp [faceMasterCauchyCut, h]
    · simp [faceMasterCauchyCut, hχ j r (Or.inl h)]
  · by_cases h : z.2 j r = 0
    · simp [faceMasterCauchyCut, h]
    · simp [faceMasterCauchyCut, hχ j r (Or.inr h)]

/-- A single smooth cutoff is one through a neighbourhood of the closed
interior ball and has support strictly in the larger radial patch. -/
theorem faceMasterCutoff_exists {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ χ : ContDiffBump (0 : ℝ), (∀ r ∈ Icc 0 rIn, χ r = 1) ∧
      tsupport χ ⊆ Metric.ball 0 rOut := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨(2 * rIn + rOut) / 3, (rIn + 2 * rOut) / 3, by linarith, by linarith⟩
  refine ⟨χ, ?_, ?_⟩
  · intro r hr
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans (by dsimp [χ]; linarith)
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show χ.rOut < rOut by dsimp [χ]; linarith)

section Ward

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- The differentiated physical metric and scalar lift in the original
Ward inverse's `initialDual`, with its original background and direction. -/
def faceWardVariation (_D : Diamond e b z) (v : Label) : Source :=
  let y := fun a : ℝ => e.flow (energyData c (z + a • v))
  (fun p => deriv (fun a => metricPath c e.lift (y a) p) 0,
    fun p => deriv (fun a => scalarPath (y a) p) 0)

/-- The amplitude of the actual `atMark` generator before the represented
Weyl unitary. Apply this same transformation separately to each probe. -/
def faceWardMarkedAmp (S : History → Tangent) (L t : ℝ) (a : Amp) : Amp :=
  dilate L ((S [(z,t)]).direct a)

/-- The defining skew duality of a complete Ward source, at its original
mark and with the same dilation on both incident amplitudes. -/
theorem faceWard_sourcePair_atMark (V : Inverse H D positive C) (S : History → Tangent)
    {L : ℝ} (hL : 0 < L) (t : ℝ) (J : Source) (hJ : completeIn D J) (v : Label) :
    sourcePair D.g J (faceWardVariation D v) = 2 * c.hbar *
      (pairAmp (faceWardMarkedAmp (z := z) S L t (amplitude c.hbar v))
        (faceWardMarkedAmp (z := z) S L t (V.f (V.read J)))).im := by
  have htr := V.trace J hJ
  have hf := (V.norm (V.read J) htr.1.1).1
  change sourcePair D.g J (faceWardVariation D v) = _
  rw [faceWardMarkedAmp, faceWardMarkedAmp, dilate_pair hL,
    (S [(z,t)]).symplectic _ _ (amplitude_valid c.quantum v) hf]
  exact htr.2.2 v

/-- Convert the uncut source-to-master Green rule for the same variation and
Ward master data into the localized identity, in dimensionless units. -/
theorem faceWard_localizedGreen (V : Inverse H D positive C)
    (J : Source) (hJ : completeIn D J) (v : Label) {u : Amp}
    (hu : amplitude c.hbar v =ᵐ[volume] u)
    (B : ℝ) (χ : ℝ → ℝ) (probe label : FaceMasterCauchy)
    (hχ : ∀ j r, label.1 j r ≠ 0 ∨ label.2 j r ≠ 0 → χ r = 1)
    (hGreen : sourcePair D.g J (faceWardVariation D v) =
      c.hbar * faceMasterCauchySigma B probe label) :
    2 * (pairAmp u (V.f (V.read J))).im =
      faceMasterCauchySigma B (faceMasterCauchyCut χ probe) label := by
  have hinitial : sourcePair D.g J (faceWardVariation D v) =
      2 * c.hbar * (pairAmp (amplitude c.hbar v) (V.f (V.read J))).im :=
    (V.trace J hJ).2.2 v
  rw [realFrame_pair_congr hu EventuallyEq.rfl] at hinitial
  rw [faceMasterCauchySigma_cut_left B χ probe label hχ]
  apply mul_left_cancel₀ c.quantum.ne'
  rw [← hGreen, hinitial]
  ring

/-- The two original Ward variations recover the two real coordinates of the
same complex Green row. The second direction is rotated in incident coordinates. -/
theorem faceWard_localizedGreen_quadratures (V : Inverse H D positive C)
    (J : Source) (hJ : completeIn D J) (v vI : Label) {u : Amp}
    (hu : amplitude c.hbar v =ᵐ[volume] u)
    (huI : amplitude c.hbar vI =ᵐ[volume] Complex.I • u)
    (B : ℝ) (χ : ℝ → ℝ) (probe probeI label : FaceMasterCauchy)
    (hχ : ∀ j r, label.1 j r ≠ 0 ∨ label.2 j r ≠ 0 → χ r = 1)
    (hGreen : sourcePair D.g J (faceWardVariation D v) =
      c.hbar * faceMasterCauchySigma B probe label)
    (hGreenI : sourcePair D.g J (faceWardVariation D vI) =
      c.hbar * faceMasterCauchySigma B probeI label) :
    2 * (pairAmp u (V.f (V.read J))).im = faceMasterCauchySigma B (faceMasterCauchyCut χ probe) label ∧
      -2 * (pairAmp u (V.f (V.read J))).re = faceMasterCauchySigma B (faceMasterCauchyCut χ probeI) label := by
  refine ⟨faceWard_localizedGreen V J hJ v hu B χ probe label hχ hGreen, ?_⟩
  have hi := faceWard_localizedGreen V J hJ vI huI B χ probeI label hχ hGreenI
  rw [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im] at hi
  linarith

/-- Use the two Green representatives actually carried by `Inverse.trace`.
The remaining geometric input identifies the uncut signed current and the
interior support of their advanced-minus-retarded master entries. -/
theorem faceWard_localizedGreen_on_trace (V : Inverse H D positive C)
    (J : Source) (hJ : completeIn D J) (v vI : Label) {u : Amp}
    (hu : amplitude c.hbar v =ᵐ[volume] u)
    (huI : amplitude c.hbar vI =ᵐ[volume] Complex.I • u)
    (Z : Source → FaceMasterCauchy) (B rIn rOut : ℝ)
    (hIn : 0 < rIn) (hOut : rIn < rOut)
    (hGeometry : ∀ R A, Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
      QG.Canonical.Null.NullData D H positive (A-R) (V.read J) →
      (∀ j r, (Z (A-R)).1 j r ≠ 0 ∨ (Z (A-R)).2 j r ≠ 0 → r ∈ Icc 0 rIn) ∧
      (∀ v', sourcePair D.g J (faceWardVariation D v') =
        c.hbar * faceMasterCauchySigma B (Z (faceWardVariation D v')) (Z (A-R)))) :
    ∃ (R A : Source) (χ : ContDiffBump (0 : ℝ)),
      Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
      QG.Canonical.Null.NullData D H positive (A-R) (V.read J) ∧
      (∀ r ∈ Icc 0 rIn, χ r = 1) ∧ tsupport χ ⊆ Metric.ball 0 rOut ∧
      2 * (pairAmp u (V.f (V.read J))).im =
        faceMasterCauchySigma B (faceMasterCauchyCut χ (Z (faceWardVariation D v))) (Z (A-R)) ∧
      -2 * (pairAmp u (V.f (V.read J))).re =
        faceMasterCauchySigma B (faceMasterCauchyCut χ (Z (faceWardVariation D vI))) (Z (A-R)) := by
  obtain ⟨R, A, hR, hA, hData, _⟩ := (V.trace J hJ).2.1
  obtain ⟨χ, hone, hsupport⟩ := faceMasterCutoff_exists hIn hOut
  obtain ⟨hLabel, hGreen⟩ := hGeometry R A hR hA hData
  exact ⟨R, A, χ, hR, hA, hData, hone, hsupport,
    faceWard_localizedGreen_quadratures V J hJ v vI hu huI B χ _ _ _
      (fun j r hr => hone r (hLabel j r hr)) (hGreen v) (hGreen vI)⟩

end Ward

end QG.Scalar.Laboratory
