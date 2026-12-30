import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalDirect
import QG.Scalar.Measurements.Stations.Variation.StationVaryTransport
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! Orthogonal covariance of the tangent and the relative return at registered seeds. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (boundedReal_congr)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private rotate_amplitude rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

private theorem rotate_inverse_tangent (M : Tangent) (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (hDirect : ∀ {f : Amp}, Amplitude f →
      M.direct (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (M.direct f))
    {f : Amp} (hf : Amplitude f) :
    M.inverse (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (M.inverse f) := by
  have hInput := rotate_amplitude U (mapValid M.continuous.2 hf)
  have hRot := rotate_amplitude U hf
  have hImage := (hDirect (mapValid M.continuous.2 hf)).trans (rotate_ae U (M.onto f hf).1)
  exact (boundedReal_congr M.continuous.2 (mapValid M.continuous.1 hInput) hRot hImage).symm.trans
    (M.onto _ hInput).2

theorem StationProbeBox.rotations
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ cap : ℝ} {p : Param}
    {B : SeedBox e hχ b τ p} (A : StationProbeBox B cap)
    {S : History → Tangent} (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hs : cap ≤ min e.small (e.time/τ))
    (θ : Param) (hθ : θ ∈ closedBall p B.r) (φ : Param) (hφ : φ ∈ closedBall p B.r)
    (t : ℝ) (ht : |t| ≤ τ) (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Amp} (hf : Amplitude f) :
    let M := S [(B.z θ,t)]
    let R := stationVaryReturn S (B.z θ) (B.z φ) t
    M.direct (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (M.direct f) ∧
    M.inverse (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (M.inverse f) ∧
    R (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (R f) := by
  let d := min e.small (e.time / τ)
  have hd : d ∈ Ioc 0 e.small :=
    ⟨lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ), min_le_left _ _⟩
  have ht' : |t| ≤ e.time / d := by
    apply (le_div_iff₀ hd.1).mpr
    refine (mul_le_mul_of_nonneg_right ht hd.1.le).trans ?_
    rw [mul_comm τ d]
    exact (le_div_iff₀ hτ).mp (min_le_right _ _)
  have hDirect (u : Param) (hu : u ∈ closedBall p B.r) {g : Amp} (hg : Amplitude g) :
      (S [(B.z u,t)]).direct (QG.Scalar.Laboratory.facePastRotateAmp U g) =ᵐ[volume]
        QG.Scalar.Laboratory.facePastRotateAmp U ((S [(B.z u,t)]).direct g) := by
    obtain ⟨_, hz, _⟩ := B.raw u (B.covers hu)
    exact stationSpherical_direct hS hχ hz hd ((A.size u hu).trans_le hs) ht' U hg
  let M := S [(B.z θ,t)]
  let N := S [(B.z φ,t)]
  have hInverse := rotate_inverse_tangent M U (hDirect θ hθ) hf
  refine ⟨hDirect θ hθ hf, hInverse, ?_⟩
  change N.inverse (M.direct (QG.Scalar.Laboratory.facePastRotateAmp U f)) =ᵐ[volume]
    QG.Scalar.Laboratory.facePastRotateAmp U (N.inverse (M.direct f))
  have hMf := mapValid M.continuous.1 hf
  exact (boundedReal_congr N.continuous.2 (mapValid M.continuous.1 (rotate_amplitude U hf))
    (rotate_amplitude U hMf) (hDirect θ hθ hf)).trans
    (rotate_inverse_tangent N U (hDirect φ hφ) hMf)

end QG.Scalar.Measurements.Stations
