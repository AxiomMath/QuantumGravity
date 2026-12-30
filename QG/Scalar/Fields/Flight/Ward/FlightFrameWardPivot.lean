import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointFamily
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointRotation
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocks

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ a b : ℝ}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem flight_frame_ward_pivot {D : StationLowDomain e χ τ a} (L : StationJointFamily D) :
    ∃ Ω : Set StationJointPoint, IsOpen Ω ∧ (((0,a),0),0,0) ∈ Ω ∧ Ω ⊆ L.Ω ∧
    ∃ A : ℝ × StationJointPoint → ℝ,
      (∀ t ∈ Icc 0 (1/6:ℝ), ∀ w ∈ Ω, ContDiffAt ℝ ∞ A (t,w) ∧ A (t,w) ≠ 0) ∧
      ∀ {z : Label} {b : ℝ} {θ : Param} (P : SeedDiamondRawInputs e z τ b)
        (hχ : Completion χ) (hz : Seed c χ θ z) (l : ℝ), 6 ≤ l →
        ∀ (y : Param × ℝ) (p : QuotientPoint), p ∈ (P.realize hχ hz).patch →
        (y,p) ∈ Ω →
        (∀ᶠ q in 𝓝 p, P.fields.k q = L.k (y,q) ∧ radialSliceDeriv P.fields.φ q = L.F (y,q) ∧
          angularSliceDeriv P.fields.φ q = L.U (y,q) ∧
          P.fields.V q = q.2 * (1+q.2^2*L.d₂ (y,q))) →
        (seedHighPolarM P l p).det = polarA c l ^ 4 * p.2^2 * A (l⁻¹,y,p) := by
  let speed (w : StationJointPoint) : ℝ := 1 + w.2.2^2 * L.d₂ w
  have hSpeed : ContDiffOn ℝ ∞ speed L.Ω :=
    contDiffOn_const.add ((contDiffOn_snd.snd.pow 2).mul L.speed)
  let center : StationJointPoint := (((0,a),0),0,0)
  let J : Set ℝ := Icc 0 (1/6 : ℝ)
  have hCenterSpeed : speed center = L.k center := by
    rw [L.normalized center]
    simp [speed, center]
  obtain ⟨V, hV, hAxis, A, _, _, hA, _, _, hDomain, hReadRotation⟩ :=
    stationJointRotation c L.opened L.metric L.radial L.clock hSpeed
  have hCore : J ×ˢ {center} ⊆ V := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    have hAtCenter : w = center := mem_singleton_iff.mp hw
    subst w
    exact hAxis t ht center L.origin rfl (L.units center L.origin).1 hCenterSpeed
  obtain ⟨S, Ω, _, hΩ, hJS, hCenter, hTube⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact J) isCompact_singleton hV hCore
  have hIn {t : ℝ} (ht : t ∈ J) {w : StationJointPoint} (hw : w ∈ Ω) : (t,w) ∈ V :=
    hTube ⟨hJS ht, hw⟩
  have hZero : (0 : ℝ) ∈ J := ⟨le_rfl, by norm_num⟩
  refine ⟨Ω, hΩ, hCenter (mem_singleton center), fun w hw => (hDomain _ (hIn hZero hw)).2.1,
    A, ?_, ?_⟩
  · intro t ht w hw
    have hMem := hIn ht hw
    exact ⟨hA.contDiffAt (hV.mem_nhds hMem), (hDomain _ hMem).2.2⟩
  · intro z b θ P hχ hz l hl y p hp hw hRead
    have hlPos : 0 < l := by linarith only [hl]
    have hlTwo : 2 < l := by linarith only [hl]
    have hlInv : l⁻¹ ∈ J := by
      refine ⟨inv_nonneg.mpr hlPos.le, ?_⟩
      simpa only [one_div] using (inv_le_inv₀ hlPos (by norm_num : (0 : ℝ) < 6)).mpr hl
    have hDet := (hReadRotation P hχ hz l hl y p hp (hIn hlInv hw) hRead).1
    let D₀ (q : QuotientPoint) := speed (y,q)
    have hValue : P.fields.V p = p.2 * D₀ p := hRead.self_of_nhds.2.2.2
    have hScale := (P.seedMaster_scaledMomentumColumns D₀ hlTwo hValue).1
    have hDiag : (seedMasterScaledDelta c l p).det = (polarA c l * p.2) * polarA c l := by
      simp [seedMasterScaledDelta, Fin.prod_univ_two]
    rw [hScale, Matrix.det_mul, Matrix.det_mul, hDiag, P.seedMaster_scaledM_det, hDet]
    ring

end QG.Scalar.Fields
