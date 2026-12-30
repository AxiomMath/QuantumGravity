import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal

/-! Continuous differentiability of the conformal polar connection at positive radius. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMaster_angular_smooth from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterFormal

set_option autoImplicit false

/-- The original connection and the outgoing rate are continuously
differentiable wherever the chart has positive radius. -/
theorem StationProbeChart.polarConnectionRegular {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {d t : ℝ}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 < a) {p : QuotientPoint} (ht : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hr : 0 < p.2) :
    ContDiffAt ℝ 1 (stationPolarConnection P Q a) p := by
  obtain ⟨hQ, hPatch, _⟩ := h.nullRates ht hd hr
  have hPQ : Q p ∈ P.U ×ˢ P.S := ⟨hPatch.1, hPatch.2.1⟩
  have hM := isUnit_iff_ne_zero.mpr (P.seedMaster_det_pos hχ hz ha (p := Q p) hPatch).ne'
  have hO : ContDiffAt ℝ 2 (seedMasterO P a) (Q p) :=
    (P.seedMaster_inverse_contDiffAt a hPQ hM 2).2.2
  have hU := seedMaster_angular_smooth hO
  have hR := radialSliceDeriv_contDiffAt (m := 1) hO
  have hD : ContDiffAt ℝ 1 (monopoleD P) (Q p) :=
    ((P.fields.smooth.2.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hPQ)).of_le
      (by simp)).div contDiffAt_snd hPatch.2.2.ne'
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hOT : ContDiffAt ℝ 1 (fun q => (seedMasterO P a q)ᵀ) (Q p) :=
    tr.contDiff.contDiffAt.comp (Q p) (hO.of_le (by norm_num))
  have hB : ContDiffAt ℝ 1 (seedMasterPolarConnection P a) (Q p) :=
    hOT.mul (hU.sub ((hD.div_const 2).smul hR))
  have hDQ : ContDiffAt ℝ 1 (fun q => fderiv ℝ Q q (1,1)) p :=
    (hQ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hRho : ContDiffAt ℝ 1 (stationPolarRho Q) p :=
    hDQ.fst.neg.div_const 2
  exact hRho.smul (hB.comp p (hQ.of_le (by norm_num)))

end QG.Scalar.Measurements.Stations
