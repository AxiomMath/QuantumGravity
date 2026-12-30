import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal

/-! Translation of the polar connection at a common chart point. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false

theorem stationShiftSlices {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : QuotientPoint → F} {a : QuotientPoint} {s : ℝ}
    (h : f =ᶠ[𝓝 a] fun q => g (q.1+s,q.2)) :
    radialSliceDeriv f a = radialSliceDeriv g (a.1+s,a.2) ∧
      angularSliceDeriv f a = angularSliceDeriv g (a.1+s,a.2) := by
  have hr : Tendsto (fun r : ℝ => (a.1,r)) (𝓝 a.2) (𝓝 a) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hu : Tendsto (fun u : ℝ => (u,a.2)) (𝓝 a.1) (𝓝 a) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ⟨(h.comp_tendsto hr).deriv_eq,
    (h.comp_tendsto hu).deriv_eq.trans (deriv_comp_add_const (fun u : ℝ => g (u,a.2)) s a.1)⟩

theorem stationShiftConnection {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b t : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (E : SeedDiamondRawInputs e z τ t) {Q U : QuotientPoint → QuotientPoint}
    {p : QuotientPoint} {s : ℝ} (hQ : ∀ q, U q = ((Q q).1+s,(Q q).2))
    (hk : P.fields.k =ᶠ[𝓝 (Q p)] fun p => E.fields.k (p.1+s,p.2))
    (hv : P.fields.V =ᶠ[𝓝 (Q p)] fun p => E.fields.V (p.1+s,p.2))
    (hφ : P.fields.φ =ᶠ[𝓝 (Q p)] fun p => E.fields.φ (p.1+s,p.2))
    (l : ℝ) :
    stationPolarConnection P Q l p = stationPolarConnection E U l p := by
  have hU : U = fun q => Q q + (s,0) := by
    funext q
    rw [hQ q]
    ext <;> simp
  have hRho : stationPolarRho Q p = stationPolarRho U p := by
    simp only [stationPolarRho, hU, fderiv_add_const]
  have hO : seedMasterO P l =ᶠ[𝓝 (Q p)] fun q => seedMasterO E l (q.1+s,q.2) := by
    filter_upwards [hk, hv, hφ.eventually_nhds] with q hk' hv' hφ'
    obtain ⟨hφr, hφu⟩ := stationShiftSlices hφ'
    simp only [seedMasterO, seedHighPolarM, seedHighPolarB, seedHighPolarX, seedHighPolarY,
      seedHighPolarW, monopoleG, hk', hv', hφr, hφu]
  obtain ⟨hOr, hOu⟩ := stationShiftSlices hO
  have hSpeed : monopoleD P (Q p) = monopoleD E ((Q p).1+s,(Q p).2) := by
    simp only [monopoleD, hv.eq_of_nhds]
  rw [stationPolarConnection, stationPolarConnection, hRho, hQ p]
  simp only [seedMasterPolarConnection, hO.eq_of_nhds, hOr, hOu, hSpeed]

end QG.Scalar.Measurements.Stations
