import QG.Scalar.Fields.Peierls.WaitLabelBoundary
import QG.Scalar.Fields.Peierls.WaitRestoredScalarSpectrum

/-! The compact Green boundary pairing for a restored stationary tangent. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private longitudinal_trace from QG.Geometry.Hamiltonian.GaugePairing

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

private theorem candidateRayVelocity_flatGauges {c : Constants} {v : Amp} (hv : SmoothEnergy v)
    (b : Auxiliary 2) :
    let Z := candidateRayVelocity c v b
    (∀ x, (Z x).momentum.trace = 0) ∧
    (∀ j x, ∑ k, partialD (fun z => traceFree (Z z).metric j k) k x = 0) := by
  intro Z
  refine ⟨?_,?_⟩
  · intro x
    have h : (Z x).momentum = (Matrix.of fun i j => velocity v (tt i j) x / c.kappa) +
        longitudinalAt (realizeAux b).1.2 x := rfl
    rw [h, Matrix.trace_add, longitudinal_trace, add_zero]
    change (∑ i, velocity v (tt i i) x / c.kappa) = 0
    rw [← Finset.sum_div, (free_transverse hv).2.2.1 x, zero_div]
  · have hTrace (x : Space3) : (∑ i, (Z x).metric i i) = 3 * (realizeAux b).1.1 x := by
      simp only [Z, candidateRayVelocity, candidateRayMetricRate, Matrix.of_apply, kr, ite_true,
        mul_one, Energy.data, Finset.sum_add_distrib, ← Finset.mul_sum, position_tt_trace hv x,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, three_nsmul]
      ring
    have hEntry (j k : Axis) : (fun z => traceFree (Z z).metric j k) =
        fun z => c.kappa * position v (tt k j) z := by
      funext z
      rw [traceFree, Matrix.of_apply, hTrace]
      change (realizeAux b).1.1 z * kr j k + c.kappa * position v (tt j k) z -
        kr j k * (3 * (realizeAux b).1.1 z) / 3 = _
      rw [congrFun (Energy.tensor_fields_symm hv j k).1 z]
      ring
    intro j x
    simp_rw [hEntry, partialD_scale]
    rw [← Finset.mul_sum, (free_transverse hv).2.1 j x, mul_zero]

/-- When the restored slots are the stationary lift of a free amplitude,
the compact Green difference pairs with stationary label tests by the
free symplectic form. The same restoration determines the Fourier slots
and the infrared bounds used in this comparison. -/
theorem wait_causalDifference_stationaryLabelBoundary {c : Constants} {x : Realized c}
    (B : StationaryEnergy c) (e : Canonical.Background x) (hl : e.lift = B.lift)
    (hR : e.radius ≤ B.radius) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrC : WaitSpatialCarrier d i ret) (haC : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i)
    (H : let y := Canonical.segment e d i t
      let a := e.lift y
      let z := Energy.data y
      HamiltonianRateJetBounds (z.metric c (Energy.potentials a))
        (z.momentum c (Energy.potentials a)) (1 + a.2.1) a.2.2 z.pi (partialD z.phi))
    {w : Amp} (hw : AmpCore c w) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let y := Canonical.segment e d i t
    let Z (z : Space3) := boundaryLegendreDirection c g φ
      (Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)) (t,z)
    ∀ (hZ : CanonicalDirectionL2 Z) {a : Space3 → ℂ} {Y : Axis → Space3 → ℂ},
      canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum w) a →
      canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum w) Y →
      (∀ z, Z z = candidateRayVelocity c w (stationarySliceChartDirection B y w).2 z) →
      ∀ v, AmpCore c v →
        let A := candidateRayVelocity c v (stationarySliceChartDirection B y v).2
        let U (z : Space3) := boundaryLegendreDirection c g φ (ret - adv) (t,z)
        fullCanonicalForm A U = sourceSymplectic c (ampLp (toAmp c v)) (ampLp (toAmp c w)) := by
  intro g φ y Z hZ a Y hQ hP hSlots
  have hM : MatSmooth 1 (fun z => (Z z).metric) := fun j k =>
    ((wait_causalDifferenceRestored_spatialJets e hd hi hr ha hrC haC hu ht H).1 j k).smooth 1
  have hZ₀ (b : Component) : MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hZ k b) 2 volume := by
    rcases b with ⟨j,k⟩ | ⟨⟩
    · obtain ⟨_,hInv,_⟩ := wait_restoredMomentumSpectrum e hd hi hr ha hrC haC hu ht H j k
      exact hInv
    · obtain ⟨_,hInv,_⟩ := wait_restoredScalarMomentumSpectrum e hd hi hr ha hrC haC hu ht H
      exact hInv
  have hGauge : (∀ z, (Z z).momentum.trace = 0) ∧
      (∀ j z, ∑ k, partialD (fun q => traceFree (Z q).metric j k) k z = 0) := by
    rw [funext hSlots]
    exact candidateRayVelocity_flatGauges hw.1 _
  exact wait_causalDifference_labelBoundary B e hl hR hd hi hr ha hrC haC hu ht H hw hZ hZ₀
    hM hGauge.1 hGauge.2 hQ hP

end QG.Scalar.Fields
