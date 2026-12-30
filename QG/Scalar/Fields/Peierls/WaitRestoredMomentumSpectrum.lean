import QG.Scalar.Fields.Peierls.WaitGaugeRestoredJets
import QG.Scalar.Fields.Peierls.WaitMomentumInfrared
import QG.Scalar.Fields.Peierls.WaitMomentumRemainder

/-! Infrared Fourier integrability of the full restored tensor momentum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

/-- The full inverse angular frequency bound and its half-order consequence
for the actual Lebesgue Fourier spectrum of a real momentum entry. -/
theorem MomentumFlux.fourier_memLp_invSqrtNorm {f : Function3} (hf : MemLp f 2 volume)
    (h : MomentumFlux f) :
    MemLp (fun k => (Real.sqrt ‖k‖)⁻¹ • angularFourierL2 (hf.toLp f) k) 2 volume := by
  let P := angularFourierL2 (hf.toLp f)
  have hP : MemLp (⇑P) 2 volume := Lp.memLp P
  have hI : MemLp (fun k => ‖k‖⁻¹ • P k) 2 volume := h.fourier_memLp_invNorm hf
  apply (hP.norm.add hI.norm).mono'
    ((Real.continuous_sqrt.comp continuous_norm).measurable.inv.aestronglyMeasurable.smul
      hP.aestronglyMeasurable)
  filter_upwards with k
  change ‖(Real.sqrt ‖k‖)⁻¹ • P k‖ ≤ ‖P k‖ + ‖‖k‖⁻¹ • P k‖
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt ‖k‖)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹)]
  have hS : (Real.sqrt ‖k‖)⁻¹ ≤ 1 + ‖k‖⁻¹ := by
    rw [← Real.sqrt_inv]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (‖k‖ : ℝ)⁻¹),
      sq_nonneg (Real.sqrt ((‖k‖ : ℝ)⁻¹) - 1 / 2)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hS (norm_nonneg (P k))

set_option maxHeartbeats 1800000 in
/-- The compact causal momentum and the restoring generator combine in
one angular spectrum with both inverse-frequency bounds. -/
theorem wait_restoredMomentumSpectrum {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrCarry : WaitSpatialCarrier d i ret) (haCarry : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i) :
    let y := Canonical.segment e d i t
    let a := e.lift y
    let z := Canonical.Energy.data y
    let p := Canonical.Energy.potentials a
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) (1 + a.2.1) a.2.2 z.pi
      (partialD z.phi) →
    ∀ j k, let f (r : Space3) := (boundaryLegendreDirection c g φ W (t,r)).momentum j k
      ∃ hf : MemLp f 2 volume,
        MemLp (fun ξ => ‖ξ‖⁻¹ • angularFourierL2 (hf.toLp f) ξ) 2 volume ∧
        MemLp (fun ξ => (Real.sqrt ‖ξ‖)⁻¹ • angularFourierL2 (hf.toLp f) ξ) 2 volume := by
  intro y a z p g φ W hBounds j k f
  let U := fun r => boundaryLegendreDirection c g φ (ret - adv) (t,r)
  let b : Auxiliary 2 := (0,u t)
  let G := generator c z p (realizeAux b).2.1 (realizeAux b).2.2
  have hOrbit : ContDiff ℝ ∞ (fun r : Space3 => auxShift r b) :=
    waitGauge_multiplierOrbit_slice hu ht
  have hG := gaugeRateJetBounds_of_translation hBounds hOrbit
  have hGm : MomentumFlux (fun r => (G r).momentum j k) :=
    gaugeGenerator_momentum_flux hG
      (fun l => (spatialJets_realizeAux_of_translation hOrbit (true,none)).2 l 1) j k
  obtain ⟨_,hUp,_,_,K,hK,h₀⟩ :=
    wait_causalDifferenceLegendre_compact e hd hi hr ha hrCarry haCarry ht
  have hpart : HasCompactSupport (fun r => (U r).momentum j k) :=
    HasCompactSupport.intro hK fun r hrK =>
      congrArg (fun q : Direction => q.momentum j k) (h₀ r hrK)
  have hUm : MomentumFlux (fun r => (U r).momentum j k) :=
    .of_integrable ((hUp j k).continuous.integrable_of_hasCompactSupport hpart)
  have hEq : f = fun r => (U r).momentum j k + (G r).momentum j k :=
    funext fun r => congrArg (fun q : Direction => q.momentum j k)
      (wait_restoredLegendreDirection_eq_add_generator e hd hi hr ha hu ht r)
  have hFlux : MomentumFlux f := hEq.symm ▸ hUm.add hGm
  have hf : MemLp f 2 volume :=
    ((wait_causalDifferenceRestored_spatialJets e hd hi hr ha hrCarry haCarry hu ht hBounds).2.1 j k).value
  exact ⟨hf,hFlux.fourier_memLp_invNorm hf,hFlux.fourier_memLp_invSqrtNorm hf⟩

end QG.Scalar.Fields
