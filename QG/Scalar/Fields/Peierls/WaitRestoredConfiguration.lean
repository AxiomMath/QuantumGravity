import QG.Scalar.Fields.Peierls.WaitCanonicalAmplitude
import QG.Scalar.Fields.Peierls.WaitAngularFourierInverse
import QG.Scalar.Fields.Peierls.WaitRestoredDecomposition

/-! Strong configuration and scalar slots from the Fourier reconstruction. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry (traceFree)
open private configurationTrace configurationTrace_jets configurationTraceFree_jets
  from QG.Scalar.Fields.Peierls.WaitGaugeConfigFourier
open private positionSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
open private positionWeightedMoments velocityWeightedMoments moment_zero from QG.Scalar.Geometry.Dirichlet.Fourier
open private exists_conformalRate from QG.Scalar.Geometry.Dirichlet.TensorRateCandidates

theorem boundaryPositionSpectrum_integrable {v : Amp} (hv : SmoothEnergy v) (b : Component) :
    Integrable (fun k => boundaryPositionSpectrum v k b) := by
  have hm : MemLp (energyFourierWeight 2 positionFourierWeight) 2 volume := by
    simpa only [moment_zero] using positionWeightedMoments (j := 0) (m := 2) (by decide)
  convert spectrum_integrable (hv 2) hm 1 b using 1
  funext k
  simp only [positionFourierWeight, one_smul, boundaryPositionSpectrum, div_eq_mul_inv, mul_comm]

theorem boundaryMomentumSpectrum_integrable {v : Amp} (hv : SmoothEnergy v) (b : Component) :
    Integrable (fun k => boundaryMomentumSpectrum v k b) := by
  have hm : MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume := by
    simpa only [moment_zero] using velocityWeightedMoments (j := 0) (m := 2) (by decide)
  convert spectrum_integrable (hv 2) hm (-1) b using 1
  funext k
  simp only [velocityFourierWeight, neg_smul, one_smul, boundaryMomentumSpectrum, sub_eq_add_neg, div_eq_mul_inv]
  ring

private theorem inverseReal_ofReal_mul (r : ℝ) (s : Space3 → ℂ) :
    inverseReal (fun k => (r : ℂ) * s k) = fun x => r * inverseReal s x := by
  funext x
  unfold inverseReal
  have he (k : Space3) : cis ⟪k,x⟫_ℝ * ((r : ℂ) * s k) = r * (cis ⟪k,x⟫_ℝ * s k) := by ring
  simp only [he, integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The trace-free spatial metric and both scalar slots are recovered
pointwise from the screened Fourier amplitude of the direction. -/
theorem canonicalDirection_spatialFreeSlots {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) (H : CanonicalDirectionJets U 1)
    {v : Amp} (hv : SmoothEnergy v) (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ)
    (hQ : canonicalConfigFourier hL =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a)
    (hP : canonicalMomentumFourier hL =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y) :
    (∀ i j x, traceFree (U x).metric i j = c.kappa * position v (tt i j) x) ∧
    (∀ x, (U x).phi = position v sc x) ∧ (∀ x, (U x).pi = velocity v sc x) := by
  let T (i j : Axis) (x : Space3) := traceFree (U x).metric i j
  let M (i j : Axis) : SpatialLpJets 2 1 (fun x => (U x).metric i j) :=
    (H.metric i j).lower (by decide)
  let hT (i j : Axis) := configurationTraceFree_jets M i j
  let A := slotFourier (configurationTrace U) (configurationTrace_jets M).value
  let B := canonicalConfigFourier hL
  let q := boundaryPositionSpectrum v
  have hAdd (i j : Axis) :
      (fun k => B k (tt i j)) =ᵐ[volume]
        fun k => slotFourier (T i j) (hT i j).value k + (kr i j : ℂ) * A k := by
    apply slotFourier_add_scaled (hL.metric i j) (hT i j).value (configurationTrace_jets M).value
    intro x
    simp only [traceFree, Matrix.of_apply, configurationTrace]
    ring
  have hSum : (fun k => ∑ i, B k (tt i i)) =ᵐ[volume] fun k => (3 : ℂ) * A k := by
    let F : Function3 := ∑ i : Axis, fun x => (U x).metric i i
    have hF : MemLp F 2 volume := by
      rw [show F = (fun x => ∑ i : Axis, (U x).metric i i) from
        funext fun x => Finset.sum_apply x Finset.univ (fun i x => (U x).metric i i)]
      exact memLp_finsetSum Finset.univ fun i _ => hL.metric i i
    have hs := slotFourier_sum Finset.univ (fun i : Axis => hL.metric i i) hF rfl
    have hm := slotFourier_add_scaled hF MemLp.zero (configurationTrace_jets M).value 3 (fun x => by
      simp only [F, Finset.sum_apply, Pi.zero_apply, configurationTrace, zero_add]
      ring)
    filter_upwards [hs,hm,slotFourier_zero MemLp.zero] with k hks hkm hzero
    change slotFourier F hF k = (∑ i, B k (tt i i)) at hks
    exact hks.symm.trans (by simpa only [hzero, Pi.zero_apply, zero_add, Complex.ofReal_ofNat] using hkm)
  have hA : A =ᵐ[volume] a := by
    have hAmp : Amplitude v := by
      have he : xWeight 0 v = v := by
        funext k
        simp only [xWeight,weightedAmp,pow_zero,one_smul]
      simpa only [X,he] using hv 0
    filter_upwards [hQ,hSum,positionSpectrum_screen hAmp] with k hq hsum hscr
    have he : (∑ i, B k (tt i i)) = (3 : ℂ) * a k := by
      change B k = boundaryMetricSpectrum c q a k at hq
      rw [hq]
      change (∑ i, ((c.kappa : ℂ) * q k (tt i i) + a k * (kr i i : ℂ))) = _
      have hz : (∑ i, q k (tt i i)) = 0 := hscr.2.1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add,
        kr, ite_true, Complex.ofReal_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Axis, nsmul_eq_mul, Nat.cast_ofNat]
    exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (hsum.symm.trans he)
  refine ⟨fun i j => ?_,?_,?_⟩
  · have he : slotFourier (T i j) (hT i j).value =ᵐ[volume]
        fun k => (c.kappa : ℂ) * q k (tt i j) := by
      filter_upwards [hAdd i j,hA,hQ] with k hka hkA hkQ
      have he := congrFun hkQ (tt i j)
      change B k (tt i j) = (c.kappa : ℂ) * q k (tt i j) + a k * (kr i j : ℂ) at he
      rw [hka, hkA, mul_comm (kr i j : ℂ)] at he
      exact add_right_cancel he
    have hs := (boundaryPositionSpectrum_integrable hv (tt i j)).const_mul (c.kappa : ℂ)
    have hi := slotFourier_inverse_ae (hT i j) hs he
    rw [inverseReal_ofReal_mul] at hi
    exact congrFun (Measure.eq_of_ae_eq hi ((hT i j).smooth 0).continuous
      (continuous_const.mul (position_smooth_order hv (tt i j) 0).continuous))
  · have he : slotFourier (fun x => (U x).phi) (H.scalar.lower (by decide : 1 ≤ 2)).value =ᵐ[volume]
        fun k => q k sc := hQ.mono fun _ hk => congrFun hk sc
    have hi := slotFourier_inverse_ae (H.scalar.lower (by decide : 1 ≤ 2))
      (boundaryPositionSpectrum_integrable hv sc) he
    exact congrFun (Measure.eq_of_ae_eq hi (H.scalar.smooth 0).continuous
      (position_smooth_order hv sc 0).continuous)
  · have he : slotFourier (fun x => (U x).pi) H.scalarMomentum.value =ᵐ[volume]
        fun k => boundaryMomentumSpectrum v k sc := hP.mono fun _ hk => congrFun hk sc
    have hi := slotFourier_inverse_ae H.scalarMomentum (boundaryMomentumSpectrum_integrable hv sc) he
    exact congrFun (Measure.eq_of_ae_eq hi (H.scalarMomentum.smooth 0).continuous
      (velocity_smooth_order hv sc 0).continuous)

/-- The conformal configuration slot is represented in the strong
order-two Dirichlet space, with pointwise reconstruction. -/
theorem canonicalDirection_conformalSlot {U : Space3 → Direction} (H : CanonicalDirectionJets U 2) :
    ∃ u : ScalarCompletion 2, ∀ x, scalarValue x u = configurationTrace U x := by
  exact exists_conformalRate H.metric

end QG.Scalar.Fields
