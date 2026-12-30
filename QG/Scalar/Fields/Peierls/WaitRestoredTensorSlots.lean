import QG.Scalar.Fields.Peierls.WaitRestoredConfiguration

/-! The strong conformal and longitudinal slots of the Fourier direction. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.Labels QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private velocity_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets
open private angularFourierL2_spatial_product from QG.Scalar.Fields.Peierls.WaitBoundaryFourier
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private pair_longitudinalSpectrum trace_longitudinalSpectrum momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm

set_option maxHeartbeats 1500000

private theorem amplitude_of_smoothEnergy {v : Amp} (hv : SmoothEnergy v) : Amplitude v := by
  have he : xWeight 0 v = v := by
    funext k
    simp only [xWeight,weightedAmp,pow_zero,one_smul]
  simpa only [X,he] using hv 0

private theorem boundaryMomentumSpectrum_memLp {v : Amp} (hv : Amplitude v) (b : Component) :
    MemLp (fun k => boundaryMomentumSpectrum v k b) 2 volume := by
  have h := ((hv.1 b).sub ((mate_valid hv).1 b)).const_mul (-Complex.I / (Real.sqrt 2 : ℝ))
  apply h.ae_eq
  refine Eventually.of_forall fun k => ?_
  simp only [boundaryMomentumSpectrum, Pi.sub_apply, div_eq_mul_inv]
  ring

private theorem boundaryMomentumSpectrum_reality (v : Amp) (b : Component) (k : Space3) :
    conj (boundaryMomentumSpectrum v (-k) b) = boundaryMomentumSpectrum v k b := by
  simp only [boundaryMomentumSpectrum, map_div₀, map_mul, map_neg, map_sub, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, realMate, Complex.conj_conj]
  ring

private theorem velocity_slotFourier {v : Amp} (hv : SmoothEnergy v) (b : Component) :
    slotFourier (velocity v b) (velocity_jet hv b 2).1.value =ᵐ[volume]
      fun k => boundaryMomentumSpectrum v k b :=
  slotFourier_eq_of_inverse (velocity_jet hv b 2).1 (boundaryMomentumSpectrum_integrable hv b)
    (boundaryMomentumSpectrum_memLp (amplitude_of_smoothEnergy hv) b)
    (Eventually.of_forall (boundaryMomentumSpectrum_reality v b)) rfl

private theorem tensor_test_angularFourier {M : Metric3}
    (hM : ∀ i j, MemLp (fun x => M x i j) 2 volume) (q : TT) :
    ⟪spatialTensorL2 M hM, tensorL2 q.val⟫_ℝ =
      (∫ k, ∑ i, ∑ j, conj (fourierSlice (q,0) k (tt i j)) *
        slotFourier (fun x => M x i j) (hM i j) k).re := by
  have hQ (i j : Axis) : slotFourier (q.val i j) ((q.val i j).memLp 2 volume) =ᵐ[volume]
      fun k => fourierSlice (q,0) k (tt i j) := by
    change ⇑(angularFourierL2 ((q.val i j).toLp 2 volume)) =ᵐ[volume] _
    exact (angularFourierL2_schwartz (q.val i j)).mono fun k hk =>
      hk.trans (fourierSlice_component (q,0) k (tt i j)).symm
  have hInt (i j : Axis) : Integrable (fun k => conj (fourierSlice (q,0) k (tt i j)) *
      slotFourier (fun x => M x i j) (hM i j) k) :=
    ((Lp.memLp (angularFourierL2 (((q.val i j).memLp 2 volume).toLp _))).ae_eq (hQ i j)).star.integrable_mul
      (Lp.memLp (angularFourierL2 ((hM i j).toLp _)))
  rw [spatialTensorL2_inner hM q]
  unfold dot3
  simp only [Matrix.of_apply]
  have hInt' (i j : Axis) : Integrable (fun x => M x i j * q.val i j x) :=
    (hM i j).integrable_mul ((q.val i j).memLp 2 volume)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt' i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hInt' i j), integral_finsetSum _ (fun j _ => hInt i j)]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_comm (M _ i j)]
  rw [angularFourierL2_spatial_product ((q.val i j).memLp 2 volume) (hM i j)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hQ i j] with k hk
  rw [show angularFourierL2 (((q.val i j).memLp 2 volume).toLp _) k = _ from hk]

/-- The tensor momentum of the restored direction has exactly the
spatial TT projection reconstructed from `v`. -/
theorem canonicalDirection_transverseMomentum {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) {v : Amp} (hv : SmoothEnergy v) (Y : Axis → Space3 → ℂ)
    (hP : canonicalMomentumFourier hL =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y) :
    let F : Metric3 := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
    ∀ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
      spatialTT.starProjection (spatialTensorL2 (fun x => (U x).momentum) hL.momentum) =
        spatialTensorL2 F hF := by
  intro F hF
  let P := fun x => (U x).momentum
  have hFT := velocity_spatialTT hv (c.kappa⁻¹)
  apply projectTT_iff.mpr
  refine ⟨spatialTensorL2_weakTT hFT,fun q => ?_⟩
  have hVel (i j : Axis) : slotFourier (fun x => F x i j) (hF i j) =ᵐ[volume]
      fun k => (c.kappa : ℂ)⁻¹ * boundaryMomentumSpectrum v k (tt i j) := by
    have hS := slotFourier_add_scaled (hF i j) MemLp.zero (velocity_jet hv (tt i j) 2).1.value
      (c.kappa⁻¹) (fun x => by change _ = 0 + _; rw [zero_add]; rfl)
    filter_upwards [hS,slotFourier_zero MemLp.zero,velocity_slotFourier hv (tt i j)] with k hs hz hv
    simpa only [hz,Pi.zero_apply,zero_add,hv,Complex.ofReal_inv] using hs
  rw [tensor_test_angularFourier hF q,tensor_test_angularFourier hL.momentum q]
  congr 1
  apply integral_congr_ae
  filter_upwards [hP,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hVel i))] with k hp hv
  let qk := fourierSlice (q,0) k
  have hP' (i j : Axis) : slotFourier (fun x => P x i j) (hL.momentum i j) k =
      (c.kappa : ℂ)⁻¹ * boundaryMomentumSpectrum v k (tt i j) + boundaryLongitudinalSpectrum Y k i j :=
    congrFun hp (tt i j)
  have hzero := pair_longitudinalSpectrum (fourierSlice_screen (q,0) k) Y
  let target (i j : Axis) := (c.kappa : ℂ)⁻¹ * boundaryMomentumSpectrum v k (tt i j)
  have hFsum : (∑ i, ∑ j, conj (qk (tt i j)) * slotFourier (fun x => F x i j) (hF i j) k) =
      ∑ i, ∑ j, conj (qk (tt i j)) * target i j := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (conj (qk (tt i j)) * ·) (hv i j)
  have hPsum : (∑ i, ∑ j, conj (qk (tt i j)) * slotFourier (fun x => P x i j) (hL.momentum i j) k) =
      ∑ i, ∑ j, conj (qk (tt i j)) * target i j := by
    calc
      _ = ∑ i, ∑ j, conj (qk (tt i j)) * (target i j + boundaryLongitudinalSpectrum Y k i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (conj (qk (tt i j)) * ·) (hP' i j)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [show (∑ i, ∑ j, conj (qk (tt i j)) * boundaryLongitudinalSpectrum Y k i j) = 0 from hzero,
          add_zero]
  exact hFsum.trans hPsum.symm

/-- The tensor momentum is trace-free pointwise when its Fourier spectrum
has only the screened and longitudinal terms. -/
theorem canonicalDirection_momentumTrace_zero {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) (H : CanonicalDirectionJets U 1) {v : Amp} (hv : Amplitude v)
    (Y : Axis → Space3 → ℂ) (hP : canonicalMomentumFourier hL =ᵐ[volume]
      boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y) (x : Space3) :
    (U x).momentum.trace = 0 := by
  let F : Function3 := fun x => (U x).momentum.trace
  let hF : SpatialLpJets 2 1 F := SpatialLpJets.sum _ fun i _ => H.momentum i i
  have he : F = ∑ i : Axis, fun x => (U x).momentum i i := by
    funext x
    simp only [F,Matrix.trace,Matrix.diag_apply,Finset.sum_apply]
  have hs := slotFourier_sum Finset.univ (fun i : Axis => hL.momentum i i) hF.value he
  have hz : slotFourier F hF.value =ᵐ[volume] 0 := by
    filter_upwards [hs,hP,momentumSpectrum_screen hv] with k hk hp hs
    change _ = ∑ i, canonicalMomentumFourier hL k (tt i i) at hk
    rw [hk,hp]
    change (∑ i, ((c.kappa : ℂ)⁻¹ * boundaryMomentumSpectrum v k (tt i i) +
      boundaryLongitudinalSpectrum Y k i i)) = 0
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs.2.1, trace_longitudinalSpectrum,
      mul_zero, add_zero]
  have hi := slotFourier_inverse_ae hF (integrable_zero Space3 ℂ volume) hz
  have h0 : inverseReal (0 : Space3 → ℂ) = 0 := by ext; simp [inverseReal]
  rw [h0] at hi
  exact congrFun (Measure.eq_of_ae_eq hi (hF.smooth 0).continuous continuous_zero) x

/-- The exact Fourier data determine strong conformal and longitudinal
slots. A supplied strong lapse and shift are preserved by the lift. -/
theorem canonicalDirection_spatialAuxiliary {c : Constants} {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U) (H : CanonicalDirectionJets U 2)
    (hSym : ∀ x, (U x).momentum.IsSymm) (hTr : ∀ x, (U x).momentum.trace = 0)
    {v : Amp} (hv : SmoothEnergy v) (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ)
    (hQ : canonicalConfigFourier hL =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a)
    (hP : canonicalMomentumFourier hL =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y)
    (lapse : ScalarCompletion 2) (shift : VectorField 2) :
    ∃ w : Auxiliary 2, w.2 = (lapse,shift) ∧
      (∀ x, candidateRayMetricRate c v w x = (U x).metric) ∧
      (∀ x, candidateRayMomentumRate c v w x = (U x).momentum) ∧
      (∀ x, (U x).phi = position v sc x) ∧ (∀ x, (U x).pi = velocity v sc x) := by
  let h₁ : CanonicalDirectionJets U 1 :=
    ⟨fun i j => (H.metric i j).lower (by decide),fun i j => (H.momentum i j).lower (by decide),
      H.scalar.lower (by decide),H.scalarMomentum.lower (by decide)⟩
  obtain ⟨hm,hφ,hπ⟩ := canonicalDirection_spatialFreeSlots hL h₁ hv a Y hQ hP
  obtain ⟨w,hw,hq,hp⟩ := restoredSlice_exists_auxiliary c hv H.metric H.momentum hSym hTr (fun x i j => hm i j x)
    (canonicalDirection_transverseMomentum hL hv Y hP) lapse shift
  exact ⟨w,hw,hq,hp,hφ,hπ⟩

end QG.Scalar.Fields
