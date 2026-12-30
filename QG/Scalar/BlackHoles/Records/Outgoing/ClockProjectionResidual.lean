import QG.Scalar.BlackHoles.Records.Outgoing.PhysicalClockEmbedding
import QG.Scalar.BlackHoles.Records.Outgoing.AutonomousLaw
import QG.Scalar.BlackHoles.Records.Outgoing.ClockForcing

/-! Compression of the installed schedule and the projected autonomous residual. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

section Multiplication
variable {H : Hilbert} {C : ℝ}
variable (K : ℝ → Op H) (hK : AEStronglyMeasurable K volume) (hC : ∀ q, ‖K q‖ ≤ C)

include hK hC in
private theorem clockMultiplyMeasurable_memLp (v : (ClockL2 H).E) :
    MemLp (fun q : ℝ => K q (v q)) 2 volume := by
  have hv := Lp.memLp (μ := (volume : Measure ℝ)) v
  have he : Continuous (fun p : Op H × H.E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hv.of_le_mul (he.comp_aestronglyMeasurable₂ hK hv.aestronglyMeasurable)
    (ae_of_all _ fun q => (K q).le_of_opNorm_le (hC q) (v q))

private def clockMultiplyMeasurableVector (v : (ClockL2 H).E) : (ClockL2 H).E :=
  (clockMultiplyMeasurable_memLp K hK hC v).toLp _

private theorem clockMultiplyMeasurableVector_ae (v : (ClockL2 H).E) :
    (clockMultiplyMeasurableVector K hK hC v : ℝ → H.E) =ᵐ[volume] fun q => K q (v q) :=
  (clockMultiplyMeasurable_memLp K hK hC v).coeFn_toLp

/-- Pointwise multiplication by a bounded, strongly measurable operator-valued schedule. -/
def clockMultiplyMeasurable : Op (ClockL2 H) :=
  ({ toFun := clockMultiplyMeasurableVector K hK hC
     map_add' := fun u v => by
       apply Lp.ext
       filter_upwards [clockMultiplyMeasurableVector_ae K hK hC (u + v),
         clockMultiplyMeasurableVector_ae K hK hC u, clockMultiplyMeasurableVector_ae K hK hC v,
         Lp.coeFn_add u v, Lp.coeFn_add (clockMultiplyMeasurableVector K hK hC u)
           (clockMultiplyMeasurableVector K hK hC v)] with q h₁ h₂ h₃ h₄ h₅
       rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, map_add, h₂, h₃]
     map_smul' := fun a v => by
       apply Lp.ext
       filter_upwards [clockMultiplyMeasurableVector_ae K hK hC (a • v),
         clockMultiplyMeasurableVector_ae K hK hC v, Lp.coeFn_smul a v,
         Lp.coeFn_smul a (clockMultiplyMeasurableVector K hK hC v)] with q h₁ h₂ h₃ h₄
       change clockMultiplyMeasurableVector K hK hC (a • v) q = (a • clockMultiplyMeasurableVector K hK hC v) q
       rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, map_smul, h₂]
    } : (ClockL2 H).E →ₗ[ℂ] (ClockL2 H).E).mkContinuous C fun v => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul (c := C)
      filter_upwards [clockMultiplyMeasurableVector_ae K hK hC v] with q hq
      change ‖clockMultiplyMeasurableVector K hK hC v q‖ ≤ C * ‖v q‖
      rw [hq]
      exact (K q).le_of_opNorm_le (hC q) (v q)

theorem clockMultiplyMeasurable_ae (v : (ClockL2 H).E) :
    (clockMultiplyMeasurable K hK hC v : ℝ → H.E) =ᵐ[volume] fun q => K q (v q) :=
  clockMultiplyMeasurableVector_ae K hK hC v

theorem clockMultiplyMeasurable_norm_le (v : (ClockL2 H).E) :
    ‖clockMultiplyMeasurable K hK hC v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul (c := C)
  filter_upwards [clockMultiplyMeasurable_ae K hK hC v] with q hq
  rw [hq]
  exact (K q).le_of_opNorm_le (hC q) (v q)

end Multiplication

section ContinuousMultiplication

variable {H : Hilbert} {C : ℝ}
variable (K : ℝ → Op H) (hK : Continuous K) (hC : ∀ q, ‖K q‖ ≤ C)

abbrev clockMultiply : Op (ClockL2 H) :=
  clockMultiplyMeasurable K hK.aestronglyMeasurable hC

theorem clockMultiply_ae (v : (ClockL2 H).E) :
    (clockMultiply K hK hC v : ℝ → H.E) =ᵐ[volume] fun q => K q (v q) :=
  clockMultiplyMeasurable_ae K hK.aestronglyMeasurable hC v

theorem clockMultiply_norm_le (v : (ClockL2 H).E) :
    ‖clockMultiply K hK hC v‖ ≤ C * ‖v‖ :=
  clockMultiplyMeasurable_norm_le K hK.aestronglyMeasurable hC v

end ContinuousMultiplication

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The actual schedule is continuous and vanishes outside a compact interval. -/
theorem autonomous_schedule_bounded (Y : Engine E) :
    ∃ C : ℝ, ∀ q : ℝ, ‖Y.schedule q‖ ≤ C := by
  have hc : HasCompactSupport Y.schedule :=
    isCompact_Icc.of_isClosed_subset isClosed_closure Y.positive.2.2
  exact hc.exists_bound_of_continuous Y.positive.2.1

/-- Zero extension from one period realizes the actual control as the
adjoint compression of multiplication by the installed schedule. -/
theorem autonomous_fourier_compression (Y : Engine E) {C : ℝ}
    (hC : ∀ q : ℝ, ‖Y.schedule q‖ ≤ C) :
    ∃ U : Iso Y.H (ClockL2 E.kit.H),
      (∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v) ∧
      Y.control = sandwich U.toContinuousLinearMap
        (clockMultiply Y.schedule Y.positive.2.1 hC) := by
  obtain ⟨U, hU, _⟩ := dialFourierSpectator Y.dial (Y.dial.T / 2) 0 (swapLegs Y.parts)
  refine ⟨U, fun a v => hU a v, ?_⟩
  apply operatorDiag
  intro v
  rw [sandwichEntry]
  let T := Y.dial.T
  let u (j : Fin (dimension R T)) := schmidtSlice (swapLegs Y.parts) v (ket j)
  let f (q : ℝ) := ∑ j : Fin (dimension R T), cis (modePrice T j.val * q) • u j
  let s : ℂ := (Real.sqrt T : ℂ)⁻¹
  have hv : v = ∑ j, Y.parts.pair (u j) (ket j) :=
    schmidtSlice_reconstruct (swapLegs Y.parts) (EuclideanSpace.basisFun _ ℂ) v
  have hmode (j : Fin (dimension R T)) :
      (U (Y.parts.pair (u j) (ket j)) : ℝ → E.kit.H.E) =ᵐ[volume] fun q =>
        (Ioc 0 T).indicator (fun q => s • (cis (modePrice T j.val * q) • u j)) q := by
    have he := dialFourierModeL2_ae Y.dial (T / 2) 0 j
    filter_upwards [hU (ket j) (u j), he] with q h₁ h₂
    change U ((swapLegs Y.parts).pair (ket j) (u j)) q = _
    rw [h₁, dialFourierIso_ket]
    change dialFourierModeL2 Y.dial (T / 2) 0 j q • u j = _
    rw [h₂]
    unfold dialFourierMode
    change ((Ioc (T / 2 - T / 2) (T / 2 + T / 2)).indicator _) q • u j = _
    rw [sub_self, add_halves]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq, add_zero, mul_smul]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_smul]
  have hsynth : (U v : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => (Ioc 0 T).indicator (fun q => s • f q) q := by
    rw [hv, map_sum]
    filter_upwards [Lp.coeFn_finsetSum (μ := volume) Finset.univ
      (fun j => U (Y.parts.pair (u j) (ket j))), ae_all_iff.mpr hmode] with q hh hm
    rw [hh, Finset.sum_apply]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq]
      change _ = s • ∑ j : Fin (dimension R T), cis (modePrice T j.val * q) • u j
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => (hm j).trans (indicator_of_mem hq _)
    · rw [indicator_of_notMem hq]
      exact Finset.sum_eq_zero fun j _ => (hm j).trans (indicator_of_notMem hq _)
  have hs : conj s * s = (T : ℂ)⁻¹ := by
    dsimp only [s]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt Y.dial.pos.le]
  have he (q : ℝ) :
      ev (s • f q) (Y.schedule q) = T⁻¹ • ev (f q) (Y.schedule q) := by
    change ⟪s • f q, Y.schedule q (s • f q)⟫_ℂ = T⁻¹ • ⟪f q, Y.schedule q (f q)⟫_ℂ
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hs,
      ← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul]
  rw [L2.inner_def]
  have hform := autonomous_control_form Y u
  change ev (∑ j, Y.parts.pair (u j) (ket j)) Y.control =
    T⁻¹ • (∫ q in (0 : ℝ)..T, ev (f q) (Y.schedule q)) at hform
  have hintegral : (∫ q : ℝ, ⟪U v q, clockMultiply Y.schedule Y.positive.2.1 hC (U v) q⟫_ℂ)
      = ∫ q : ℝ, (Ioc 0 T).indicator (fun q => T⁻¹ • ev (f q) (Y.schedule q)) q := by
    apply integral_congr_ae
    filter_upwards [hsynth, clockMultiply_ae Y.schedule Y.positive.2.1 hC (U v)] with q h₁ h₂
    rw [h₂, h₁]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      exact he q
    · simp only [indicator_of_notMem hq, inner_zero_left]
  change ev v Y.control = ∫ q : ℝ,
    ⟪U v q, clockMultiply Y.schedule Y.positive.2.1 hC (U v) q⟫_ℂ
  rw [hintegral, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Y.dial.pos.le,
    intervalIntegral.integral_smul]
  exact (congrArg (fun w => ev w Y.control) hv).trans hform

/-- The omitted part of the clock column contributes at most the schedule
norm times the omitted column norm, with coefficient one for the adjoint. -/
theorem clockProjection_spill_norm_le (Y : Engine E) {C : ℝ}
    (hC : ∀ q : ℝ, ‖Y.schedule q‖ ≤ C) (U : Iso Y.H (ClockL2 E.kit.H))
    (v : (ClockL2 E.kit.H).E) :
    ‖U.toContinuousLinearMap.adjoint
      (clockMultiply Y.schedule Y.positive.2.1 hC ((1 - projector U) v))‖ ≤
      C * ‖(1 - projector U) v‖ := by
  let K := clockMultiply Y.schedule Y.positive.2.1 hC
  let w := (1 - projector U) v
  have hU : ‖U.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  have hnorm : ‖U.toContinuousLinearMap.adjoint (K w)‖ ≤ ‖K w‖ := by
    simpa only [one_mul] using U.toContinuousLinearMap.adjoint.le_of_opNorm_le hU (K w)
  exact hnorm.trans (clockMultiply_norm_le Y.schedule Y.positive.2.1 hC w)

/-- Project a full-clock derivative at fixed clock coordinate to the actual
autonomous graph. The supplied bare graph and tick identity identify the
projected actions of the full base and full periodic derivative respectively. -/
theorem autonomous_projected_residual (Y : Engine E) {C : ℝ}
    (hC : ∀ q : ℝ, ‖Y.schedule q‖ ≤ C) (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : Y.control = sandwich U.toContinuousLinearMap
      (clockMultiply Y.schedule Y.positive.2.1 hC))
    {φ : ℝ → (ClockL2 E.kit.H).E} {t : ℝ}
    {dφ bφ pφ r : (ClockL2 E.kit.H).E}
    (hd : HasDerivAt φ dφ t)
    (hb : Graph Y.base.operator (U.toContinuousLinearMap.adjoint (φ t))
      (U.toContinuousLinearMap.adjoint bφ))
    (hp : U.toContinuousLinearMap.adjoint pφ =
      Y.parts.right.pull (tick Y.dial) (U.toContinuousLinearMap.adjoint (φ t)))
    (hr : r = Complex.I • dφ - bφ - pφ - clockMultiply Y.schedule Y.positive.2.1 hC (φ t)) :
    let A := U.toContinuousLinearMap.adjoint
    let φC := fun s => A (φ s)
    let rC := A (r + clockMultiply Y.schedule Y.positive.2.1 hC ((1 - projector U) (φ t)))
    ∃ Hφ : Y.H.E, HasDerivAt φC (A dφ) t ∧ Graph Y.total.operator (φC t) Hφ ∧
      rC = Complex.I • A dφ - Hφ ∧
      ‖rC‖ ≤ ‖r‖ + C * ‖(1 - projector U) (φ t)‖ := by
  dsimp only
  let A := U.toContinuousLinearMap.adjoint
  let K := clockMultiply Y.schedule Y.positive.2.1 hC
  let Hφ := A bφ + A pφ + Y.control (A (φ t))
  have hdC : HasDerivAt (fun s => A (φ s)) (A dφ) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hg : Graph Y.total.operator (A (φ t)) Hφ := by
    apply (Y.aut _ _).mpr
    have he : Hφ - Y.parts.right.pull (tick Y.dial) (A (φ t)) -
        Y.control (A (φ t)) = A bφ := by
      dsimp only [Hφ]
      rw [← hp]
      abel
    rw [he]
    exact hb
  have hc : Y.control (A (φ t)) = A (K (projector U (φ t))) := by
    rw [hU]
    rfl
  have he : A (r + K ((1 - projector U) (φ t))) = Complex.I • A dφ - Hφ := by
    have hspill : (1 - projector U) (φ t) = φ t - projector U (φ t) := rfl
    change r = Complex.I • dφ - bφ - pφ - K (φ t) at hr
    rw [hr, hspill, map_sub K, map_add, map_sub, map_sub, map_sub, map_smul, map_sub]
    dsimp only [Hφ]
    rw [hc]
    abel
  refine ⟨Hφ, hdC, hg, he, ?_⟩
  have hA : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  change ‖A (r + K ((1 - projector U) (φ t)))‖ ≤ _
  rw [map_add]
  have hAr : ‖A r‖ ≤ ‖r‖ := by
    simpa only [one_mul] using A.le_of_opNorm_le hA r
  exact (norm_add_le _ _).trans (add_le_add hAr
    (clockProjection_spill_norm_le Y hC U (φ t)))

end Engine

end QG.Scalar.Records
