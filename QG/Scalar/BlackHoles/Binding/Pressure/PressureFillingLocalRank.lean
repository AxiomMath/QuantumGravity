import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGramTrace
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPositiveSpectrum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhaseCount

/-! The half-threshold local read and the inverse on its retained labels. -/

noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped Classical ComplexOrder ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingLocalRank

open PressureHardExterior (threshold_mode_count phase_volume_trace_of_rows)
open PressureFillingRetainedRange (retained finrank_retained starProjection_apply_eigenvector
  restricted_inverse)
open private nonneg_of_eigenbasis compact_gram_of_rows rows_aestronglyMeasurable
  exists_compact_eigenbasis from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

variable {H : Hilbert} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private theorem gram_ray (A : H.E →L[ℂ] Y) (v : H.E) :
    (⟪v, (A.adjoint.comp A) v⟫_ℂ).re = ‖A v‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem gram_eigenvalue (A : H.E →L[ℂ] Y) {ι : Type}
    (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ)
    (hEigen : ∀ i, (A.adjoint.comp A) (b i) = (w i : ℂ) • b i) (i : ι) :
    w i = ‖A (b i)‖ ^ 2 := by
  have h := gram_ray A (b i)
  rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa only [one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re] using h

/-- The closed half-threshold includes ties and bounds the norm squared
of everything rejected by twice the defect of the actual local read. -/
theorem halfThreshold_rejection (A : H.E →L[ℂ] Y) (hA : ‖A‖ ≤ 1) {ι : Type}
    (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ) (keep : Finset ι)
    (hEigen : ∀ i, (A.adjoint.comp A) (b i) = (w i : ℂ) • b i)
    (hKeep : ∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) (v : H.E) :
    ‖v - (retained b keep).starProjection v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2) := by
  let G : Op H := A.adjoint.comp A
  let P : Op H := (retained b keep).starProjection
  let Q : Op H := 1 - P
  have hG : IsSelfAdjoint G := A.isPositive_adjoint_comp_self.isSelfAdjoint
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQsa : IsSelfAdjoint Q := hP.one_sub.isSelfAdjoint
  have hQ i : Q (b i) = if (1 / 2 : ℝ) ≤ w i then 0 else b i := by
    have h := starProjection_apply_eigenvector b w keep hKeep i
    change b i - (retained b keep).starProjection (b i) = _
    rw [h]
    by_cases hi : (1 / 2 : ℝ) ≤ w i
    · rw [ite_eq_left hi, ite_eq_left hi, sub_self]
    · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]
  let D : Op H := 1 - G - (1 / 2 : ℝ) • (Q * Q)
  have hOne : IsSelfAdjoint (1 : Op H) := star_one _
  have hRight : IsSelfAdjoint ((1 / 2 : ℝ) • (Q * Q)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (show IsSelfAdjoint (((1 / 2 : ℝ) : ℂ)) from Complex.conj_ofReal _).smul (by
      change star (Q * Q) = _
      rw [star_mul, hQsa.star_eq])
  have hD : IsSelfAdjoint D := (hOne.sub hG).sub hRight
  let d (i : ι) : ℝ := if (1 / 2 : ℝ) ≤ w i then 1 - w i else 1 / 2 - w i
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [gram_eigenvalue A b w hEigen]
    exact pow_le_one₀ (norm_nonneg _)
      (((A.le_opNorm (b i)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))).trans_eq
        (by rw [b.orthonormal.norm_eq_one, mul_one]))
  have hd (i : ι) : 0 ≤ d i := by
    by_cases hi : (1 / 2 : ℝ) ≤ w i
    · simpa only [d, ite_eq_left hi] using sub_nonneg.mpr (hw₁ i)
    · simpa only [d, ite_eq_right hi] using sub_nonneg.mpr (le_of_not_ge hi)
  have hDiag (i : ι) : D (b i) = (d i : ℂ) • b i := by
    by_cases hi : (1 / 2 : ℝ) ≤ w i
    · change b i - G (b i) - (1 / 2 : ℝ) • Q (Q (b i)) = (d i : ℂ) • b i
      rw [hQ, ite_eq_left hi, map_zero, smul_zero, sub_zero, show G (b i) = _ from hEigen i]
      simp only [d, ite_eq_left hi, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    · change b i - G (b i) - (1 / 2 : ℝ) • Q (Q (b i)) = (d i : ℂ) • b i
      rw [show G (b i) = _ from hEigen i, hQ, ite_eq_right hi, hQ, ite_eq_right hi,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      dsimp only [d]
      rw [ite_eq_right hi]
      nth_rw 1 [← one_smul ℂ (b i)]
      rw [← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive).mp
    (nonneg_of_eigenbasis b D hD d hd hDiag)).re_inner_nonneg_right v
  change 0 ≤ (⟪v, v - G v - (1 / 2 : ℝ) • Q (Q v)⟫_ℂ).re at h
  have hQq : (⟪v, Q (Q v)⟫_ℂ).re = ‖Q v‖ ^ 2 := by
    have hAdj := Q.adjoint_inner_right v (Q v)
    rw [hQsa.adjoint_eq] at hAdj
    rw [hAdj]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hNorm : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hRay : (⟪v, G v⟫_ℂ).re = ‖A v‖ ^ 2 := gram_ray A v
  rw [inner_sub_right, inner_sub_right, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right, Complex.sub_re, Complex.sub_re, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_ofReal_mul, hNorm, hRay, hQq] at h
  change ‖Q v‖ ^ 2 ≤ _
  linarith

/-- The half-threshold list and its exact retained inverse on the original
carrier. The only trace input is the total squared read on the eigenbasis. -/
theorem halfThreshold_of_compact (A : H.E →L[ℂ] Y) (hA : ‖A‖ ≤ 1)
    (hCompact : IsCompactOperator (A.adjoint.comp A)) {V : ℝ}
    (hTrace : ∀ {ι : Type} (b : HilbertBasis ι ℂ H.E),
      Summable (fun i => ‖A (b i)‖ ^ 2) ∧ (∑' i, ‖A (b i)‖ ^ 2) ≤ V) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ) (keep : Finset ι),
      (∀ i, (A.adjoint.comp A) (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained b keep) : ℝ) ≤ 2 * V ∧
      (∀ v : H.E, ‖v - (retained b keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ L : retained b keep →L[ℂ] Y, ‖L‖ ≤ 2 ∧
        (∀ u, A.adjoint (L u) = (u : H.E)) ∧ ∀ u, L u ∈ Set.range A := by
  obtain ⟨ι, b, w, hEigen⟩ :=
    exists_compact_eigenbasis (A.adjoint.comp A) A.isPositive_adjoint_comp_self.isSelfAdjoint hCompact
  have hw := gram_eigenvalue A b w hEigen
  obtain ⟨hSum, hTrace'⟩ := hTrace b
  obtain ⟨keep, hKeep, hCard⟩ := threshold_mode_count w (fun i => hw i ▸ sq_nonneg _)
    (hSum.congr fun i => (hw i).symm) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hRank : (Module.finrank ℂ (retained b keep) : ℝ) ≤ 2 * V := by
    rw [finrank_retained]
    simp_rw [hw] at hCard
    linarith
  refine ⟨ι, b, w, keep, hEigen, hKeep, hRank, halfThreshold_rejection A hA b w keep hEigen hKeep,
    ?_⟩
  obtain ⟨e, he, hInv⟩ :=
    restricted_inverse b (A.adjoint.comp A) w keep (by norm_num : (0 : ℝ) < 1 / 2) hEigen hKeep
  let L := A.comp ((retained b keep).subtypeL.comp e.symm.toContinuousLinearMap)
  have hL (u : retained b keep) : L u = A (e.symm u : H.E) := rfl
  refine ⟨L, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_, ?_,
    fun u => ⟨e.symm u, (hL u).symm⟩⟩
  · rw [hL]
    calc
      _ ≤ ‖(e.symm u : H.E)‖ := by
        simpa only [one_mul] using A.le_of_opNorm_le hA (e.symm u : H.E)
      _ ≤ 2 * ‖u‖ := by
        have hInv' : ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by norm_num at hInv ⊢; exact hInv
        exact e.symm.toContinuousLinearMap.le_of_opNorm_le hInv' u
  · intro u
    rw [hL, ← ContinuousLinearMap.comp_apply, ← he, e.apply_symm_apply]

/-- A physical Lebesgue row supplies the compact Gram and its rank allowance.
The inverse takes values in the same local-read range, so it preserves any
support property of that read. -/
theorem halfThreshold_of_rows {X : Type} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (hA : ‖A‖ ≤ 1) (row : X → H.E)
    (hRow : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    (hInt : Integrable (fun q => ‖row q‖ ^ 2) μ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ) (keep : Finset ι),
      (∀ i, (A.adjoint.comp A) (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained b keep) : ℝ) ≤ 2 * ∫ q, ‖row q‖ ^ 2 ∂μ ∧
      (∀ v : H.E, ‖v - (retained b keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ L : retained b keep →L[ℂ] Lp ℂ 2 μ, ‖L‖ ≤ 2 ∧
        (∀ u, A.adjoint (L u) = (u : H.E)) ∧ ∀ u, L u ∈ Set.range A :=
  halfThreshold_of_compact A hA
    (compact_gram_of_rows A row hRow (rows_aestronglyMeasurable A row hRow) hInt)
    (fun b => phase_volume_trace_of_rows A row hRow hInt b)

/-- For a finite spin sum it suffices to know the squared-read trace in
one physical basis. Its value and the threshold bound are basis independent. -/
theorem halfThreshold_of_hilbertSchmidt (A : Op H) (hA : ‖A‖ ≤ 1)
    {ι : Type} (b : HilbertBasis ι ℂ H.E) {V : ℝ}
    (hSum : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hTrace : (∑' i, ‖A (b i)‖ ^ 2) ≤ V) :
    ∃ (κ : Type) (e : HilbertBasis κ ℂ H.E) (w : κ → ℝ) (keep : Finset κ),
      (∀ i, (A.adjoint.comp A) (e i) = (w i : ℂ) • e i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained e keep) : ℝ) ≤ 2 * V ∧
      (∀ v : H.E, ‖v - (retained e keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ L : retained e keep →L[ℂ] H.E, ‖L‖ ≤ 2 ∧
        (∀ u, A.adjoint (L u) = (u : H.E)) ∧ ∀ u, L u ∈ Set.range A := by
  apply halfThreshold_of_compact A hA
    (PressureFillingGramTrace.compact_gram_of_hilbertSchmidt b A hSum)
  intro κ e
  have h := PressureFillingGramTrace.hilbertSchmidt_basis b e A hSum
  exact ⟨h.summable, h.tsum_eq.trans_le hTrace⟩

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- Peel the bounded spatial multiplier off the adjoint. This gives
the literal compact position label for a read of the form `χ J†`. -/
theorem compactLabel_of_factor (J : Z →L[ℂ] H.E) (χ : Z →L[ℂ] Z)
    (hχ : ‖χ‖ ≤ 1) (hχsa : IsSelfAdjoint χ)
    (S : Submodule ℂ H.E) (L : S →L[ℂ] Z) (hL : ‖L‖ ≤ 2)
    (hInv : ∀ u, (χ.comp J.adjoint).adjoint (L u) = (u : H.E)) :
    ∃ F : S →L[ℂ] Z, ‖F‖ ≤ 2 ∧
      (∀ u, J (F u) = (u : H.E)) ∧ ∀ u, F u ∈ Set.range χ := by
  refine ⟨χ.comp L, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_, ?_,
    fun u => ⟨L u, rfl⟩⟩
  · exact (mul_le_mul hχ hL (norm_nonneg L) zero_le_one).trans_eq (one_mul 2)
  · have he : (χ.comp J.adjoint).adjoint = J.comp χ := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hχsa.adjoint_eq]
    simpa only [he, ContinuousLinearMap.comp_apply] using hInv

open QG.Scalar.Geometry (FourierLp)
open PressureFourierThreshold (interiorRead interiorRow inverseAngular inverseAngular_norm
  interiorRead_row interiorRow_norm_sq_le)
open private multiply multiply_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
open private threeBall_volume from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhaseCount

private theorem interiorRead_contraction (V : H.E →ₗᵢ[ℂ] FourierLp)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1) :
    ‖interiorRead V hm hm₁‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, ← V.norm_map u, ← inverseAngular_norm (V u)]
  change ‖multiply hm hm₁ (inverseAngular (V u))‖ ≤ ‖inverseAngular (V u)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multiply_ae hm hm₁ (inverseAngular (V u))] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm₁ x)

private theorem interiorRow_integral (V : H.E →ₗᵢ[ℂ] FourierLp)
    {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : volume s < ∞) (hν : volume t < ∞)
    (hSupport : ∀ v, ∀ᵐ p ∂volume, p ∉ s → V v p = 0)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    Integrable (fun x => ‖interiorRow V hs hμ m x‖ ^ 2) ∧
      (∫ x, ‖interiorRow V hs hμ m x‖ ^ 2) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal := by
  let M := ((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal
  let : IsFiniteMeasure ((volume : Measure Space3).restrict t) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hν⟩
  have hi : Integrable (t.indicator fun _ => M) :=
    (integrable_indicator_iff ht).mpr (integrable_const _)
  have hb : ∀ᵐ x ∂volume, ‖interiorRow V hs hμ m x‖ ^ 2 ≤ t.indicator (fun _ => M) x := by
    filter_upwards [hMask] with x hx
    have h := interiorRow_norm_sq_le V hs hμ m x
    by_cases hxt : x ∈ t
    · rw [indicator_of_mem hxt]
      exact h.trans (by rw [mul_assoc]; exact
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hm₁ x)))
    · rw [indicator_of_notMem hxt]
      exact h.trans (by rw [hx hxt]; simp)
  have hRow : Integrable (fun x => ‖interiorRow V hs hμ m x‖ ^ 2) := by
    apply hi.mono' ((rows_aestronglyMeasurable (interiorRead V hm hm₁) _
      (interiorRead_row V hs hμ hSupport hm hm₁)).norm.pow 2)
    exact hb.mono fun x hx => by
      change ‖‖interiorRow V hs hμ m x‖ ^ 2‖ ≤ _
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hRow, (integral_mono_ae hRow hi hb).trans_eq ?_⟩
  rw [integral_indicator_const _ ht]
  simp only [Measure.real, smul_eq_mul]
  exact mul_comm _ _

/-- Exact scalar angular Fourier read on a supported annulus. The same
finite threshold works for every state on the band. Its label inverse
belongs to the common position collar and costs at most two. -/
theorem angularHalfThreshold (V : H.E →ₗᵢ[ℂ] FourierLp)
    {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : volume s < ∞) (hν : volume t < ∞)
    (hSupport : ∀ v, ∀ᵐ p ∂volume, p ∉ s → V v p = 0)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    let A := interiorRead V hm hm₁
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ) (keep : Finset ι),
      (∀ i, (A.adjoint.comp A) (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained b keep) : ℝ) ≤
        2 * (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal ∧
      (∀ v : H.E, ‖v - (retained b keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ L : retained b keep →L[ℂ] FourierLp, ‖L‖ ≤ 2 ∧
        (∀ u, A.adjoint (L u) = (u : H.E)) ∧
        ∀ u, ∀ᵐ x ∂volume, x ∉ t → L u x = 0 := by
  obtain ⟨hi, hvol⟩ := interiorRow_integral V hs ht hμ hν hSupport hm hm₁ hMask
  obtain ⟨ι, b, w, keep, hEig, hKeep, hRank, hErr, L, hL, hInv, hRange⟩ :=
    halfThreshold_of_rows (interiorRead V hm hm₁) (interiorRead_contraction V hm hm₁)
      (interiorRow V hs hμ m) (interiorRead_row V hs hμ hSupport hm hm₁) hi
  refine ⟨ι, b, w, keep, hEig, hKeep, hRank.trans ?_, hErr, L, hL, hInv, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hvol (by norm_num)
  · intro u
    obtain ⟨v, hv⟩ := hRange u
    rw [← hv]
    filter_upwards [multiply_ae hm hm₁ (inverseAngular (V v)), hMask] with x hRead hOff hx
    change multiply hm hm₁ (inverseAngular (V v)) x = 0
    rw [hRead, hOff hx, zero_mul]

/-- A dilated working annulus in the ball of radius `β * K` has cubic
phase volume. For the marker one can take `K = Real.sqrt a`. -/
theorem dilated_annulus_volume {s : Set Space3} {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hBand : s ⊆ Metric.ball 0 (β * K)) :
    (volume s).toReal ≤ (4 * Real.pi * β ^ 3 / 3) * K ^ 3 := by
  refine (measureReal_mono (μ := volume) hBand measure_ball_lt_top.ne).trans_eq ?_
  change (volume (Metric.ball (0 : Space3) (β * K))).toReal = _
  rw [threeBall_volume (mul_nonneg hβ hK)]
  ring

open PressureFillingWeylHilbert (ComponentSpace componentBasis)
open PressureFillingSemiclassical (Spatial)
open PressureFillingGramTrace (hilbertSchmidt_ennreal_adjoint)

private theorem adjoint_trace {K : Hilbert} {ι : Type} (b : HilbertBasis ι ℂ K.E) (T : Op K)
    (hT : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    HasSum (fun i => ‖T.adjoint (b i)‖ ^ 2) (∑' i, ‖T (b i)‖ ^ 2) := by
  have hEq := hilbertSchmidt_ennreal_adjoint b b T
  have hAdj := ENNReal.summable_toReal (hEq.trans_ne hT.tsum_ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hAdj
  have hReal := congrArg ENNReal.toReal hEq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hAdj,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at hReal
  exact hReal ▸ hAdj.hasSum

/-- A frequency and species gate of norm at most one cannot increase the
squared-read trace. This permits the gate to mix the spin components. -/
theorem trace_comp_contraction {K : Hilbert} {ι : Type} (b : HilbertBasis ι ℂ K.E)
    (T P : Op K) (hP : ‖P‖ ≤ 1) (hT : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    Summable (fun i => ‖T.comp P (b i)‖ ^ 2) ∧
      (∑' i, ‖T.comp P (b i)‖ ^ 2) ≤ ∑' i, ‖T (b i)‖ ^ 2 := by
  have hAdj := adjoint_trace b T hT
  have hLe (i : ι) : ‖(T.comp P).adjoint (b i)‖ ^ 2 ≤ ‖T.adjoint (b i)‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hP' : ‖P.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hP
    simpa only [one_mul] using P.adjoint.le_of_opNorm_le
      hP' (T.adjoint (b i))
  have hs : Summable (fun i => ‖(T.comp P).adjoint (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hLe hAdj.summable
  have h := adjoint_trace b (T.comp P).adjoint hs
  simp only [ContinuousLinearMap.adjoint_adjoint] at h
  exact ⟨h.summable, h.tsum_eq.trans_le ((hs.tsum_le_tsum hLe hAdj.summable).trans_eq hAdj.tsum_eq)⟩

abbrev componentHilbert (J : Type) [Fintype J] : Hilbert where
  E := ComponentSpace J
  separable := by
    let : TopologicalSpace.SeparableSpace Spatial := PressureFourierThreshold.ambientSpace.separable
    exact (PiLp.homeomorph 2 (fun _ : J => Spatial)).symm.isQuotientMap.separableSpace

/-- The same Fourier read on each polarization of a finite component sum. -/
def componentRead {J : Type} [Fintype J] (T : Spatial →L[ℂ] Spatial) : Op (componentHilbert J) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => Spatial)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => T.comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => Spatial) j))

theorem componentRead_norm {J : Type} [Fintype J] (T : Spatial →L[ℂ] Spatial)
    (hT : ‖T‖ ≤ 1) : ‖componentRead (J := J) T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖T (v j)‖ ≤ ‖v j‖
  simpa only [one_mul] using T.le_of_opNorm_le hT (v j)

/-- The exact scalar trace multiplies by the number of components before
screening, and any subsequent compression costs at most that upper bound. -/
theorem componentRead_trace {J ι : Type} [Fintype J] [DecidableEq J]
    (b : HilbertBasis ι ℂ Spatial) (T : Spatial →L[ℂ] Spatial)
    (hT : Summable (fun i => ‖T (b i)‖ ^ 2))
    (P : Op (componentHilbert J)) (hP : ‖P‖ ≤ 1) :
    Summable (fun i => ‖((componentRead T).comp P) (componentBasis b i)‖ ^ 2) ∧
      (∑' i, ‖((componentRead T).comp P) (componentBasis b i)‖ ^ 2) ≤
        (Fintype.card J : ℝ) * ∑' i, ‖T (b i)‖ ^ 2 := by
  have hSingle (i : J × ι) : componentRead T (componentBasis b i) =
      (PiLp.single 2 i.1 (T (b i.2)) : ComponentSpace J) := by
    rw [PressureFillingWeylHilbert.componentBasis_apply]
    apply PiLp.ext
    intro j
    change T ((PiLp.single 2 i.1 (b i.2) : ComponentSpace J) j) = _
    by_cases h : j = i.1
    · subst j
      simp only [PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne 2 h, PiLp.single_eq_of_ne 2 h, map_zero]
  have hNorm (i : J × ι) : ‖componentRead T (componentBasis b i)‖ ^ 2 = ‖T (b i.2)‖ ^ 2 := by
    rw [hSingle, PiLp.norm_single]
  have hs : Summable (fun i : J × ι => ‖T (b i.2)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun _ => hT, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  obtain ⟨hSum, hTrace⟩ :=
    trace_comp_contraction (K := componentHilbert J) (componentBasis b) (componentRead T) P hP
      (hs.congr fun i => (hNorm i).symm)
  refine ⟨hSum, hTrace.trans_eq ((tsum_congr hNorm).trans ?_)⟩
  calc
    (∑' i : J × ι, ‖T (b i.2)‖ ^ 2) = ∑' _ : J, ∑' i, ‖T (b i)‖ ^ 2 :=
      hs.tsum_prod' (fun _ => hT)
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open PressureFourierThreshold (ambientSpace bandInclusion bandInclusion_support)
open PressureFillingSemiclassical (exteriorProjection)
open private bandComplement from QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
open private exterior_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

/-- Exact position collar after inverse angular Fourier transform of the
sharp momentum envelope. A smooth frequency taper may be composed inside this envelope. -/
def sharpAngularRead {s : Set Space3} (hs : MeasurableSet s)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1) : Op ambientSpace :=
  (interiorRead (bandInclusion s hs) hm hm₁).comp (bandInclusion s hs).toContinuousLinearMap.adjoint

theorem sharpAngularRead_norm {s : Set Space3} (hs : MeasurableSet s)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1) :
    ‖sharpAngularRead hs hm hm₁‖ ≤ 1 := by
  have hV : ‖(bandInclusion s hs).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (bandInclusion s hs).norm_toContinuousLinearMap_le
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (interiorRead_contraction (bandInclusion s hs) hm hm₁) hV
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem sharpAngularRead_trace {ι : Type} (b : HilbertBasis ι ℂ FourierLp)
    {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : volume s < ∞) (hν : volume t < ∞)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    Summable (fun i => ‖sharpAngularRead hs hm hm₁ (b i)‖ ^ 2) ∧
      (∑' i, ‖sharpAngularRead hs hm hm₁ (b i)‖ ^ 2) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal := by
  let V := bandInclusion s hs
  let row (q : Space3) := V (interiorRow V hs hμ m q)
  have hRow (v : ambientSpace.E) :
      ⇑(show FourierLp from sharpAngularRead hs hm hm₁ v) =ᵐ[volume] fun q => ⟪row q, v⟫_ℂ := by
    filter_upwards [interiorRead_row V hs hμ (bandInclusion_support s hs) hm hm₁
      (V.toContinuousLinearMap.adjoint v)] with q hq
    have hPair := V.toContinuousLinearMap.adjoint_inner_right (interiorRow V hs hμ m q) v
    exact hq.trans hPair
  have hNorm (q : Space3) : ‖row q‖ = ‖interiorRow V hs hμ m q‖ := V.norm_map _
  obtain ⟨hi, hv⟩ := interiorRow_integral V hs ht hμ hν (bandInclusion_support s hs) hm hm₁ hMask
  have hi' : Integrable (fun q => ‖row q‖ ^ 2) := by simpa only [hNorm] using hi
  obtain ⟨hSum, hTrace⟩ := phase_volume_trace_of_rows (H := ambientSpace)
    (sharpAngularRead hs hm hm₁) row hRow hi' b
  have hIntegral : (∫ q, ‖row q‖ ^ 2) = (∫ q, ‖interiorRow V hs hμ m q‖ ^ 2) :=
    integral_congr_ae (ae_of_all _ fun q => congrArg (fun y : ℝ => y ^ 2) (hNorm q))
  exact ⟨hSum, hTrace.trans (hIntegral ▸ hv)⟩

/-- On the full spin sum one can use the exact angular read with a physical
contractive frequency and species gate. The cubic estimate is uniform in
that gate, including the transverse projection when composed with the taper. -/
theorem screenedAngularRead_trace {J ι : Type} [Fintype J] [DecidableEq J]
    (b : HilbertBasis ι ℂ FourierLp) {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : volume s < ∞) (hν : volume t < ∞)
    {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0)
    (P : Op (componentHilbert J)) (hP : ‖P‖ ≤ 1) :
    let A := (componentRead (sharpAngularRead hs hm hm₁)).comp P
    ‖A‖ ≤ 1 ∧ Summable (fun i => ‖A (componentBasis b i)‖ ^ 2) ∧
      (∑' i, ‖A (componentBasis b i)‖ ^ 2) ≤
        (Fintype.card J : ℝ) * ((((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal) := by
  let T := sharpAngularRead hs hm hm₁
  have hT := sharpAngularRead_norm hs hm hm₁
  obtain ⟨hSum, hTrace⟩ := sharpAngularRead_trace b hs ht hμ hν hm hm₁ hMask
  obtain ⟨hSum', hTrace'⟩ := componentRead_trace b T hSum P hP
  refine ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (componentRead_norm T hT) hP (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)),
    hSum', hTrace'.trans (mul_le_mul_of_nonneg_left hTrace (Nat.cast_nonneg _))⟩

private theorem bandProjection_fixed {s : Set Space3} (hs : MeasurableSet s) (v : FourierLp)
    (hv : ∀ᵐ p ∂volume, p ∉ s → v p = 0) :
    bandInclusion s hs ((bandInclusion s hs).toContinuousLinearMap.adjoint v) = v := by
  let V := bandInclusion s hs
  have hSupp : bandComplement s hs v = 0 := by
    apply Lp.ext
    filter_upwards [multiply_ae (measurable_const.indicator hs.compl)
      (m := sᶜ.indicator (fun _ => (1 : ℂ)))
      (fun p => by by_cases hp : p ∈ s <;> simp [hp]) v,
      Lp.coeFn_zero ℂ 2 (volume : Measure Space3), hv] with p h hZero hOutside
    change multiply _ _ v p = _
    rw [h, hZero]
    by_cases hp : p ∈ s <;> simp [hp, hOutside]
  let u : (PressureFourierThreshold.bandSpace s hs).E := ⟨v, hSupp⟩
  have hu : V u = v := rfl
  have hId : V.toContinuousLinearMap.adjoint.comp V.toContinuousLinearMap =
      1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self V.toContinuousLinearMap).mp V.norm_map
  have hu' : V.toContinuousLinearMap.adjoint (V u) = u :=
    congrArg (fun T : Op (PressureFourierThreshold.bandSpace s hs) => T u) hId
  change V (V.toContinuousLinearMap.adjoint v) = v
  rw [← hu, hu']

private theorem spatial_defect (v : FourierLp) {r : ℝ} {m : Space3 → ℂ}
    (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hInner : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1) :
    ‖v‖ ^ 2 - ‖multiply hm hm₁ v‖ ^ 2 ≤ ‖exteriorProjection r v‖ ^ 2 := by
  have h₂ (u : FourierLp) : Integrable (fun x => ‖u x‖ ^ 2) := by
    exact (Lp.memLp u).integrable_norm_pow (by decide)
  have hnorm (u : FourierLp) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp u)
  rw [hnorm, hnorm, hnorm, ← integral_sub (h₂ v) (h₂ (multiply hm hm₁ v))]
  apply integral_mono_ae ((h₂ v).sub (h₂ (multiply hm hm₁ v))) (h₂ (exteriorProjection r v))
  filter_upwards [multiply_ae hm hm₁ v, exterior_ae r v, hInner] with x hMul hExt hIn
  change ‖v x‖ ^ 2 - ‖multiply hm hm₁ v x‖ ^ 2 ≤ ‖exteriorProjection r v x‖ ^ 2
  by_cases hx : r ≤ ‖x‖
  · rw [hExt, indicator_of_mem (show x ∈ {y : Space3 | r ≤ ‖y‖} from hx)]
    exact sub_le_self _ (sq_nonneg _)
  · rw [hMul, hIn (lt_of_not_ge hx), one_mul, sub_self, hExt,
      indicator_of_notMem (show x ∉ {y : Space3 | r ≤ ‖y‖} from hx), norm_zero]
    positivity

/-- On the working annuli, where the physical frequency and polarization
gate acts as identity, the actual read loses at most the sum of the one-leg
exterior masses. This supplies the coherent short-flight hypothesis. -/
theorem screenedAngularRead_defect {J : Type} [Fintype J]
    {s : Set Space3} (hs : MeasurableSet s) (P : Op (componentHilbert J))
    (v : ComponentSpace J) (hP : P v = v)
    (hSupport : ∀ j, ∀ᵐ p ∂volume, p ∉ s → v j p = 0)
    {r : ℝ} {m : Space3 → ℂ} (hm : Measurable m) (hm₁ : ∀ x, ‖m x‖ ≤ 1)
    (hInner : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1) :
    ‖v‖ ^ 2 - ‖((componentRead (sharpAngularRead hs hm hm₁)).comp P) v‖ ^ 2 ≤
      ∑ j, ‖exteriorProjection r (inverseAngular (v j))‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, hP, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖v j‖ ^ 2 - ‖multiply hm hm₁ (inverseAngular
    (bandInclusion s hs ((bandInclusion s hs).toContinuousLinearMap.adjoint (v j))))‖ ^ 2 ≤ _
  rw [bandProjection_fixed hs (v j) (hSupport j), ← inverseAngular_norm (v j)]
  exact spatial_defect (inverseAngular (v j)) hm hm₁ hInner

open PressureFillingSemiclassical (realMultiplier realMultiplier_ae realMultiplier_norm
  realMultiplier_inner)

/-- Angular synthesis before the final frequency and species gate. The
band projection is the exact sharp envelope of the working annuli. -/
def bandAngularSynthesis {J : Type} [Fintype J] {s : Set Space3}
    (hs : MeasurableSet s) (P : Op (componentHilbert J)) : Op (componentHilbert J) :=
  ((componentRead (inverseAngular.comp ((bandInclusion s hs).toContinuousLinearMap.comp
    (bandInclusion s hs).toContinuousLinearMap.adjoint))).comp P).adjoint

/-- The compact position inverse is an actual label for angular synthesis
followed by the retained frequency and polarization gates. -/
theorem screenedAngularRead_compactLabel {J : Type} [Fintype J]
    {s t : Set Space3} (hs : MeasurableSet s) (P : Op (componentHilbert J))
    {m : Space3 → ℝ} (hm : Measurable m) (hm₁ : ∀ x, |m x| ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0)
    (S : Submodule ℂ (ComponentSpace J)) (L : S →L[ℂ] ComponentSpace J) (hL : ‖L‖ ≤ 2)
    (hInv : ∀ u,
      ((componentRead (sharpAngularRead hs (Complex.continuous_ofReal.measurable.comp hm)
        (fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hm₁ x))).comp P).adjoint
        (L u) = (u : ComponentSpace J)) :
    ∃ F : S →L[ℂ] ComponentSpace J, ‖F‖ ≤ 2 ∧
      (∀ u, bandAngularSynthesis hs P (F u) = (u : ComponentSpace J)) ∧
      ∀ u j, ∀ᵐ x ∂volume, x ∉ t → F u j x = 0 := by
  let M := realMultiplier hm hm₁
  let χ : Op (componentHilbert J) := componentRead M
  let T := bandAngularSynthesis hs P
  have hχsa : IsSelfAdjoint χ := by
    apply LinearMap.IsSymmetric.isSelfAdjoint
    intro v w
    change ⟪χ v, w⟫_ℂ = ⟪v, χ w⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => realMultiplier_inner hm hm₁ (v j) (w j)
  have hEq : multiply (Complex.continuous_ofReal.measurable.comp hm)
      (m := fun x => (m x : ℂ))
      (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hm₁ x) = M := by
    ext1 v
    apply Lp.ext
    exact (multiply_ae _ _ v).trans (realMultiplier_ae hm hm₁ v).symm
  have hFactor : (componentRead (sharpAngularRead hs (Complex.continuous_ofReal.measurable.comp hm)
        (fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hm₁ x))).comp P =
      χ.comp T.adjoint := by
    dsimp only [T, bandAngularSynthesis]
    rw [ContinuousLinearMap.adjoint_adjoint]
    ext1 v
    apply PiLp.ext
    intro j
    change multiply (Complex.continuous_ofReal.measurable.comp hm)
      (fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hm₁ x)
      (inverseAngular
      (bandInclusion s hs ((bandInclusion s hs).toContinuousLinearMap.adjoint (P v j)))) =
      M (inverseAngular
        (bandInclusion s hs ((bandInclusion s hs).toContinuousLinearMap.adjoint (P v j))))
    rw [hEq]
  obtain ⟨F, hF, hRec, hRange⟩ := compactLabel_of_factor (H := componentHilbert J) T χ
    (componentRead_norm M (realMultiplier_norm hm hm₁)) hχsa S L hL
    (by simpa only [hFactor] using hInv)
  refine ⟨F, hF, hRec, ?_⟩
  intro u j
  obtain ⟨v, hv⟩ := hRange u
  rw [← hv]
  filter_upwards [realMultiplier_ae hm hm₁ (v j), hMask] with x hCut hOff hx
  change M (v j) x = 0
  rw [hCut, hOff hx, Complex.ofReal_zero, zero_mul]

omit [CompleteSpace Y] in
/-- A one-leg error uniform on the full input bank gives an operator-norm
estimate for rejecting the common finite local spectral space. -/
theorem rejection_opNorm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : H.E →L[ℂ] Y) (P : Op H) (W : V →L[ℂ] H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hCut : ∀ v, ‖v - P v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2))
    (hDefect : ∀ u, ‖W u‖ ^ 2 - ‖A (W u)‖ ^ 2 ≤ (ε * ‖u‖) ^ 2) :
    ‖((1 : Op H) - P).comp W‖ ≤ Real.sqrt 2 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖W u - P (W u)‖ ≤ (Real.sqrt 2 * ε) * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ 2 * (‖W u‖ ^ 2 - ‖A (W u)‖ ^ 2) := hCut (W u)
    _ ≤ 2 * (ε * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left (hDefect u) (by norm_num)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

open PressureHardExterior (TensorModel tensorPower tensorPower_threshold)

/-- The same rejection constant two holds for the full ordered tensor read
at every degree, including the vacuum degree. -/
theorem tensorHalfThreshold_of_read (T : TensorModel H) (A : H.E →L[ℂ] Y)
    (P : Op H) (hP : IsStarProjection P)
    (hCut : ∀ v, ‖v - P v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) (n : ℕ) :
    tensorPower T (A.adjoint.comp A) n ≤
      (1 / 2 : ℝ) • (1 : Op (T.carrier n)) + (1 / 2 : ℝ) • tensorPower T P n := by
  let G : Op H := A.adjoint.comp A
  let D : Op H := (1 / 2 : ℝ) • (1 : Op H) + (1 / 2 : ℝ) • P - G
  have hG : G.IsPositive := A.isPositive_adjoint_comp_self
  have hOne : IsSelfAdjoint (1 : Op H) := star_one _
  have hScalar := IsSelfAdjoint.all (1 / 2 : ℝ)
  have hD : IsSelfAdjoint D :=
    ((hScalar.smul hOne).add (hScalar.smul hP.isSelfAdjoint)).sub hG.isSelfAdjoint
  have hPos : 0 ≤ D := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hD, fun v => ?_⟩
    let Q : Op H := 1 - P
    have hQ : IsStarProjection Q := hP.one_sub
    have hId : Q * Q = Q := hQ.isIdempotentElem
    have hIdv : Q (Q v) = Q v := congrArg (fun X : Op H => X v) hId
    have hQr : (⟪v, Q v⟫_ℂ).re = ‖v - P v‖ ^ 2 := by
      have he := Q.adjoint_inner_right v (Q v)
      rw [hQ.isSelfAdjoint.adjoint_eq, hIdv] at he
      rw [he]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hNv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hPr : (⟪v, P v⟫_ℂ).re = ‖v‖ ^ 2 - ‖v - P v‖ ^ 2 := by
      change (⟪v, v - P v⟫_ℂ).re = _ at hQr
      rw [inner_sub_right, Complex.sub_re, hNv] at hQr
      linarith
    have hGr : (⟪v, G v⟫_ℂ).re = ‖A v‖ ^ 2 := gram_ray A v
    have hRe : 0 ≤ (⟪v, D v⟫_ℂ).re := by
      change 0 ≤ (⟪v, (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • P v - G v⟫_ℂ).re
      simp only [inner_sub_right, inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_right, Complex.sub_re, Complex.add_re, RCLike.ofReal_eq_complex_ofReal,
        Complex.re_ofReal_mul, hNv, hPr, hGr]
      linarith [hCut v]
    have hs : (⟪D v, v⟫_ℂ).re = (⟪v, D v⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) (D v) v
    exact (show 0 ≤ (⟪D v, v⟫_ℂ).re from le_trans hRe hs.symm.le)
  have hAffine : G ≤ (1 / 2 : ℝ) • (1 : Op H) + (1 / 2 : ℝ) • P := sub_nonneg.mp hPos
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hAffine' : G ≤ (1 / 2 : ℝ) • (1 : Op H) + (1 - 1 / 2 : ℝ) • P := by rwa [hhalf]
  simpa only [hhalf] using tensorPower_threshold T (by constructor <;> norm_num)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hG) hP hAffine' n

end QG.Scalar.Binding.PressureFillingLocalRank
