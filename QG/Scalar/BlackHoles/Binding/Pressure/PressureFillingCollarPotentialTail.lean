import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDifferentialTT
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance

/-! Exterior estimates for the derivatives of the physical Cauchy potentials. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate ContDiff FourierTransform SchwartzMap LineDeriv InnerProductSpace

namespace QG.Scalar.Binding

open PressureFillingDifferentialTT (weightedGate weightedGate_smooth_compact)
open PressureFillingGateExterior (scaledMultiplier_separated)
open PressureFillingOneParticle (physicalAmp momentumAmp)
open PressureFillingSemiclassical (Spatial exteriorProjection)
open PressureFillingWeylHilbert (ComponentSpace momentumMultiplier_exists)
open PressureFillingWeylTraceRemainder (fillingTT_gate HasMomentumMultiplier)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private interior_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical

/-- Physical Cartesian derivative factors in the radian convention. -/
def collarDerivativeSymbol (is : List Axis) (k : Space3) : ℂ :=
  (is.map fun i => Complex.I * (k i : ℂ)).prod

private theorem collarDerivativeSymbol_smooth (is : List Axis) :
    ContDiff ℝ ∞ (collarDerivativeSymbol is) := by
  induction is with
  | nil => exact contDiff_const
  | cons i is ih =>
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)).mul ih

private theorem collarDerivativeSymbol_smul (is : List Axis) (r : ℝ) (k : Space3) :
    collarDerivativeSymbol is (r • k) = (r ^ is.length : ℝ) * collarDerivativeSymbol is k := by
  induction is with
  | nil => simp [collarDerivativeSymbol]
  | cons i is ih =>
    simp only [collarDerivativeSymbol, List.map_cons, List.prod_cons, List.length_cons,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, pow_succ] at ih ⊢
    rw [ih]
    ring

private def collarDerivativeGate (α β d w : ℝ) (is : List Axis) (i j : Component) (k : Space3) :
    ℂ := collarDerivativeSymbol is k * weightedGate α β d w i j k

private theorem collarDerivativeGate_smooth_compact {α β d : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (w : ℝ) (is : List Axis) (i j : Component) :
    ContDiff ℝ ∞ (collarDerivativeGate α β d w is i j) ∧
      HasCompactSupport (collarDerivativeGate α β d w is i j) := by
  have h := weightedGate_smooth_compact hα hβ hd w i j
  exact ⟨(collarDerivativeSymbol_smooth is).mul h.1, h.2.mul_left⟩

/-- Fourier coordinates for a scalar position input in the same length chart
as the Cartesian mode amplitudes. -/
def collarPhysicalFourier (a : ℝ) (v : Spatial) (p : Space3) : ℂ :=
  ((a / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) * (𝓕 v : Spatial) ((a / (2 * Real.pi)) • p)

private theorem collarPhysicalFourier_ae_injective {a : ℝ} (ha : 0 < a) {v u : Spatial}
    (h : collarPhysicalFourier a v =ᵐ[volume] collarPhysicalFourier a u) : v = u := by
  let s := a / (2 * Real.pi)
  have hs : 0 < s := by dsimp [s]; positivity
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
  apply Lp.ext
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hs.ne')).ae h] with p hp
  change ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 v : Spatial) (s • (s⁻¹ • p)) =
    ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 u : Spatial) (s • (s⁻¹ • p)) at hp
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at hp
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne') hp

/-- The physical Fourier profile of the original scalar-plus-TT gate in the
length chart. This is the same expression as the collar-label read. -/
def collarGateProfile (α β d K a : ℝ) (h : ComponentSpace Component) : Amp :=
  fun p i => ∑ j, fillingTT_gate α β d ((a / K) • p) i j * physicalAmp a h p j

private theorem collarDerivativeGate_physical {α β d K a w : ℝ}
    (hK : 0 < K) (ha : 0 < a) (is : List Axis) (i j : Component) (p : Space3) :
    ((K / a) ^ w * (K / a) ^ is.length : ℝ) *
      collarDerivativeGate α β d w is i j ((a / K) • p) =
      collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) * fillingTT_gate α β d ((a / K) • p) i j := by
  let t := a / K
  have ht : 0 < t := div_pos ha hK
  have hr : (‖t • p‖ ^ w : ℝ) = t ^ w * ‖p‖ ^ w := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _)]
  have hInv : ((K / a) ^ w * (K / a) ^ is.length) * (t ^ is.length * t ^ w) = 1 := by
    rw [show K / a = t⁻¹ by exact (inv_div a K).symm, Real.inv_rpow ht.le, inv_pow]
    calc
      _ = ((t ^ w)⁻¹ * t ^ w) * ((t ^ is.length)⁻¹ * t ^ is.length) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne',
          inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), mul_one]
  change (((K / a) ^ w * (K / a) ^ is.length : ℝ) : ℂ) *
    collarDerivativeGate α β d w is i j (t • p) = _
  rw [collarDerivativeGate, collarDerivativeSymbol_smul, weightedGate, hr]
  calc
    _ = ((((K / a) ^ w * (K / a) ^ is.length) * (t ^ is.length * t ^ w) : ℝ) : ℂ) *
        (collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) *
          fillingTT_gate α β d (t • p) i j) := by push_cast; ring
    _ = _ := by rw [hInv, Complex.ofReal_one, one_mul]

private theorem collarInterior_fixed {b : ℝ} (v : Spatial)
    (hv : ∀ᵐ x ∂volume, ¬ ‖x‖ < b → v x = 0) :
    (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b) v = v := by
  apply Lp.ext
  filter_upwards [interior_ae b v, hv] with x hx hzero
  rw [hx]
  by_cases hi : ‖x‖ < b
  · exact Set.indicator_of_mem (show x ∈ {z : Space3 | ‖z‖ < b} from hi) (⇑v)
  · rw [Set.indicator_of_notMem (show x ∉ {z : Space3 | ‖z‖ < b} from hi), hzero hi]

set_option maxHeartbeats 1400000 in
/-- The exact weighted derivative profile produces a rapid exterior bound in
the position chart. The constant is uniform over the collar-supported input,
the positive length and frequency scales, and the Cartesian component. -/
theorem collarWeightedDerivative_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (w : ℝ) (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 0 < K → 0 < a →
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (i : Component) (v : Spatial),
          (collarPhysicalFourier a v =ᵐ[volume] fun p =>
            collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) * collarGateProfile α β d K a h p i) →
          ‖exteriorProjection (b + ρ) v‖ ≤
            ((K / a) ^ w * (K / a) ^ is.length) * (C * (K ^ N)⁻¹ * ‖h‖) := by
  choose C hC hSep using fun i j : Component =>
    scaledMultiplier_separated (collarDerivativeGate_smooth_compact hα hβ hd w is i j).1
      (collarDerivativeGate_smooth_compact hα hβ hd w is i j).2 (b := b) hρ N
  refine ⟨∑ i : Component, ∑ j : Component, C i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j, ?_⟩
  intro K a hK ha h hSupp i v hv
  have hOp (j : Component) : ∃ T : Spatial →L[ℂ] Spatial,
      HasMomentumMultiplier (collarDerivativeGate α β d w is i j) K T := by
    obtain ⟨hs, hc⟩ := collarDerivativeGate_smooth_compact hα hβ hd w is i j
    let m := hc.toSchwartzMap hs
    obtain ⟨T, hT, _⟩ := momentumMultiplier_exists hs.continuous.measurable
      ((norm_nonneg (m 0)).trans (SchwartzMap.norm_le_seminorm ℝ m 0))
      (SchwartzMap.norm_le_seminorm ℝ m) K
    exact ⟨T, hT⟩
  choose T hT using hOp
  let s := a / (2 * Real.pi)
  let c := (K / a) ^ w * (K / a) ^ is.length
  let u := ∑ j : Component, T j (h j)
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have readSum : ((𝓕 ((c : ℂ) • u) : Spatial) : Space3 → ℂ) =ᵐ[volume]
      fun k => ∑ j : Component, (c : ℂ) *
        collarDerivativeGate α β d w is i j (average K k 0) * (𝓕 (h j) : Spatial) k := by
    change ⇑(F ((c : ℂ) • u)) =ᵐ[volume] _
    rw [map_smul, show F u = ∑ j : Component, F (T j (h j)) by exact map_sum F _ _]
    filter_upwards [Lp.coeFn_smul (c : ℂ) (∑ j : Component, F (T j (h j))),
      Lp.coeFn_finsetSum Finset.univ (fun j => F (T j (h j))),
      ae_all_iff.mpr (fun j => hT j (h j))] with k hc' hf hg
    rw [hc']
    change (c : ℂ) * (∑ j : Component, F (T j (h j)) : Spatial) k = _
    rw [hf]
    simp only [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (c : ℂ) * (𝓕 (T j (h j)) : Spatial) k = _
    rw [hg j, mul_assoc]
  have readPhysical : collarPhysicalFourier a ((c : ℂ) • u) =ᵐ[volume] fun p =>
      collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) * collarGateProfile α β d K a h p i := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hs.ne').ae readSum] with p hp
    have hScale : average K (s • p) 0 = (a / K) • p := by
      change (K / (2 * Real.pi))⁻¹ • ((s • p) + (1 / 2 : ℝ) • (0 : Space3)) = _
      rw [smul_zero, add_zero, smul_smul]
      congr 1
      dsimp [s]
      field_simp [hK.ne', Real.pi_ne_zero]
    change (𝓕 ((c : ℂ) • u) : Spatial) (s • p) =
      ∑ j : Component, (c : ℂ) * collarDerivativeGate α β d w is i j (average K (s • p) 0) *
        (𝓕 (h j) : Spatial) (s • p) at hp
    change ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 ((c : ℂ) • u) : Spatial) (s • p) = _
    rw [hp, hScale]
    simp only [c, collarDerivativeGate_physical hK ha, collarGateProfile, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) * fillingTT_gate α β d ((a / K) • p) i j) *
        (𝓕 (h j) : Spatial) (s • p)) =
      collarDerivativeSymbol is p * (‖p‖ ^ w : ℝ) *
        (fillingTT_gate α β d ((a / K) • p) i j *
          (((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 (h j) : Spatial) (s • p)))
    ring
  have hEq : v = (c : ℂ) • u := collarPhysicalFourier_ae_injective ha (hv.trans readPhysical.symm)
  have hTerm (j : Component) : ‖exteriorProjection (b + ρ) (T j (h j))‖ ≤
      (C i j * (K ^ N)⁻¹) * ‖h‖ := by
    let A := (exteriorProjection (b + ρ)).comp
      ((T j).comp (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))
    have hA : ‖A‖ ≤ C i j * (K ^ N)⁻¹ := hSep i j K hK (T j) (hT j)
    have hApply : A (h j) = exteriorProjection (b + ρ) (T j (h j)) := by
      simp only [A, ContinuousLinearMap.comp_apply, collarInterior_fixed (h j) (hSupp j)]
    rw [← hApply]
    exact (A.le_of_opNorm_le hA _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h j)
        (mul_nonneg (hC i j) (inv_nonneg.mpr (pow_nonneg hK.le _))))
  have hRow : ‖exteriorProjection (b + ρ) u‖ ≤
      (∑ i' : Component, ∑ j : Component, C i' j) * (K ^ N)⁻¹ * ‖h‖ := by
    rw [show exteriorProjection (b + ρ) u =
      ∑ j : Component, exteriorProjection (b + ρ) (T j (h j)) by exact map_sum _ _ _]
    calc
      _ ≤ ∑ j : Component, ‖exteriorProjection (b + ρ) (T j (h j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Component, (C i j * (K ^ N)⁻¹) * ‖h‖ :=
        Finset.sum_le_sum fun j _ => hTerm j
      _ = (∑ j : Component, C i j) * (K ^ N)⁻¹ * ‖h‖ := by simp only [Finset.sum_mul]
      _ ≤ _ := by
        have hRowSum : (∑ j : Component, C i j) ≤ ∑ i' : Component, ∑ j : Component, C i' j :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => hC i' j)
            (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hRowSum (inv_nonneg.mpr (pow_nonneg hK.le _))) (norm_nonneg _)
  rw [hEq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hRow hc

open private complexify transformSchwartz_formula frequencyScale fourierFactor
  from QG.Boson.Labels.Fourier

/-- Spatial Cartesian derivatives of the real inverse-weighted test. -/
def collarTestDerivative : List Axis → Test → Test
  | [], q => q
  | i :: is, q => ∂_{axis i} (collarTestDerivative is q)

theorem transformSchwartz_collarTestDerivative (is : List Axis) (q : Test) (p : Space3) :
    transformSchwartz (collarTestDerivative is q) p =
      collarDerivativeSymbol is p * transformSchwartz q p := by
  induction is with
  | nil => simp [collarTestDerivative, collarDerivativeSymbol]
  | cons i is ih =>
    rw [collarTestDerivative, transformSchwartz_lineDeriv, ih]
    simp only [collarDerivativeSymbol, List.map_cons, List.prod_cons, mul_assoc]

private def positionScaleEquiv {a : ℝ} (ha : 0 < a) : Space3 ≃L[ℝ] Space3 :=
  Units.mk0 a ha.ne' • ContinuousLinearEquiv.refl ℝ Space3

/-- Write an actual real potential in the original normalized position chart. -/
def collarPositionTest {a : ℝ} (ha : 0 < a) (q : Test) : 𝓢(Space3, ℂ) :=
  (a ^ (3 / 2 : ℝ)) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (positionScaleEquiv ha) (complexify q)

theorem collarPositionTest_apply {a : ℝ} (ha : 0 < a) (q : Test) (x : Space3) :
    collarPositionTest ha q x = (a ^ (3 / 2 : ℝ) : ℝ) * (q (a • x) : ℂ) := rfl

private theorem fourier_pullback_smul {a : ℝ} (ha : 0 < a) (f : Space3 → ℂ) (ξ : Space3) :
    (𝓕 (fun x : Space3 => f (a • x))) ξ = (a ^ 3)⁻¹ • (𝓕 f) (a⁻¹ • ξ) := by
  let g (x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x, a⁻¹ • ξ⟫_ℝ) * Complex.I) • f x
  rw [Real.fourier_eq', Real.fourier_eq']
  calc
    _ = ∫ x, g (a • x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      have he : ⟪a • x, a⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ ha.ne', one_mul]
      simp only [g, he]
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le)]
      simp only [finrank_euclideanSpace_fin]
      rfl

/-- The normalized physical position pullback has exactly the physical
Fourier transform of the original real potential. -/
theorem collarPhysicalFourier_positionTest {a : ℝ} (ha : 0 < a) (q : Test) :
    collarPhysicalFourier a ((collarPositionTest ha q).toLp 2 volume) =ᵐ[volume]
      (transformSchwartz q : Space3 → ℂ) := by
  let s := a / (2 * Real.pi)
  let Q := collarPositionTest ha q
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs : 0 < s := div_pos ha hπ
  have hScale (p : Space3) : a⁻¹ • (s • p) = frequencyScale⁻¹ • p := by
    rw [smul_smul]
    congr 1
    dsimp [s, frequencyScale]
    field_simp [ha.ne', Real.pi_ne_zero]
  have hFactor : (s ^ (3 / 2 : ℝ)) * (a ^ (3 / 2 : ℝ)) * (a ^ (3 : ℕ))⁻¹ = fourierFactor := by
    have hp : a ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) = a ^ (3 : ℕ) := by
      rw [← Real.rpow_add ha, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
      exact Real.rpow_natCast a 3
    dsimp [s, fourierFactor, frequencyScale]
    rw [Real.div_rpow ha.le hπ.le, div_eq_mul_inv,
      show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hπ.le]
    calc
      _ = (a ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ)) * (a ^ (3 : ℕ))⁻¹ *
          ((2 * Real.pi) ^ (3 / 2 : ℝ))⁻¹ := by ring
      _ = _ := by rw [hp, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have hQ (p : Space3) : (𝓕 Q) (s • p) =
      ((a ^ (3 / 2 : ℝ) : ℝ) * (a ^ (3 : ℕ))⁻¹ : ℝ) •
        (𝓕 (complexify q)) (frequencyScale⁻¹ • p) := by
    rw [show Q = collarPositionTest ha q from rfl, collarPositionTest, FourierTransform.fourier_smul]
    change (a ^ (3 / 2 : ℝ) : ℝ) •
      (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (positionScaleEquiv ha) (complexify q)))
        (s • p) = _
    rw [SchwartzMap.fourier_coe]
    change (a ^ (3 / 2 : ℝ) : ℝ) •
      (𝓕 (fun x : Space3 => (complexify q) (a • x))) (s • p) = _
    rw [fourier_pullback_smul ha, hScale, smul_smul, ← SchwartzMap.fourier_coe]
  change (fun p => ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
    (𝓕 (Q.toLp 2 volume) : Spatial) (s • p)) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hs.ne').ae
    ((𝓕 Q).coeFn_toLp 2 volume)] with p hp
  change ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((𝓕 Q).toLp 2 volume) (s • p) =
    transformSchwartz q p
  rw [hp, hQ, transformSchwartz_formula, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have hFactor' : (s ^ (3 / 2 : ℝ)) * ((a ^ (3 / 2 : ℝ)) * (a ^ (3 : ℕ))⁻¹) = fourierFactor := by
    rw [← mul_assoc, hFactor]
  rw [hFactor']

/-- Rapid leakage of the chart pullback of the actual physical derivative,
given the inverse-Cauchy Fourier profile of its test. -/
theorem collarWeightedTestDerivative_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (w : ℝ) (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 0 < K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (i : Component) (q : Test),
          ((transformSchwartz q : Space3 → ℂ) =ᵐ[volume] fun p =>
            (‖p‖ ^ w : ℝ) * collarGateProfile α β d K a h p i) →
          ‖exteriorProjection (b + ρ) ((collarPositionTest ha (collarTestDerivative is q)).toLp 2 volume)‖ ≤
            ((K / a) ^ w * (K / a) ^ is.length) * (C * (K ^ N)⁻¹ * ‖h‖) := by
  obtain ⟨C, hC, hTail⟩ := collarWeightedDerivative_tail (b := b) hα hβ hd hρ w is N
  refine ⟨C, hC, fun K a hK ha h hSupp i q hq => hTail K a hK ha h hSupp i _ ?_⟩
  refine (collarPhysicalFourier_positionTest ha (collarTestDerivative is q)).trans ?_
  filter_upwards [hq] with p hp
  rw [transformSchwartz_collarTestDerivative, hp, mul_assoc]

open PressureFillingGateCovariance (componentRealMate componentRealMate_apply componentRealMate_norm
  fourier_positionConjugation_ae fillingTT_gate_reflection)
open private physicalAmp_add physicalAmp_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
open private positionConjugation_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
open private cauchyPart from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse

private def collarRealInput (z : ℂ) (h : ComponentSpace Component) : ComponentSpace Component :=
  (z / 2) • h + conj (z / 2) • componentRealMate h

private theorem collarRealInput_norm (z : ℂ) (h : ComponentSpace Component) :
    ‖collarRealInput z h‖ ≤ ‖z‖ * ‖h‖ := by
  unfold collarRealInput
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Complex.norm_conj, componentRealMate_norm, norm_div]
  norm_num
  ring

private theorem collarRealInput_support {b : ℝ} (z : ℂ) (h : ComponentSpace Component)
    (hSupp : ∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) (j : Component) :
    ∀ᵐ x ∂volume, ¬ ‖x‖ < b → collarRealInput z h j x = 0 := by
  let v := (z / 2) • h j
  let u := conj (z / 2) • componentRealMate h j
  have hm : (componentRealMate h j : Space3 → ℂ) =ᵐ[volume] fun x => conj (h j x) := by
    rw [componentRealMate_apply]
    exact positionConjugation_ae _
  change ∀ᵐ x ∂volume, ¬ ‖x‖ < b → (v + u : Spatial) x = 0
  filter_upwards [Lp.coeFn_add v u, Lp.coeFn_smul (z / 2) (h j),
    Lp.coeFn_smul (conj (z / 2)) (componentRealMate h j), hm, hSupp j] with x hAdd hv hu hm' hx hOff
  rw [hAdd]
  change v x + u x = 0
  change v x = (z / 2) * h j x at hv
  change u x = conj (z / 2) * componentRealMate h j x at hu
  rw [hv, hu, hm', hx hOff]
  simp

private theorem collarPhysicalAmp_mate {a : ℝ} (ha : 0 < a) (h : ComponentSpace Component) :
    physicalAmp a (componentRealMate h) =ᵐ[volume] realMate (physicalAmp a h) := by
  let s := a / (2 * Real.pi)
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have hConj (j : Component) :
      (𝓕 (componentRealMate h j) : Spatial) =ᵐ[volume] fun x => conj ((𝓕 (h j) : Spatial) (-x)) := by
    rw [componentRealMate_apply]
    exact fourier_positionConjugation_ae _
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hs).ae
    (ae_all_iff.mpr hConj)] with p hp
  funext j
  change ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 (componentRealMate h j) : Spatial) (s • p) =
    conj (((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (𝓕 (h j) : Spatial) (s • (-p)))
  rw [hp j, smul_neg, map_mul, Complex.conj_ofReal]

private theorem collarGateProfile_mate {α β d K a : ℝ} (ha : 0 < a)
    (h : ComponentSpace Component) :
    collarGateProfile α β d K a (componentRealMate h) =ᵐ[volume]
      realMate (collarGateProfile α β d K a h) := by
  filter_upwards [collarPhysicalAmp_mate ha h] with p hp
  funext i
  simp only [collarGateProfile, hp, realMate, map_sum, map_mul, smul_neg, fillingTT_gate_reflection]

private theorem collarGateProfile_linear {α β d K a : ℝ} (ha : 0 < a) (c e : ℂ)
    (h g : ComponentSpace Component) :
    collarGateProfile α β d K a (c • h + e • g) =ᵐ[volume]
      c • collarGateProfile α β d K a h + e • collarGateProfile α β d K a g := by
  filter_upwards [physicalAmp_add ha (c • h) (e • g), physicalAmp_smul ha c h,
    physicalAmp_smul ha e g] with p hp hc he
  funext i
  simp only [collarGateProfile, hp, hc, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

private theorem collarGateProfile_cauchyInput {α β d K a : ℝ} (ha : 0 < a)
    (momentum : Bool) (z : ℂ) (h : ComponentSpace Component) :
    let c := if momentum then -Complex.I * z else z
    collarGateProfile α β d K a (collarRealInput c h) =ᵐ[volume]
      cauchyPart momentum (z • collarGateProfile α β d K a h) := by
  intro c
  filter_upwards [collarGateProfile_linear (α := α) (β := β) (d := d) (K := K)
      ha (c / 2) (conj (c / 2)) h (componentRealMate h),
    collarGateProfile_mate (α := α) (β := β) (d := d) (K := K) ha h] with p hp hm
  funext i
  rw [collarRealInput, hp, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hm]
  cases momentum <;>
    simp only [c, cauchyPart, realMate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
      ite_false, ite_true, map_div₀, map_ofNat, map_mul, map_neg, Complex.conj_I] <;> ring

/-- Both Cauchy quadratures, including the imaginary multiple of the mode,
retain the same rapid derivative bounds after reflected real-mate
symmetrization. The complex prefactor can also include the Cauchy normalization. -/
theorem collarCauchyTestDerivative_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (w : ℝ) (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 0 < K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (momentum : Bool) (z : ℂ) (i : Component) (q : Test),
          ((transformSchwartz q : Space3 → ℂ) =ᵐ[volume] fun p =>
            (‖p‖ ^ w : ℝ) * cauchyPart momentum (z • collarGateProfile α β d K a h) p i) →
          ‖exteriorProjection (b + ρ) ((collarPositionTest ha (collarTestDerivative is q)).toLp 2 volume)‖ ≤
            ((K / a) ^ w * (K / a) ^ is.length) * (C * (K ^ N)⁻¹ * (‖z‖ * ‖h‖)) := by
  obtain ⟨C, hC, hTail⟩ := collarWeightedTestDerivative_tail (b := b) hα hβ hd hρ w is N
  refine ⟨C, hC, ?_⟩
  intro K a hK ha h hSupp momentum z i q hq
  let c := if momentum then -Complex.I * z else z
  let u := collarRealInput c h
  have hRead : (transformSchwartz q : Space3 → ℂ) =ᵐ[volume]
      fun p => (‖p‖ ^ w : ℝ) * collarGateProfile α β d K a u p i := by
    filter_upwards [hq, collarGateProfile_cauchyInput (α := α) (β := β) (d := d)
      (K := K) ha momentum z h] with p hp he
    change transformSchwartz q p = _ at hp ⊢
    rw [hp, show collarGateProfile α β d K a u p i =
      cauchyPart momentum (z • collarGateProfile α β d K a h) p i from congrFun he i]
  have hNorm : ‖u‖ ≤ ‖z‖ * ‖h‖ := by
    refine (collarRealInput_norm c h).trans_eq ?_
    have hc : ‖c‖ = ‖z‖ := by cases momentum <;> simp [c, Complex.norm_I]
    rw [hc]
  refine (hTail K a hK ha u (collarRealInput_support c h hSupp) i q hRead).trans ?_
  gcongr

end QG.Scalar.Binding
