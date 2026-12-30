import QG.Scalar.Measurements.Area.Focusing.AreaFocusingDensity
import QG.Scalar.Measurements.Area.Focusing.AreaFocus
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
import QG.Geometry.Constraints.StressAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite canonical angular Parseval for the quadratic focusing coefficient. -/

noncomputable section
open MeasureTheory Set Filter Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private band_order from QG.Scalar.Measurements.Area.Focusing.AreaFocus

local instance focusingAngularFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingAngularCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem mode_eq_iff (i j : ModeIndex) :
    i = j ↔ i.type = j.type ∧ i.degree = j.degree ∧ i.component.val = j.component.val := by
  constructor
  · rintro rfl
    simp
  · rcases i with ⟨a, l, p, ha⟩
    rcases j with ⟨b, u, q, hb⟩
    rintro ⟨hab, hlu, hpq⟩
    dsimp at hab hlu hpq
    subst b u
    cases Fin.ext hpq
    rfl

private def scalarMode (H : Harmonics) (j : ModeIndex) (n : Angle) : ℝ :=
  if j.type = .scalar then H.atMode j n.val else 0

private def tensorMode (H : Harmonics) (j : ModeIndex) (n : Angle) : Mat3 :=
  if j.type = .scalar then 0 else tensorHarmonic H j n.val

/-- Evaluate a finite list of scalar coefficients on the canonical sphere. -/
def focusingScalarExpansion (H : Harmonics) (F : Finset ModeIndex)
    (q : ModeIndex → ℝ) (n : Angle) : ℝ :=
  ∑ j ∈ F, q j * scalarMode H j n

/-- Evaluate a finite list in the unit-normalized polar and odd tensor modes. -/
def focusingTensorExpansion (H : Harmonics) (F : Finset ModeIndex)
    (q : ModeIndex → ℝ) (n : Angle) : Mat3 :=
  ∑ j ∈ F, q j • tensorMode H j n

private theorem scalarMode_continuous (H : Harmonics) (i : ModeIndex) :
    Continuous (scalarMode H i) := by
  by_cases hi : i.type = .scalar
  · have he : scalarMode H i = (fun n : Angle => H.atMode i n.val) := by
      funext n
      simp only [scalarMode, hi, ite_true]
    rw [he]
    exact (H.smooth i.degree i.component 0).continuous.comp continuous_subtype_val
  · have he : scalarMode H i = (fun _ : Angle => 0) := by
      funext n
      simp only [scalarMode, hi, ite_false]
    rw [he]
    exact continuous_const

private theorem tensorMode_entry_continuous (H : Harmonics) (j : ModeIndex) (i l : Axis) :
    Continuous (fun n => tensorMode H j n i l) := by
  by_cases hScalar : j.type = .scalar
  · simpa only [tensorMode, hScalar, ite_true, Matrix.zero_apply] using
      (continuous_const : Continuous fun _ : Angle => (0 : ℝ))
  have hD (a b : Axis) :
      Continuous (fun n : Angle => partialD (partialD (H.atMode j) a) b n.val) :=
    (QG.Geometry.partialD_smooth (m := 0)
      (QG.Geometry.partialD_smooth (m := 1) (H.smooth j.degree j.component 2) a) b).continuous.comp
        continuous_subtype_val
  have hCoord (a : Axis) : Continuous (fun n : Angle => n.val a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val
  have hP (a b : Axis) : Continuous (fun n : Angle => Project n.val a b) := by
    have he (n : Angle) : Project n.val a b = (1 : Mat3) a b - n.val a * n.val b := by
      rw [project_as_rank_one n.val (mem_sphere_zero_iff_norm.mp n.property)]
      rfl
    simp_rw [he]
    exact continuous_const.sub ((hCoord a).mul (hCoord b))
  have hT (a b : Axis) : Continuous (fun n : Angle => sphereHess (H.atMode j) n.val a b) := by
    unfold sphereHess TTproject
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hX (a b : Axis) : Continuous (fun n : Angle => crossMatrix n.val a b) := by
    fin_cases a <;> fin_cases b <;> simp [crossMatrix] <;> fun_prop
  simp_rw [tensorMode, ite_eq_right hScalar]
  by_cases hj : j.type = .polar
  · simp only [tensorHarmonic, hj, ite_true, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [tensorHarmonic, hj, ite_false, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul]
    fun_prop

private theorem tensorMode_symm (H : Harmonics) (j : ModeIndex) (n : Angle) :
    (tensorMode H j n)ᵀ = tensorMode H j n := by
  by_cases hScalar : j.type = .scalar
  · simp [tensorMode, hScalar]
  rw [tensorMode, ite_eq_right hScalar]
  by_cases hp : j.type = .polar
  · simp only [tensorHarmonic, hp, ite_true, Matrix.transpose_smul]
    have hT : (sphereHess (H.atMode j) n.val)ᵀ = sphereHess (H.atMode j) n.val :=
      ttproject_transpose n.val (mem_sphere_zero_iff_norm.mp n.property) _
        (cartesianHessian_symm (H.smooth j.degree j.component 2) n.val)
    rw [hT]
  · simp only [tensorHarmonic, hp, ite_false, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose]
    rw [add_comm]

private theorem tensorExpansion_symm (H : Harmonics) (F : Finset ModeIndex)
    (q : ModeIndex → ℝ) (n : Angle) : (focusingTensorExpansion H F q n).IsSymm := by
  change (focusingTensorExpansion H F q n)ᵀ = focusingTensorExpansion H F q n
  simp only [focusingTensorExpansion, Matrix.transpose_sum, Matrix.transpose_smul, tensorMode_symm]

private def focusingModeGram (H : Harmonics) (i j : ModeIndex) (n : Angle) : ℝ :=
  scalarMode H i n * scalarMode H j n + dot3 (tensorMode H i n) (tensorMode H j n)

private theorem focusingModeGram_continuous (H : Harmonics) (i j : ModeIndex) :
    Continuous (focusingModeGram H i j) := by
  apply ((scalarMode_continuous H i).mul (scalarMode_continuous H j)).add
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (tensorMode_entry_continuous H i a b).mul (tensorMode_entry_continuous H j a b)

private theorem focusingModeGram_integral (H : Harmonics) (i j : ModeIndex) :
    (∫ n, focusingModeGram H i j n ∂solid) = if i = j then 1 else 0 := by
  by_cases hi : i.type = .scalar <;> by_cases hj : j.type = .scalar
  · simpa only [focusingModeGram, scalarMode, tensorMode, hi, hj, ite_true, dot3,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Harmonics.atMode,
      mode_eq_iff, true_and] using H.orthogonal i.degree j.degree i.component j.component
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [focusingModeGram, scalarMode, tensorMode, hi, hj, hne, dot3]
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [focusingModeGram, scalarMode, tensorMode, hi, hj, hne, dot3]
  · simpa only [focusingModeGram, scalarMode, tensorMode, hi, hj, ite_false, zero_mul, zero_add,
      mode_eq_iff] using tensorHarmonic_orthogonal H i j hi hj

private theorem dot3_finsetSum_left {ι : Type*} (F : Finset ι) (a : ι → Mat3) (b : Mat3) :
    dot3 (∑ i ∈ F, a i) b = ∑ i ∈ F, dot3 (a i) b := by
  induction F using Finset.induction_on with
  | empty => simp [dot3]
  | insert i F hi ih => simp [Finset.sum_insert hi, QG.Geometry.dot3_add_left, ih]

private theorem dot3_finsetSum_right {ι : Type*} (F : Finset ι) (a : Mat3) (b : ι → Mat3) :
    dot3 a (∑ i ∈ F, b i) = ∑ i ∈ F, dot3 a (b i) := by
  rw [dot3_comm a, dot3_finsetSum_left]
  exact Finset.sum_congr rfl fun i _ => dot3_comm _ _

private theorem kappa_ne_zero (c : Constants) : c.kappa ≠ 0 := by
  unfold Constants.kappa Constants.gamma
  exact (Real.sqrt_pos.2 (by positivity [c.gravity])).ne'

private theorem focusingQuadratic_expansion (c : Constants) (H : Harmonics)
    (F : Finset ModeIndex) (q : ModeIndex → ℝ) (n : Angle) :
    rayFocusingQuadratic c (focusingScalarExpansion H F q n)
        (c.kappa • focusingTensorExpansion H F q n) =
      ∑ i ∈ F, ∑ j ∈ F, (q i * q j) * focusingModeGram H i j n := by
  let T := focusingTensorExpansion H F q n
  have htr := dot3_eq_trace (c.kappa • T) (c.kappa • T)
  have hT : Tᵀ = T := tensorExpansion_symm H F q n
  rw [Matrix.transpose_smul, hT, dot3_scale] at htr
  have hκ : (c.kappa * c.kappa * dot3 T T) / c.kappa^2 = dot3 T T := by
    field_simp [kappa_ne_zero c]
  unfold rayFocusingQuadratic
  change (focusingScalarExpansion H F q n)^2 +
    ((c.kappa • T) * (c.kappa • T)).trace / c.kappa^2 = _
  rw [← htr, hκ, pow_two]
  simp only [T, focusingScalarExpansion, focusingTensorExpansion, Finset.sum_mul,
    Finset.mul_sum, dot3_finsetSum_left, dot3_finsetSum_right, dot3_scale, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold focusingModeGram
    rw [dot3_comm (tensorMode H j n) (tensorMode H i n)]
    ring

/-- Parseval on the original solid-angle measure for the literal quadratic
focusing density. The metric coefficient has the canonical `kappa` factor. -/
theorem rayFocusingQuadratic_integral_of_expansion (c : Constants) (H : Harmonics)
    (F : Finset ModeIndex) (q : ModeIndex → ℝ) :
    (∫ n, rayFocusingQuadratic c (focusingScalarExpansion H F q n)
      (c.kappa • focusingTensorExpansion H F q n) ∂solid) = ∑ j ∈ F, (q j)^2 := by
  have hGram (i j : ModeIndex) : Integrable (fun n => (q i * q j) * focusingModeGram H i j n) solid :=
    (continuous_const.mul (focusingModeGram_continuous H i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [focusingQuadratic_expansion]
  rw [integral_finsetSum F (fun i _ => integrable_finsetSum F (fun j _ => hGram i j))]
  simp_rw [integral_finsetSum F (fun j _ => hGram _ j), integral_const_mul, focusingModeGram_integral]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one, pow_two]
  · intro j _ hji
    simp [Ne.symm hji]
  · exact fun hn => (hn hi).elim

private theorem focusingExpansion_pair (H : Harmonics) (F : Finset ModeIndex)
    (q : ModeIndex → ℝ) (j : ModeIndex) :
    (∫ n, focusingScalarExpansion H F q n * scalarMode H j n +
      dot3 (focusingTensorExpansion H F q n) (tensorMode H j n) ∂solid) =
      if j ∈ F then q j else 0 := by
  have hPair (n : Angle) : focusingScalarExpansion H F q n * scalarMode H j n +
      dot3 (focusingTensorExpansion H F q n) (tensorMode H j n) =
        ∑ i ∈ F, q i * focusingModeGram H i j n := by
    simp only [focusingScalarExpansion, focusingTensorExpansion, Finset.sum_mul, dot3_finsetSum_left,
      ← Finset.sum_add_distrib, focusingModeGram]
    apply Finset.sum_congr rfl
    intro i _
    rw [show tensorMode H j n = (1 : ℝ) • tensorMode H j n by rw [one_smul], dot3_scale]
    simp only [one_smul, mul_one]
    ring
  simp_rw [hPair]
  have hInt (i : ModeIndex) : Integrable (fun n => q i * focusingModeGram H i j n) solid :=
    (continuous_const.mul (focusingModeGram_continuous H i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum F (fun i _ => hInt i)]
  simp_rw [integral_const_mul, focusingModeGram_integral]
  simp [Finset.sum_ite_eq', mul_ite]

/-- On the finite angular span the original scalar read and the original
tensor read divided by `kappa` recover the same modal coefficients. -/
theorem focusingExpansion_read (c : Constants) (H : Harmonics) (F : Finset ModeIndex)
    (q : ModeIndex → ℝ) (s : Function3) (A : Space3 → Mat3) (j : ModeIndex)
    (hs : ∀ n : Angle, s n.val = focusingScalarExpansion H F q n)
    (hA : ∀ n : Angle, A n.val = c.kappa • focusingTensorExpansion H F q n) :
    (if j.type = .scalar then readScalar H j s else readTensor H j A / c.kappa) =
      if j ∈ F then q j else 0 := by
  have h := focusingExpansion_pair H F q j
  by_cases hj : j.type = .scalar
  · rw [ite_eq_left hj]
    unfold readScalar
    simp_rw [hs]
    simpa only [scalarMode, tensorMode, hj, ite_true, dot3, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero] using h
  · rw [ite_eq_right hj]
    unfold readTensor
    have hPoint (n : Angle) :
        dot3 (A n.val) (tensorHarmonic H j n.val) =
          c.kappa * (focusingScalarExpansion H F q n * scalarMode H j n +
            dot3 (focusingTensorExpansion H F q n) (tensorMode H j n)) := by
      rw [hA]
      simp only [scalarMode, tensorMode, hj, ite_false, mul_zero, zero_add]
      exact QG.Geometry.dot3_scale _ _ _
    simp_rw [hPoint]
    rw [integral_const_mul, h, mul_div_cancel_left₀ _ (kappa_ne_zero c)]

private theorem profile_quotient_contDiff (I : Band) {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) : ContDiff ℝ 2 (fun t => Y j t / t) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t = 0
  · subst t
    obtain ⟨K, _, hKI, hK⟩ := hY.1
    have h0 : (0 : ℝ) ∉ tsupport (Y j) := fun hz =>
      (not_lt_of_ge (band_order I).1.le) (hKI (hK j hz)).1
    have he : Y j =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp h0
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with r hr
    change Y j r = 0 at hr
    simp only [hr, zero_div]
  · exact (hY.2.1 j 2).contDiffAt.div contDiffAt_id ht

set_option maxHeartbeats 500000 in
/-- A finite canonical read gives exactly the original quadratic radial
coefficient and its solid-angle identification. The open radial segment
suffices because the endpoints have zero Lebesgue measure. -/
theorem rayFocusingRadial_integral_of_finite_profile (c : Constants) (H : Harmonics)
    (I : Band) (Y : Profile) (hY : smoothList Y I.range) (F : Finset ModeIndex)
    (s : Angle → ℝ → ℝ) (A : Angle → ℝ → Mat3)
    (hOutside : ∀ j ∉ F, EqOn (Y j) 0 (Ioo 0 I.B))
    (hScalar : ∀ n t, t ∈ Ioo 0 I.B →
      s n t = focusingScalarExpansion H F (fun j => deriv (fun r => Y j r / r) t) n)
    (hTensor : ∀ n t, t ∈ Ioo 0 I.B →
      A n t = c.kappa • focusingTensorExpansion H F (fun j => deriv (fun r => Y j r / r) t) n) :
    let G := fun (n : Angle) (t : ℝ) => (I.B-t) * (t * rayFocusingQuadratic c (s n t) (A n t))
    let J := fun n => ∫ t in (0 : ℝ)..I.B, G n t
    (∀ n, IntervalIntegrable (G n) volume 0 I.B) ∧
      Integrable J solid ∧ I.B * (∫ n, J n ∂solid) = focus I Y := by
  intro G J
  have hb : 0 ≤ I.B := ((band_order I).1.trans (band_order I).2).le
  let q (t : ℝ) (j : ModeIndex) := deriv (fun r => Y j r / r) t
  let w (t : ℝ) := (I.B-t) * t
  let V (n : Angle) (t : ℝ) :=
    w t * rayFocusingQuadratic c (focusingScalarExpansion H F (q t) n)
      (c.kappa • focusingTensorExpansion H F (q t) n)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 I.B)
  have hEq (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 I.B) : G n t = V n t := by
    dsimp only [G, V, w, q]
    rw [hScalar n t ht, hTensor n t ht, mul_assoc]
  have hq (j : ModeIndex) : Continuous (fun t => q t j) :=
    (profile_quotient_contDiff I hY j).continuous_deriv (by norm_num)
  have hw : Continuous w := (continuous_const.sub continuous_id).mul continuous_id
  have hV (n : Angle) (t : ℝ) : V n t =
      ∑ i ∈ F, ∑ j ∈ F, (w t * (q t i * q t j)) * focusingModeGram H i j n := by
    simp only [V, focusingQuadratic_expansion, Finset.mul_sum, mul_assoc]
  have hVc (n : Angle) : Continuous (V n) := by
    rw [show V n = _ from funext (hV n)]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hw.mul ((hq i).mul (hq j))).mul continuous_const
  have hVInt : Integrable (Function.uncurry V) (solid.prod μ) := by
    rw [show Function.uncurry V = _ from funext (fun p => hV p.1 p.2)]
    refine integrable_finsetSum F fun i _ => integrable_finsetSum F fun j _ => ?_
    have hR : Integrable (fun t => w t * (q t i * q t j)) μ :=
      ((hw.mul ((hq i).mul (hq j))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hN : Integrable (focusingModeGram H i j) solid :=
      (focusingModeGram_continuous H i j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa only [mul_comm] using hN.mul_prod hR
  have hJ (n : Angle) : J n = ∫ t, V n t ∂μ := by
    rw [show J n = ∫ t in (0 : ℝ)..I.B, G n t from rfl,
      intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (hEq n)
  refine ⟨fun n => ?_, ?_, ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr
    exact (((hVc n).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hEq n t ht).symm) measurableSet_Ioo
  · rw [show J = _ from funext hJ]
    exact hVInt.integral_prod_left
  · have hAng (t : ℝ) : (∫ n, V n t ∂solid) = ∑ j ∈ F, w t * (q t j)^2 := by
      simp only [V, integral_const_mul, rayFocusingQuadratic_integral_of_expansion, Finset.mul_sum]
    have hRad (j : ModeIndex) : Integrable (fun t => w t * (q t j)^2) μ :=
      ((hw.mul ((hq j).pow 2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hOutside' (j : ModeIndex) (hj : j ∉ F) :
        (∫ t in (0 : ℝ)..I.B, I.B * (I.B-t) * t * (q t j)^2) = 0 := by
      rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
      calc
        _ = ∫ _t in Ioo (0 : ℝ) I.B, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          have hz : (fun r => Y j r / r) =ᶠ[𝓝 t] (fun _ => 0) := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
            rw [hOutside j hj hr]
            exact zero_div r
          simp only [q, hz.deriv_eq, deriv_const, zero_pow (by decide : 2 ≠ 0), mul_zero]
        _ = 0 := integral_zero _ _
    rw [show J = _ from funext hJ, integral_integral_swap hVInt]
    simp_rw [hAng]
    rw [integral_finsetSum F (fun j _ => hRad j), Finset.mul_sum]
    unfold focus
    change _ = ∑' j, ∫ t in (0 : ℝ)..I.B, I.B * (I.B-t) * t * (q t j)^2
    rw [tsum_eq_sum hOutside']
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun t => by dsimp [w]; ring

set_option maxHeartbeats 600000 in
/-- If the actual first scalar and shape variations are reconstructed on a
common finite modal span, the matched bundle identifies their coefficients.
The radial derivatives then supply the angular coefficient of the original
quadratic focusing integral. -/
theorem weakBundle_focusing_angular_of_finite_variations {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hY : smoothList Y I.range) (F : Finset ModeIndex) (q : ℝ → ModeIndex → ℝ) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let s₀ := fun (n : Space3) t => deriv (fun a : ℝ => φ a (U a n t)) 0
    let A₀ := fun (n : Space3) t => deriv (fun a : ℝ => shape (g a) (U a) n t) 0
    let G := fun (n : Angle) t => (I.B-t) *
      (t * rayFocusingQuadratic c (deriv (s₀ n.val) t) (deriv (A₀ n.val) t))
    let J := fun n => ∫ t in (0 : ℝ)..I.B, G n t
    (∀ (n : Angle) t, t ∈ Ioo 0 I.B → s₀ n.val t = focusingScalarExpansion H F (q t) n) →
    (∀ (n : Angle) t, t ∈ Ioo 0 I.B → A₀ n.val t = c.kappa • focusingTensorExpansion H F (q t) n) →
    (∀ n, IntervalIntegrable (G n) volume 0 I.B) ∧
      Integrable J solid ∧ I.B * (∫ n, J n ∂solid) = focus I Y := by
  intro y g φ s₀ A₀ G J hScalar hTensor
  have hb : 0 < I.B := (band_order I).1.trans (band_order I).2
  have hCoeff (j : ModeIndex) (t : ℝ) (ht : t ∈ Ioo 0 I.B) :
      Y j t / t = if j ∈ F then q t j else 0 := by
    have hTrace : variationTrace c H g φ U t j = Y j t :=
      (hBundle.2.2 I.B hb).2 t ⟨ht.1, ht.2.le⟩ j
    have hRead := focusingExpansion_read c H F (q t) (fun n => s₀ n t) (fun n => A₀ n t) j
      (fun n => hScalar n t ht) (fun n => hTensor n t ht)
    by_cases hj : j.type = .scalar
    · have hTrace' : t * readScalar H j (fun n => s₀ n t) = Y j t := by
        simpa only [variationTrace, hj, ite_true] using hTrace
      rw [ite_eq_left hj] at hRead
      rw [← hTrace', hRead, mul_div_cancel_left₀ _ ht.1.ne']
    · have hTrace' : t / c.kappa * readTensor H j (fun n => A₀ n t) = Y j t := by
        simpa only [variationTrace, hj, ite_false] using hTrace
      rw [ite_eq_right hj] at hRead
      calc
        Y j t / t = readTensor H j (fun n => A₀ n t) / c.kappa := by
          rw [← hTrace']
          field_simp [kappa_ne_zero c, ht.1.ne']
        _ = _ := hRead
  have hOutside (j : ModeIndex) (hj : j ∉ F) : EqOn (Y j) 0 (Ioo 0 I.B) := by
    intro t ht
    have h := hCoeff j t ht
    rw [ite_eq_right hj] at h
    change Y j t = 0
    simpa only [zero_mul] using (div_eq_iff ht.1.ne').mp h
  have hScalar' (n : Angle) : EqOn (s₀ n.val)
      (fun t => focusingScalarExpansion H F (fun j => Y j t / t) n) (Ioo 0 I.B) := by
    intro t ht
    rw [hScalar n t ht]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hCoeff j t ht, ite_eq_left hj]
  have hTensor' (n : Angle) : EqOn (A₀ n.val)
      (fun t => c.kappa • focusingTensorExpansion H F (fun j => Y j t / t) n) (Ioo 0 I.B) := by
    intro t ht
    rw [hTensor n t ht]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hCoeff j t ht, ite_eq_left hj]
  have hD (j : ModeIndex) (t : ℝ) : HasDerivAt (fun r => Y j r / r)
      (deriv (fun r => Y j r / r) t) t :=
    ((profile_quotient_contDiff I hY j).differentiable (by norm_num) t).hasDerivAt
  refine rayFocusingRadial_integral_of_finite_profile c H I Y hY F
    (fun n t => deriv (s₀ n.val) t) (fun n t => deriv (A₀ n.val) t) hOutside ?_ ?_
  · intro n t ht
    rw [((hScalar' n).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (HasDerivAt.fun_sum (u := F) (fun j _ => (hD j t).mul_const (scalarMode H j n))).deriv
  · intro n t ht
    have hModel := ((HasDerivAt.fun_sum (u := F)
      (fun j _ => (hD j t).smul_const (tensorMode H j n))).const_smul c.kappa).deriv
    exact ((hTensor' n).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq.trans hModel

end QG.Scalar.Laboratory
