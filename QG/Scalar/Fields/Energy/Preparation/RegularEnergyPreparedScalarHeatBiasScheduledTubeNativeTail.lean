import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeSpatialTail
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFourierPrice

/-! Spatial tails of the fixed annular probe on the actual native reference. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open private scalar_probe_pair_fourier from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private sliceProfile physicalEnergy physicalEnergy_eq flux flux_on_ray native_normalization
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private velocity_contDiff_orders position_contDiff_orders
  from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

private def scheduledTube_probe_multiplier (p : Amp) (i : Option Axis) (k : Space3) : ℂ :=
  (conj (p k sc) * ((Real.sqrt ‖k‖)⁻¹ : ℝ)) * (i.elim 1 fun j => (flux j k : ℂ))

private theorem scheduledTube_probe_multiplier_smooth {p : Amp} (hp : Annular p) (i : Option Axis) :
    ContDiff ℝ ∞ (scheduledTube_probe_multiplier p i) ∧
      HasCompactSupport (scheduledTube_probe_multiplier p i) := by
  obtain ⟨lo, hi, hlo, _, hSupp⟩ := hp.2.2
  have hProbe : ContDiff ℝ ∞ (fun k => p k sc) := contDiff_infty.mpr (hp.2.1 sc)
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(continuous_norm.continuousAt (x := (0 : Space3))).eventually
        (Iio_mem_nhds (show ‖(0 : Space3)‖ < lo by simpa))] with k hk
      simp [scheduledTube_probe_multiplier, hSupp k (fun h => hk.not_ge h.1)]
    · have hn : ContDiffAt ℝ ∞ (fun u : Space3 => ‖u‖) k := contDiffAt_norm ℝ hk
      have hw : ContDiffAt ℝ ∞ (fun u : Space3 => (Real.sqrt ‖u‖)⁻¹) k :=
        (hn.sqrt (norm_ne_zero_iff.mpr hk)).inv (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
      have hbase := (Complex.conjCLE.contDiff.comp hProbe).contDiffAt.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp k hw)
      cases i with
      | none => exact hbase.mul contDiffAt_const
      | some j =>
        have hq : ContDiffAt ℝ ∞ (fun u : Space3 => flux j u) k :=
          (EuclideanSpace.proj j).contDiff.contDiffAt.div hn (norm_ne_zero_iff.mpr hk)
        exact hbase.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k hq)
  · refine (isCompact_closedBall (0 : Space3) hi).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    intro k hk
    apply mem_closedBall_zero_iff.mpr
    by_contra hh
    exact hk (by simp [scheduledTube_probe_multiplier, hSupp k (fun h => hh h.2)])

private theorem scheduledTube_slice_price {y : Amp} (hy : SmoothEnergy y) {B : ℝ}
    (h₀ : decay y 0 B) (h₁ : decay y 1 B) (i : Option Axis) :
    let f (x : Space3) : ℂ := sliceProfile y i x
    Integrable f ∧ ∀ x, (1 + ‖x‖) ^ 2 * ‖f x‖ ≤ 2 * B := by
  intro f
  have hCont : Continuous f := by
    apply Complex.continuous_ofReal.comp
    cases i with
    | none => exact (velocity_contDiff_orders hy sc 0).continuous
    | some j =>
      exact (((position_contDiff_orders hy sc 1).fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiff_const).continuous
  have hPoint (x : Space3) : ‖f x‖ * bracket x ^ 4 ≤ B := by
    change ‖(sliceProfile y i x : ℂ)‖ * bracket x ^ 4 ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hb : 0 ≤ bracket x := by unfold bracket; positivity
    cases i with
    | none =>
      exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg (position y sc x)) (pow_nonneg hb 3))).trans
        (h₀ x [] rfl)
    | some j =>
      exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg (partialD (velocity y sc) j x))
        (pow_nonneg hb 5))).trans (h₁ x [j] rfl)
  constructor
  · apply (radialDecayWeight_integrable.const_mul B).mono' hCont.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [radialDecayWeight, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by unfold bracket; positivity)).mpr (hPoint x)
  · intro x
    have hW : (1 + ‖x‖) ^ 2 ≤ 2 * bracket x ^ 4 := by
      have hEq : bracket x ^ 4 = (1 + ‖x‖ ^ 2) ^ 2 := by
        rw [bracket, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hEq]
      nlinarith only [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ ^ 2), sq_nonneg ‖x‖]
    calc
      _ ≤ (2 * bracket x ^ 4) * ‖f x‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)
      _ = 2 * (‖f x‖ * bracket x ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPoint x) (by norm_num)

private theorem scheduledTube_fourier_sub_sum {ι : Type*} [Fintype ι]
    (h : Space3 → ℂ) (g : ι → Space3 → ℂ) (hh : Integrable h) (hg : ∀ i, Integrable (g i))
    (c : ℂ) (w : Space3) :
    𝓕 (fun k => c * (h k - ∑ i, g i k)) w =
      c * (𝓕 h w - ∑ i, 𝓕 (g i) w) := by
  let s (k : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪k, w⟫_ℝ) * Complex.I)
  have hs : Continuous s := by dsimp only [s]; fun_prop
  have hI (u : Space3 → ℂ) (hu : Integrable u) : Integrable (fun k => s k * u k) := by
    apply hu.norm.mono' (hs.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact .of_forall fun k => by
      change ‖Complex.exp (↑(-2 * Real.pi * ⟪k, w⟫_ℝ) * Complex.I) * u k‖ ≤ ‖u k‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [Real.fourier_eq', smul_eq_mul]
  change (∫ k, s k * (c * (h k - ∑ i, g i k))) =
    c * ((∫ k, s k * h k) - ∑ i, ∫ k, s k * g i k)
  rw [← integral_finsetSum _ (fun i _ => hI _ (hg i)),
    ← integral_sub (hI _ hh) (integrable_finsetSum _ fun i _ => hI _ (hg i)),
    ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun k => by
    change s k * (c * (h k - ∑ i, g i k)) = c * (s k * h k - ∑ i, s k * g i k)
    rw [← Finset.mul_sum]
    ring

/-- A fixed annular probe on either actual native continuation reference
has a pointwise inverse-square translation tail. The physical Cauchy
slice decay at orders zero and one pays its constant. No momentum
derivative of the fitted amplitude appears. -/
theorem regularHeatScheduledTube_reference_probe_tail {p : Amp} (hp : Annular p) :
    ∃ C ≥ (0 : ℝ), ∀ {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
      (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {B : ℝ}, 0 ≤ B → decay (A.y t) 0 B → decay (A.y t) 1 B →
      ∀ (R : ℝ) (j : ℕ), active R j → ∀ y : Space3,
      ‖y‖ ^ 2 * ‖pairAmp p (scalar (DS.translate y (native R j (A.y t))))‖ ≤ C * B := by
  let M (i : Option Axis) := (scheduledTube_probe_multiplier_smooth hp i).2.toSchwartzMap
    (scheduledTube_probe_multiplier_smooth hp i).1
  let lo := (1 / 4 : ℝ) / angularUnit
  let hi := (4 : ℝ) / angularUnit
  let K (i : Option Axis) := (lo ^ 3)⁻¹ * (max 1 hi) ^ 2 *
    ∫ u, (1 + ‖u‖) ^ 2 * ‖(𝓕 (M i)) u‖
  let N := K none + ∑ i : Axis, K (some i)
  let U := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let E := 16 / Real.sqrt units.hbar * |U| * ‖Complex.I / (Real.sqrt 2 : ℂ)‖
  have hlo : 0 < lo := div_pos (by norm_num) angularUnit_pos
  have hK (i : Option Axis) : 0 ≤ K i := by
    dsimp only [K]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hN : 0 ≤ N := add_nonneg (hK none) (Finset.sum_nonneg fun i _ => hK (some i))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨angularUnit ^ 2 * E * (2 * N), by positivity, ?_⟩
  intro P δ J g A t B hB h₀ h₁ R j hActive y
  let L := R / r j
  let a := L / angularUnit
  let w := angularUnit⁻¹ • y
  let f (i : Option Axis) (x : Space3) : ℂ := sliceProfile (A.y t) i x
  let X (i : Option Axis) (k : Space3) := M i k * 𝓕 (f i) (a • k)
  let α := L ^ 2 / Real.sqrt units.hbar * U
  let c : ℂ := (α : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))
  have hRatio := active_ratio R j hActive
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hRatio.1
  have ha : a ∈ Icc lo hi :=
    ⟨div_le_div_of_nonneg_right hRatio.1 angularUnit_pos.le,
      div_le_div_of_nonneg_right hRatio.2 angularUnit_pos.le⟩
  have hf (i : Option Axis) := scheduledTube_slice_price (A.lift t).2.1 h₀ h₁ i
  have hX (i : Option Axis) : Integrable (X i) := by
    have hF : Continuous (𝓕 (f i)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hf i).1
    have hCM : HasCompactSupport (fun k => M i k) := (scheduledTube_probe_multiplier_smooth hp i).2
    exact ((M i).continuous.mul (hF.comp (continuous_id.const_smul a))).integrable_of_hasCompactSupport
      hCM.mul_right
  have hProd : (fun k => conj (p k sc) * native R j (A.y t) k sc) =ᵐ[volume]
      fun k => c * (X none k - ∑ i : Axis, X (some i) k) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (physicalEnergy_eq A t), Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hEq hk
    have hScale : angularUnit⁻¹ • (L • k) = a • k := by
      rw [smul_smul]
      congr 1
      change angularUnit⁻¹ * L = L / angularUnit
      rw [div_eq_inv_mul]
    have hNorm : native R j (A.y t) k sc =
        (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • physicalEnergy (A.y t) (L • k) :=
      (native_normalization R j _ k hL (norm_pos_iff.mpr hk)).trans (congrArg (fun v : ℂ => _ • v) hEq.symm)
    have hM (i : Option Axis) : M i k = scheduledTube_probe_multiplier p i k := rfl
    change conj (p k sc) * native R j (A.y t) k sc = c * (X none k - ∑ i : Axis, X (some i) k)
    rw [hNorm]
    simp only [physicalEnergy, physicalForward, f, hScale, flux_on_ray _ k hL,
      X, hM, scheduledTube_probe_multiplier, Option.elim, Complex.real_smul, c, α, U,
      Complex.ofReal_mul, Complex.ofReal_div, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hPrice (i : Option Axis) : (1 + ‖w‖) ^ 2 * ‖𝓕 (X i) w‖ ≤ K i * (2 * B) :=
    regularHeatScheduledTube_localized_fourier_tail (M i) (hf i).1 hlo (by positivity)
      (hf i).2 ha w
  have hc : ‖c‖ ≤ E := by
    dsimp only [c, α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ L ^ 2 / Real.sqrt units.hbar)]
    dsimp only [E]
    have hL₂ : L ^ 2 ≤ 16 := (pow_le_pow_left₀ hL.le hRatio.2 2).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hL₂ (Real.sqrt_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hRead := scheduledTube_fourier_sub_sum (X none) (fun i : Axis => X (some i))
    (hX none) (fun i => hX (some i)) c w
  rw [scalar_probe_pair_fourier]
  change ‖y‖ ^ 2 * ‖𝓕 (fun k => conj (p k sc) * native R j (A.y t) k sc) w‖ ≤ _
  rw [Real.fourier_congr_ae hProd, hRead, norm_mul]
  have hSum :
      (1 + ‖w‖) ^ 2 * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖ ≤ N * (2 * B) := by
    calc
      _ ≤ (1 + ‖w‖) ^ 2 * (‖𝓕 (X none) w‖ + ∑ i : Axis, ‖𝓕 (X (some i)) w‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add_right (norm_sum_le _ _) _)) (by positivity)
      _ ≤ _ := by
        dsimp only [N]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        exact add_le_add (hPrice none) (Finset.sum_le_sum fun i _ => hPrice (some i))
  have hW : ‖y‖ ^ 2 ≤ angularUnit ^ 2 * (1 + ‖w‖) ^ 2 := by
    have hEq : ‖y‖ = angularUnit * ‖w‖ := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr angularUnit_pos.le), ← mul_assoc,
        mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
    rw [hEq, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (by positivity)
  calc
    _ ≤ (angularUnit ^ 2 * (1 + ‖w‖) ^ 2) *
        (E * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖) :=
      mul_le_mul hW (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity) (by positivity)
    _ = (angularUnit ^ 2 * E) *
        ((1 + ‖w‖) ^ 2 * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖) := by ring
    _ ≤ (angularUnit ^ 2 * E) * (N * (2 * B)) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
