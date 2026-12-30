import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRelativeEnergy

/-! Stability of the symmetrized flow at two nested Fourier cutoffs.
The cutoff loss is the tail of the smaller orbit's undivided residual
and the initial data use a common projection. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCut_cut_of_le from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTopTimeSplit
open private norm_sq_le_sum_cylinderSq from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRelativeEnergy

/-- The undivided equation before applying the outer Galerkin projection. -/
def cylinderMatrixCutoffResidual {ι : Type*} [Fintype ι] (Q : ℝ) (m : ℕ)
    (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1) (B : ι → ι → CylinderL1)
    (u v f : ι → CylinderL2) (a : ι) : CylinderL2 :=
  cylinderMatrixRow K A (fun i b => cylinderCutDerivative Q m i (u b)) a +
    f a - cylinderMatrixTimeVariable B v a

/-- Changes of nonlinear coefficients tested against the smaller orbit's
retained rates, together with the change in the unprojected forcing. -/
def cylinderMatrixCutoffForcing {ι : Type*} [Fintype ι] (Q : ℝ) (m : ℕ)
    (K : Axis → ι → ι → ℝ) (Aₙ Aₘ : Axis → ι → ι → CylinderL1)
    (Bₙ Bₘ : ι → ι → CylinderL1) (u v fₙ fₘ : ι → CylinderL2) (a : ι) :
    CylinderL2 :=
  fₙ a - fₘ a +
    (cylinderMatrixRow K Aₙ (fun i b => cylinderCutDerivative Q m i (u b)) a -
      cylinderMatrixRow K Aₘ (fun i b => cylinderCutDerivative Q m i (u b)) a) +
    (cylinderMatrixTimeVariable Bₘ v a - cylinderMatrixTimeVariable Bₙ v a)

private theorem norm_cylinderCut_sub_cylinderCut_le {m n : ℕ} (hmn : m ≤ n) (s : ℕ)
    (w : CylinderL2) {H : ℝ} (hH : 0 ≤ H)
    (hw : eLpNorm (cylinderWeightedMode s (fun l k => w (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal H) :
    ‖cylinderCut n w - cylinderCut m w‖ ≤ ((1 + (m : ℝ)^2)^s)⁻¹ * H := by
  have hp : 0 ≤ ((1 + (m : ℝ)^2)^s)⁻¹ := by positivity
  have h := (enorm_cylinderCut_sub_cylinderCut_le hmn s w).trans (mul_le_mul' le_rfl hw)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hp] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp hH)).mp h

private theorem cylinderCut_matrixRow_eq {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1)
    (w : ι → CylinderL2) (hw : ∀ b, cylinderCut n (w b) = w b) (a : ι) :
    cylinderCut n (cylinderMatrixRow K A (fun i b => cylinderCutDerivative Q n i (w b)) a) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (w b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (w b)) := by
  simp only [cylinderMatrixRow, map_sum, map_add, map_smul, cylinderCut_cutDerivative,
    Finset.sum_add_distrib, hw]
  exact add_comm _ _

private theorem norm_cylinderCut_le (n : ℕ) (x : CylinderL2) : ‖cylinderCut n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using ((cylinderCut n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg x))

/-- A quantitative signed comparison at any two nested cutoffs, with no
cutoff in the exponential. The forcing bound is for the uncompressed
coefficient difference. A single weighted norm of the smaller residual
pays the complete projection error. -/
theorem cylinderMatrixFlow_cutoff_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} (hmn : m ≤ n) (Q : ℝ) (K : Axis → ι → ι → ℝ)
    (hK : ∀ i a b, K i a b = K i b a)
    (Aₙ Aₘ dA : ℝ → Axis → ι → ι → CylinderL1)
    (Bₙ Bₘ dB : ℝ → ι → ι → CylinderL1)
    (uₙ uₘ vₙ vₘ fₙ fₘ : ℝ → ι → CylinderL2)
    {T C L H J : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hJ : 0 ≤ J) (s : ℕ)
    (hNear : ∀ t ∈ Icc (-T) T, (∑ a, ∑ b, ‖Bₙ t a b‖) ≤ 1 / 2)
    (hB : ∀ t ∈ Icc (-T) T, ∀ a b, Bₙ t a b = Bₙ t b a)
    (hRealB : ∀ t ∈ Icc (-T) T, ∀ a b,
      (fun p => Bₙ t a b (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (Bₙ t a b p))
    (hA : ∀ t ∈ Icc (-T) T, ∀ i a b, Aₙ t i a b = Aₙ t i b a)
    (hRealA : ∀ t ∈ Icc (-T) T, ∀ i a b,
      (fun p => Aₙ t i a b (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (Aₙ t i a b p))
    (hdA : ∀ t ∈ Icc (-T) T, ∀ i a b, ⇑(dA t i a b) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (Aₙ t i a b))
    (hdB : ∀ t ∈ Icc (-T) T, ∀ a b, HasDerivAt (fun τ => Bₙ τ a b) (dB t a b) t)
    (hcoeff : ∀ t ∈ Icc (-T) T,
      (∑ a, ∑ b, ‖dB t a b‖) + (∑ i, ∑ a, ∑ b, ‖dA t i a b‖) ≤ C)
    (hUn : ∀ t ∈ Icc (-T) T, ∀ b, cylinderCut n (uₙ t b) = uₙ t b)
    (hUm : ∀ t ∈ Icc (-T) T, ∀ b, cylinderCut m (uₘ t b) = uₘ t b)
    (hVn : ∀ t ∈ Icc (-T) T, ∀ b, cylinderCut n (vₙ t b) = vₙ t b)
    (hVm : ∀ t ∈ Icc (-T) T, ∀ b, cylinderCut m (vₘ t b) = vₘ t b)
    (hun : ∀ t ∈ Icc (-T) T, ∀ a, HasDerivAt (fun τ => uₙ τ a) (vₙ t a) t)
    (hum : ∀ t ∈ Icc (-T) T, ∀ a, HasDerivAt (fun τ => uₘ τ a) (vₘ t a) t)
    (hflowN : ∀ t ∈ Icc (-T) T, ∀ a,
      (∑ b, cylinderMatrixTimeBlock n (Bₙ t) a b (vₙ t b)) =
        cylinderCut n (cylinderMatrixRow K (Aₙ t)
          (fun i b => cylinderCutDerivative Q n i (uₙ t b)) a + fₙ t a))
    (hflowM : ∀ t ∈ Icc (-T) T, ∀ a,
      (∑ b, cylinderMatrixTimeBlock m (Bₘ t) a b (vₘ t b)) =
        cylinderCut m (cylinderMatrixRow K (Aₘ t)
          (fun i b => cylinderCutDerivative Q m i (uₘ t b)) a + fₘ t a))
    (hforce : ∀ t ∈ Icc (-T) T, ∀ a,
      ‖cylinderMatrixCutoffForcing Q m K (Aₙ t) (Aₘ t) (Bₙ t) (Bₘ t)
        (uₘ t) (vₘ t) (fₙ t) (fₘ t) a‖ ≤ L * ‖uₙ t - uₘ t‖)
    (hResidual : ∀ t ∈ Icc (-T) T, ∀ a,
      eLpNorm (cylinderWeightedMode s
        (fun l k => cylinderMatrixCutoffResidual Q m K (Aₘ t) (Bₘ t)
          (uₘ t) (vₘ t) (fₘ t) a (l,k))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal H)
    (u₀ : ι → CylinderL2)
    (hInitial : ∀ a, uₙ 0 a = cylinderCut n (u₀ a) ∧ uₘ 0 a = cylinderCut m (u₀ a))
    (hInitialWeight : ∀ a, eLpNorm (cylinderWeightedMode s (fun l k => u₀ a (l,k))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal J)
    {t : ℝ} (ht : |t| ≤ T) :
    ‖uₙ t - uₘ t‖ ^ 2 ≤
      (2 * ((Fintype.card ι : ℝ) * ((3 / 2) * J^2 + 2 * H^2)) *
        Real.exp ((1 + 2 * (C + 2 * (Fintype.card ι : ℝ) * L^2 + 1)) * |t|)) *
        (((1 + (m : ℝ)^2)^s)⁻¹)^2 := by
  let W (τ : ℝ) := uₙ τ - uₘ τ
  let V (τ : ℝ) := vₙ τ - vₘ τ
  let F τ := cylinderMatrixCutoffForcing Q m K (Aₙ τ) (Aₘ τ) (Bₙ τ) (Bₘ τ)
    (uₘ τ) (vₘ τ) (fₙ τ) (fₘ τ)
  let S τ := cylinderMatrixCutoffResidual Q m K (Aₘ τ) (Bₘ τ) (uₘ τ) (vₘ τ) (fₘ τ)
  let G τ a := cylinderCut n (F τ a) + (cylinderCut n (S τ a) - cylinderCut m (S τ a))
  let δ : ℝ := ((1 + (m : ℝ)^2)^s)⁻¹
  let N : ℝ := Fintype.card ι
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hW (τ : ℝ) (hτ : τ ∈ Icc (-T) T) (a : ι) :
      HasDerivAt (fun r => W r a) (V τ a) τ :=
    (hun τ hτ a).sub (hum τ hτ a)
  have hWcut (τ : ℝ) (hτ : τ ∈ Icc (-T) T) (a : ι) : cylinderCut n (W τ a) = W τ a := by
    have hm : cylinderCut n (uₘ τ a) = uₘ τ a := by
      rw [← hUm τ hτ a, cylinderCut_cut_of_le hmn, hUm τ hτ a]
    simp only [W, Pi.sub_apply, map_sub, hUn τ hτ, hm]
  have hFlow (τ : ℝ) (hτ : τ ∈ Icc (-T) T) (a : ι) :
      (∑ b, cylinderMatrixTimeBlock n (Bₙ τ) a b (V τ b)) =
        (∑ i, ∑ b, cylinderCut n (cylinderConvolution (Aₙ τ i a b)
          (cylinderCutDerivative Q n i (cylinderCut n (W τ b))))) +
        (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (W τ b)) + G τ a := by
    have h := cylinderMatrixFlow_difference hmn Q K (Aₙ τ) (Aₘ τ) (Bₙ τ) (Bₘ τ)
      (uₙ τ) (uₘ τ) (vₙ τ) (vₘ τ) (fₙ τ) (fₘ τ)
      (hUm τ hτ) (hVn τ hτ) (hVm τ hτ) (hflowN τ hτ) (hflowM τ hτ) a
    change (∑ b, cylinderMatrixTimeBlock n (Bₙ τ) a b (V τ b)) =
      cylinderCut n (cylinderMatrixRow K (Aₙ τ) (fun i b =>
        cylinderCutDerivative Q n i (W τ b)) a) + cylinderCut n (F τ a) +
        (cylinderCut n (S τ a) - cylinderCut m (S τ a)) at h
    rw [cylinderCut_matrixRow_eq Q n K _ _ (hWcut τ hτ) a, add_assoc] at h
    exact h
  have hForcing (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
      (∑ a, ‖G τ a‖ ^ 2) ≤ (2 * N * L^2) * (∑ a, ‖W τ a‖ ^ 2) + 2 * N * (δ * H)^2 := by
    have hG (a : ι) : ‖G τ a‖ ≤ L * ‖W τ‖ + δ * H :=
      (norm_add_le _ _).trans (add_le_add ((norm_cylinderCut_le n _).trans (hforce τ hτ a))
        (norm_cylinderCut_sub_cylinderCut_le hmn s _ hH (hResidual τ hτ a)))
    have hSq := norm_sq_le_sum_cylinderSq (W τ)
    have hSingle (a : ι) : ‖G τ a‖ ^ 2 ≤
        2 * L^2 * (∑ j, ‖W τ j‖ ^ 2) + 2 * (δ * H)^2 := by
      have hGSq := pow_le_pow_left₀ (norm_nonneg _) (hG a) 2
      have hLSq := mul_le_mul_of_nonneg_left hSq (sq_nonneg L)
      nlinarith only [hGSq, hLSq, sq_nonneg (L * ‖W τ‖ - δ * H)]
    calc
      _ ≤ ∑ _a : ι, (2 * L^2 * (∑ j, ‖W τ j‖ ^ 2) + 2 * (δ * H)^2) :=
        Finset.sum_le_sum fun a _ => hSingle a
      _ = _ := by simp [N]; ring
  have h0 : (∑ a, ‖W 0 a‖ ^ 2) ≤ N * (δ * J)^2 := by
    calc
      _ ≤ ∑ _a : ι, (δ * J)^2 := by
        apply Finset.sum_le_sum
        intro a _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [W, Pi.sub_apply, (hInitial a).1, (hInitial a).2] using
          norm_cylinderCut_sub_cylinderCut_le hmn s (u₀ a) hJ (hInitialWeight a)
      _ = _ := by simp [N]
  have hb := cylinderMatrixTimeBlock_relative_bound Q n K hK Aₙ dA Bₙ dB W V G hC
    (show 0 ≤ 2 * N * L^2 by positivity) (show 0 ≤ 2 * N * (δ * H)^2 by positivity)
    hNear hB hRealB hA hRealA hdA hdB hW hFlow hcoeff hForcing ht
  calc
    _ ≤ _ := hb
    _ ≤ 2 * ((3 / 2 : ℝ) * (N * (δ * J)^2) + 2 * N * (δ * H)^2) *
      Real.exp ((1 + 2 * (C + 2 * N * L^2 + 1)) * |t|) := by gcongr
    _ = _ := by change _ = (2 * (N * ((3 / 2) * J^2 + 2 * H^2)) * _) * δ^2; ring

/-- A uniform squared estimate at the smaller cutoff gives convergence on
the entire date set. A positive ordinary Sobolev reserve suffices. -/
theorem uniformCauchySeqOn_of_cylinderCutoff_stability {E X : Type*}
    [SeminormedAddCommGroup E] {D : Set X} {u : ℕ → X → E} {M : ℝ} {s : ℕ}
    (hs : s ≠ 0)
    (h : ∀ m n, m ≤ n → ∀ t ∈ D,
      ‖u n t - u m t‖ ^ 2 ≤ M * (((1 + (m : ℝ)^2)^s)⁻¹)^2) :
    UniformCauchySeqOn u atTop D := by
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hInv : Tendsto (fun n : ℕ => ((1 + (n : ℝ)^2)^s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hs).comp hbase)
  have hLim : Tendsto (fun n : ℕ => M * (((1 + (n : ℝ)^2)^s)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (hInv.pow 2).const_mul M
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const (sq_pos_of_pos hε))
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h m n hmn t ht).trans_lt (hN m hm))
  · rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h n m hnm t ht).trans_lt (hN n hn))

end QG.Scalar.Geometry.AuxiliaryPrice
