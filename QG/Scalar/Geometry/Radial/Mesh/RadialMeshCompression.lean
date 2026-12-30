import QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! Exact synthesis and scalar error estimates for the native finite
matrix with squared window weights. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

variable {s : Schedule} {j : ℕ}

/-- Coordinates in the exact stage modes identify the operator defined
by its matrix with the sum of the local rank-one amplitudes. Overlap
between local mode families does not require orthogonality between
their amplitudes. -/
theorem stage_project_eq_rankOne_sum {ι : Type*} [Fintype ι] (S : Stage s j)
    {z : Amp} (hz : Amplitude z) (v : ι → Amp) (c : ι → Fin S.modes.d → ℂ)
    (hV : ∀ q, v q = ∑ i, c q i • S.modes.b i)
    (hM : ∀ i l, S.mesh i l = ∑ q, c q i * conj (c q l)) :
    S.project z = ∑ q, pairAmp (v q) z • v q := by
  have hPair (q : ι) : pairAmp (v q) z = ∑ i, conj (c q i) * pairAmp (S.modes.b i) z := by
    have ha (i : Fin S.modes.d) := amplitude_smul (c q i) (S.modes.valid i)
    rw [hV q, ← ampLp_inner (amplitude_sum _ Finset.univ (fun i _ => ha i)) hz,
      ampLp_sum _ _ ha, sum_inner]
    simp only [ampLp_smul _ (S.modes.valid _), inner_smul_left, ampLp_inner (S.modes.valid _) hz]
  have hCoeff (i : Fin S.modes.d) :
      (S.mesh.mulVec (fun l => pairAmp (S.modes.b l) z)) i = ∑ q, c q i * pairAmp (v q) z := by
    simp only [Matrix.mulVec, dotProduct, hM, hPair, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  funext k a
  simp only [Stage.project, meshProject, hCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ q, pairAmp (v q) z * v q k a) =
      ∑ q, ∑ i, pairAmp (v q) z * (c q i * S.modes.b i k a) by
    refine Finset.sum_congr rfl fun q _ => ?_
    have he : v q k a = ∑ i, c q i * S.modes.b i k a := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (congrFun (hV q) k) a
    rw [he, Finset.mul_sum]]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring

/-- When each synthesized mode is its local mode multiplied by the
window, the exact finite matrix gives the corresponding windowed
local reconstruction on the scalar component. -/
theorem stage_project_scalar_eq_window_reconstruction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Stage s j) {z : Amp} (hz : Amplitude z) (v : ι × κ → Amp)
    (c : ι × κ → Fin S.modes.d → ℂ) (χ : ι → Space3 → ℝ) (φ : ι × κ → Space3 → ℂ)
    (hV : ∀ q, v q = ∑ i, c q i • S.modes.b i)
    (hM : ∀ i l, S.mesh i l = ∑ q, c q i * conj (c q l))
    (hWindow : ∀ q k, v q k sc = χ q.1 k • φ q k) :
    (fun k => S.project z k sc) = fun k =>
      ∑ i, χ i k • ∑ l, pairAmp (v (i, l)) z * φ (i, l) k := by
  funext k
  rw [stage_project_eq_rankOne_sum S hz v c hV hM]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hWindow, Fintype.sum_prod_type,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
    simp only [Complex.real_smul]
    ring

private theorem lpNorm_sq_real {f : Space3 → ℝ} (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Squared window overlap controls the assembled residual in scalar
Fourier Lebesgue L² without a factor counting the windows. -/
theorem lpNorm_squared_window_sum_le {ι : Type*} [Fintype ι]
    (χ : ι → Space3 → ℝ) (e : ι → Space3 → ℂ)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1) (hE : ∀ i, MemLp (e i) 2 volume) :
    lpNorm (fun k => ∑ i, χ i k • e i k) 2 volume ≤
      Real.sqrt (∑ i, lpNorm (e i) 2 volume ^ 2) := by
  let q (k : Space3) := ∑ i, ‖e i k‖ ^ 2
  let b (k : Space3) := Real.sqrt (q k)
  have hq (k : Space3) : 0 ≤ q k := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hInt : Integrable q := integrable_finsetSum Finset.univ fun i _ =>
    (hE i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hb : MemLp b 2 volume := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hInt.aestronglyMeasurable)).mpr
    simpa only [b, Real.sq_sqrt (hq _)] using hInt
  have hCalc : lpNorm b 2 volume = Real.sqrt (∑ i, lpNorm (e i) 2 volume ^ 2) := by
    rw [← Real.sqrt_sq lpNorm_nonneg, lpNorm_sq_real hb.aestronglyMeasurable]
    congr 1
    simp only [b, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq _), q]
    rw [integral_finsetSum Finset.univ (fun i _ => (hE i).integrable_norm_pow (by decide))]
    exact Finset.sum_congr rfl fun i _ => (lpNorm_two_sq_complex (hE i).aestronglyMeasurable).symm
  refine (lpNorm_mono_real hb (fun k => ?_)).trans_eq hCalc
  calc
    _ ≤ ∑ i, ‖χ i k • e i k‖ := norm_sum_le _ _
    _ = ∑ i, |χ i k| * ‖e i k‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, |χ i k| ^ 2) * Real.sqrt (q k) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ b k := by
      have h := Real.sqrt_le_sqrt (show (∑ i, |χ i k| ^ 2) ≤ 1 by simpa using hχ k)
      rw [Real.sqrt_one] at h
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h

/-- The exact scalar mesh error is controlled by the mass omitted by
the squared partition and the quadrature of the local truncation
errors. A later comparison can split the omitted term at the
infrared and ultraviolet edges. -/
theorem stage_project_scalar_error_of_windows {ι : Type*} [Fintype ι]
    (S : Stage s j) (z : Amp) (χ : ι → Space3 → ℝ) (u : ι → Space3 → ℂ)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1)
    (hP : (fun k => S.project z k sc) =ᵐ[volume] fun k => ∑ i, χ i k • u i k)
    (hLocal : ∀ i, MemLp (fun k => χ i k • z k sc - u i k) 2 volume)
    (hTail : MemLp (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume) :
    lpNorm (fun k => S.project z k sc - z k sc) 2 volume ≤
      lpNorm (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume +
        Real.sqrt (∑ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2) := by
  let tail (k : Space3) := (1 - ∑ i, χ i k ^ 2) • z k sc
  let e (i : ι) (k : Space3) := χ i k • z k sc - u i k
  let localError (k : Space3) := ∑ i, χ i k • e i k
  have he : (fun k => S.project z k sc - z k sc) =ᵐ[volume] -(tail + localError) := by
    filter_upwards [hP] with k hk
    rw [hk]
    have hSum : (∑ i, (χ i k * χ i k) • z k sc) =
        (∑ i, χ i k ^ 2) • z k sc := by
      rw [Finset.sum_smul]
      simp only [pow_two]
    simp only [Pi.neg_apply, Pi.add_apply, tail, localError, e, smul_sub, smul_smul]
    rw [Finset.sum_sub_distrib, hSum, sub_smul, one_smul]
    abel
  rw [show lpNorm (fun k => S.project z k sc - z k sc) 2 volume =
      lpNorm (-(tail + localError)) 2 volume from congrArg ENNReal.toReal (eLpNorm_congr_ae he),
    lpNorm_neg]
  exact (lpNorm_add_le hTail (by norm_num)).trans
    (add_le_add le_rfl (lpNorm_squared_window_sum_le χ e hχ hLocal))

end QG.Scalar.Geometry
