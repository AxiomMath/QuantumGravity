import QG.Scalar.Measurements.Area.Exterior.PlaneGram
import QG.Scalar.Measurements.Area.LowBlock.PairMeasure
import QG.Scalar.Measurements.Area.LowBlock.PairWeight
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The radial density for the two fixed momentum windows. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open Exterior (planeGram planeGram_continuous planeGram_isometry)

private def pairIntegrand (k d : Space3) : ℝ := pairWeight k d * (planeGram k d)^2

private theorem pairIntegrand_continuous : Continuous (Function.uncurry pairIntegrand) :=
  pairWeight_continuous.mul (planeGram_continuous.pow 2)

private theorem pairIntegrand_cpt (k : Space3) : HasCompactSupport (pairIntegrand k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
  intro d hd
  rw [mem_closedBall, dist_zero_right]
  have hweight : pairWeight k d ≠ 0 := fun h => hd (by simp [pairIntegrand,h])
  simpa using (bandCore_of_pairWeight_ne_zero hweight).2.2

def pairDensity (k : Space3) : ℝ := ∫ d, pairIntegrand k d

theorem pairDensity_eq_integral (k : Space3) :
    pairDensity k = ∫ d, pairWeight k d * (planeGram k d)^2 := rfl

theorem pairDensity_continuous : Continuous pairDensity := by
  have heq (k : Space3) : pairDensity k = ∫ d in closedBall (0 : Space3) 2, pairIntegrand k d := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro d hd
    have h : ¬ bandCore 1 d := fun hb => hd (by simpa using hb.2)
    simp [pairIntegrand,pairWeight_eq_zero_of_not_bandCore_right h]
  rw [funext heq]
  exact continuous_parametric_integral_of_continuous pairIntegrand_continuous (isCompact_closedBall _ _)

theorem pairDensity_nonneg (k : Space3) : 0 ≤ pairDensity k :=
  integral_nonneg (fun d => mul_nonneg (pairWeight_nonneg k d) (sq_nonneg _))

theorem pairDensity_eq_zero_of_not_bandCore {k : Space3} (hk : ¬ bandCore 1 k) : pairDensity k = 0 := by
  simp [pairDensity, pairIntegrand, pairWeight_eq_zero_of_not_bandCore_left hk]

theorem pairDensity_isometry (J : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    pairDensity (J k) = pairDensity k := by
  have hs := J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding (pairIntegrand (J k))
  simpa only [pairDensity, pairIntegrand, pairWeight_isometry, planeGram_isometry] using hs.symm

def radialPairDensity (x : ℝ) : ℝ := pairDensity (x • axis 0)

private theorem norm_ray (x : ℝ) : ‖x • axis 0‖ = |x| := by
  simp [norm_smul, Real.norm_eq_abs, axis, EuclideanSpace.single, PiLp.norm_single]

theorem pairDensity_eq_radial (k : Space3) : pairDensity k = radialPairDensity ‖k‖ := by
  let v : Space3 := ‖k‖ • axis 0
  have h : ‖k‖ = ‖v‖ := by rw [show ‖v‖ = _ from norm_ray ‖k‖, abs_of_nonneg (norm_nonneg k)]
  let J := (ℝ ∙ (k - v))ᗮ.reflection
  have hJ : J k = v := Submodule.reflection_sub h
  exact (pairDensity_isometry J k).symm.trans (congrArg pairDensity hJ)

theorem radialPairDensity_continuous : Continuous radialPairDensity :=
  pairDensity_continuous.comp (continuous_id.smul continuous_const)

theorem radialPairDensity_support {x : ℝ} (hx : 0 < x) (h : x ∉ Icc (1/4 : ℝ) 2) :
    radialPairDensity x = 0 := by
  apply pairDensity_eq_zero_of_not_bandCore
  simpa [bandCore, norm_ray, abs_of_pos hx] using h

private theorem exists_pairCoordinates {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/2)) :
    ∃ a b : ℝ, a*(2*x) = (13/25 : ℝ)^2-1-x^2 ∧ b^2 = 1-a^2 ∧ 0 < 1-a^2 := by
  have hx₀ : 0 < x := by linarith [hx.1]
  let a : ℝ := ((13/25 : ℝ)^2-1-x^2)/(2*x)
  let b : ℝ := Real.sqrt (1-a^2)
  have hnear : (x-1)^2 < (13/25 : ℝ)^2 := by
    have hh : |x-1| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    calc
      _ = |x-1|^2 := (sq_abs _).symm
      _ ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hh _
      _ < _ := by norm_num
  have ha₁ : -1 < a := by
    dsimp [a]
    rw [lt_div_iff₀ (by positivity : 0 < 2*x)]
    nlinarith
  have ha₂ : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity : 0 < 2*x)]
    nlinarith [sq_nonneg x]
  have hab : 0 < 1-a^2 := by
    nlinarith only [mul_pos (by linarith only [ha₂] : 0 < 1-a) (by linarith only [ha₁] : 0 < 1+a)]
  exact ⟨a,b,div_mul_cancel₀ _ (by positivity),Real.sq_sqrt hab.le,hab⟩

private theorem exists_pairWeight_pos {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/2)) :
    ∃ d : Space3, 0 < pairIntegrand (x • axis 0) d := by
  let k : Space3 := x • axis 0
  have hx₀ : 0 < x := by linarith [hx.1]
  obtain ⟨a,b,ha,hb,hab⟩ := exists_pairCoordinates hx
  let d : Space3 := WithLp.toLp 2 (fun i : Axis => if i = 0 then a else if i = 1 then b else 0)
  have hd : ‖d‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change a^2+b^2+0^2 = 1
    linarith only [hb]
  have hk : ‖k‖ = x := (norm_ray x).trans (abs_of_pos hx₀)
  have hkd : ⟪k,d⟫_ℝ = x*a := by
    rw [show k = x • (EuclideanSpace.single 0 1 : Space3) from rfl,
      real_inner_smul_left, EuclideanSpace.inner_single_left]
    change x * (1 * a) = x * a
    rw [one_mul]
  have hsum : ‖-k-d‖^2 = (13/25 : ℝ)^2 := by
    rw [show -k-d = -(k+d) by abel, norm_neg, norm_add_sq_real, hk, hd, hkd]
    nlinarith only [ha]
  have h₁ : firstWindow d = 1 := by
    rw [firstWindow, hd]
    exact radialWindow_plateau (by norm_num) (by norm_num)
  have h₂ : secondWindow (-k-d) = 1 := by
    rw [secondWindow, hsum]
    exact radialWindow_plateau (by norm_num) (by norm_num)
  have hgram : 0 < planeGram k d := by
    rw [planeGram, hk, hd, hkd]
    calc
      _ = x^2*(1-a^2) := by ring
      _ > 0 := mul_pos (sq_pos_of_pos hx₀) hab
  exact ⟨d, mul_pos (pairWeight_pos_of_windows (k := k) (d := d) (by rw [h₁]; norm_num)
    (by rw [h₂]; norm_num)) (sq_pos_of_pos hgram)⟩

set_option backward.isDefEq.respectTransparency false in
theorem radialPairDensity_pos {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/2)) : 0 < radialPairDensity x := by
  let k : Space3 := x • axis 0
  change 0 < ∫ d, pairIntegrand k d ∂(volume : Measure Space3)
  obtain ⟨d,hd⟩ : ∃ d : Space3, 0 < pairIntegrand k d := exists_pairWeight_pos hx
  have hmap : Continuous (fun v : Space3 => (k,v)) := Continuous.prodMk_right (Y := Space3) k
  have hcomp := pairIntegrand_continuous.comp hmap
  change Continuous (pairIntegrand k) at hcomp
  have hnonneg : 0 ≤ pairIntegrand k :=
    fun v => mul_nonneg (pairWeight_nonneg k v) (sq_nonneg (planeGram k v))
  have hi : Integrable (pairIntegrand k) (volume : Measure Space3) :=
    hcomp.integrable_of_hasCompactSupport (pairIntegrand_cpt k)
  rw [integral_pos_iff_support_of_nonneg hnonneg hi]
  exact hcomp.isOpen_support.measure_pos volume ⟨d, hd.ne'⟩

def pairRadialMeasure (n : ℕ) : Measure ℝ := radialDensityMeasure radialPairDensity n

theorem integral_pairRadialMeasure (n : ℕ) (g : ℝ → ℝ) :
    (∫ x, g x ∂pairRadialMeasure n) = ∫ x in Ioi (0 : ℝ), x^(n+1)*radialPairDensity x*g x :=
  integral_radialDensityMeasure radialPairDensity_continuous (fun x => pairDensity_nonneg (x • axis 0)) n g

/-- The support, total mass and Lebesgue floor required by the radial fit. -/
theorem pairRadialMeasure_bounds :
    ∃ K : ℕ, ∀ m ≥ K, ∀ n ≤ m,
      (∀ᵐ x ∂pairRadialMeasure n, x ∈ Icc (1/4 : ℝ) 2) ∧
      pairRadialMeasure n univ ≤ ENNReal.ofReal (Real.exp ((m : ℝ)^2)) ∧
      ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) • volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤
        pairRadialMeasure n :=
  radialDensityMeasure_bounds radialPairDensity_continuous (fun x => pairDensity_nonneg (x • axis 0))
    (fun _ hx => radialPairDensity_support hx) (fun _ => radialPairDensity_pos)

end QG.Scalar.Measurements.Area.LowBlock
