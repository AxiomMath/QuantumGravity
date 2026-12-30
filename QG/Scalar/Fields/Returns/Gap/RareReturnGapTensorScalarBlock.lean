import QG.Scalar.Fields.Returns.Gap.RareReturnGapSpinRows
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorInsertion

/-! The physical tensor-to-two-scalar component of the mixed vertex. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private transverse_add_self from QG.Scalar.Fields.Returns.Laws.RareSymbol
open private cutDyad cutDyad_pos gapStageWidth rareSplitGap_continuous
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def splittingSum (z : SplitPlane) : ℝ := ‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖

/-- The tensor-incoming mixed component divided by `ħ`, ordered on the
two outgoing scalar positions. -/
def rareReturn_tensorScalarVertex (c : Constants) (i j : Axis) (z : SplitPlane) : ℂ :=
  rarePairPrefactor c (z.1 + z.2, -z.2) i j / 2 *
    ((1 + rareSplitGap z / splittingSum z : ℝ) : ℂ)

theorem rareReturn_tensorScalarVertex_energy (c : Constants) (i j : Axis) (z : SplitPlane) :
    (c.hbar : ℂ) * rareReturn_tensorScalarVertex c i j z =
      rareReturn_tensorSplitPrefactor c z i j *
        ((1 - ‖z.1 + z.2‖ / splittingSum z + (‖z.1‖ + ‖z.2‖) / splittingSum z : ℝ) : ℂ) := by
  have h := rareReturn_tensorSplit_signed z
  change 1 - ‖z.1+z.2‖ / splittingSum z + (‖z.1‖+‖z.2‖) / splittingSum z =
    1 + rareSplitGap z / splittingSum z at h
  rw [h, rareReturn_tensorScalarVertex, rareReturn_tensorSplitPrefactor]
  ring

private theorem tensorScalarVertex_measurable (c : Constants) (i j : Axis) :
    Measurable (rareReturn_tensorScalarVertex c i j) := by
  have hP : Measurable (fun z : SplitPlane => rarePairPrefactor c z i j) := by
    have hQ := tt_component_measurable i j
    unfold rarePairPrefactor
    dsimp only
    fun_prop
  have hF : Measurable (fun z : SplitPlane => (z.1+z.2,-z.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd.neg
  have hS : Measurable splittingSum :=
    (measurable_fst.norm.add measurable_snd.norm).add (measurable_fst.add measurable_snd).norm
  exact ((hP.comp hF).div_const 2).mul
    (measurable_const.add (rareSplitGap_continuous.measurable.div hS)).complex_ofReal

private theorem daughterScreen_swap (k p : Space3) (h : k + p ≠ 0) (i j : Axis) :
    TTproject (k+p) (Matrix.of fun a b => k a * k b) i j =
      TTproject (k+p) (Matrix.of fun a b => p a * p b) i j := by
  have hkp : (k+p)+(-p) = k := by abel
  have htrans : transverse (k+p) k = -transverse (k+p) p := calc
    _ = transverse (k+p) ((k+p)+(-p)) := congrArg (transverse (k+p)) hkp.symm
    _ = transverse (k+p) (-p) := transverse_add_self _ _ h
    _ = _ := by
      simp only [transverse, inner_neg_right, neg_div, neg_smul, neg_sub, sub_neg_eq_add]
      abel
  rw [project_rank_one _ _ h, project_rank_one _ _ h, htrans]
  simp only [norm_neg, PiLp.neg_apply, neg_mul_neg]

private theorem daughter_projection_bound (k p : Space3) (h : k + p ≠ 0) (i j : Axis) :
    |TTproject (k+p) (Matrix.of fun a b => k a * k b) i j| ≤ 2 * (‖k‖ * ‖p‖) := by
  rcases le_total ‖k‖ ‖p‖ with hrad | hrad
  · exact (rare_tt_abs_le (k+p) k h i j).trans (by rw [pow_two]; gcongr)
  · rw [daughterScreen_swap k p h i j]
    exact (rare_tt_abs_le (k+p) p h i j).trans (by rw [pow_two]; gcongr)

private def tensorScalarVertexConstant (c : Constants) : ℝ :=
  2 * |(-c.kappa * Real.sqrt c.hbar)| / (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ))

private theorem tensorScalarVertexConstant_nonneg (c : Constants) :
    0 ≤ tensorScalarVertexConstant c := by unfold tensorScalarVertexConstant; positivity

/-- The tensor-incoming mixed coefficient satisfies the pointwise vertex estimate on the
physical dyad support. -/
theorem rareReturn_tensorScalarVertex_bound (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (z : SplitPlane) (hz : rareReturn_gapShell cut D n z ≠ 0) :
    ‖rareReturn_tensorScalarVertex c i j z‖ ≤
      tensorScalarVertexConstant c * rareReturn_splitGreatestLeg z /
        Real.sqrt (rareReturn_splitLeastLeg z) := by
  let k := z.1
  let p := z.2
  let q := k + p
  let δ := rareSplitGap z
  let S := splittingSum z
  let w := gapStageWidth D (cutDyad D.first n)
  obtain ⟨_, hw, hlegs, hδ⟩ := rareReturn_gapShell_support cut D n z hz
  have hrad : 0 < (4*cutDyad D.first n*w)⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos (by norm_num) (cutDyad_pos _ _)) hw)
  have hk : 0 < ‖k‖ := hrad.trans (hlegs 0).1
  have hp : 0 < ‖p‖ := hrad.trans (hlegs 1).1
  have hq : 0 < ‖q‖ := by
    have he : planeTriple z 2 = -q := by change -z.1-z.2 = _; dsimp [q,k,p]; abel
    have hn := (hlegs 2).1
    rw [he, norm_neg] at hn
    exact hrad.trans hn
  have hq' := norm_pos_iff.mp hq
  have hδ₀ : 0 < δ := hrad.trans hδ
  have hδS : δ ≤ S := by
    change ‖k‖ + ‖p‖ - ‖q‖ ≤ ‖k‖ + ‖p‖ + ‖q‖
    linarith
  have hS : 0 < S := hδ₀.trans_le hδS
  have hratio : 0 ≤ 1 + δ/S ∧ 1 + δ/S ≤ 2 := by
    have hlo := div_nonneg hδ₀.le hS.le
    have hhi := (div_le_one hS).mpr hδS
    constructor <;> linarith
  have hkp : 0 < ‖k‖ * ‖p‖ := mul_pos hk hp
  have hK : Real.sqrt (‖k‖ * ‖p‖) ≤ rareReturn_splitGreatestLeg z := by
    have h₀ : ‖k‖ ≤ rareReturn_splitGreatestLeg z := le_max_left _ _
    have h₁ : ‖p‖ ≤ rareReturn_splitGreatestLeg z := (le_max_left _ _).trans (le_max_right _ _)
    have hN := hk.le.trans h₀
    apply (Real.sqrt_le_left hN).mpr
    rw [pow_two]
    exact mul_le_mul h₀ h₁ hp.le hN
  have hu : 0 < rareReturn_splitLeastLeg z := lt_min hk (lt_min hp hq)
  have huq : rareReturn_splitLeastLeg z ≤ ‖q‖ := (min_le_right _ _).trans (min_le_right _ _)
  let B := tensorScalarVertexConstant c
  have hB : 0 ≤ B := tensorScalarVertexConstant_nonneg c
  let T := TTproject q (Matrix.of fun a b => k a * k b) i j
  have hTT : |T| ≤ 2 * (‖k‖ * ‖p‖) := daughter_projection_bound k p hq' i j
  have he : (z.1 + z.2) + -z.2 = z.1 := by abel
  have hprod : ‖q‖ * ‖p‖ * ‖k‖ = (‖k‖ * ‖p‖) * ‖q‖ := by ring
  rw [rareReturn_tensorScalarVertex, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hratio.1]
  apply (mul_le_mul_of_nonneg_left hratio.2 (by positivity)).trans
  simp only [rarePairPrefactor, he, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  change |(-c.kappa * Real.sqrt c.hbar) * T /
    (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) * Real.sqrt (‖q‖ * ‖p‖ * ‖k‖))| / 2 * 2 ≤ _
  have hden : 0 ≤ 2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
      (Real.sqrt (‖k‖*‖p‖) * Real.sqrt ‖q‖) := by positivity
  rw [hprod, Real.sqrt_mul hkp.le, abs_div, abs_of_nonneg hden, abs_mul]
  have hform : |(-c.kappa * Real.sqrt c.hbar)| * |T| /
      (2 ^ (3/2 : ℝ) * (2*Real.pi) ^ (3/2 : ℝ) * (Real.sqrt (‖k‖*‖p‖) * Real.sqrt ‖q‖)) / 2 * 2 =
      B * (|T| / 2) / (Real.sqrt (‖k‖*‖p‖) * Real.sqrt ‖q‖) := by
    dsimp only [B, tensorScalarVertexConstant]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hform]
  calc
    _ ≤ B * (‖k‖ * ‖p‖) / (Real.sqrt (‖k‖*‖p‖) * Real.sqrt ‖q‖) := by
      gcongr
      exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hTT)
    _ = B * Real.sqrt (‖k‖*‖p‖) / Real.sqrt ‖q‖ := by
      field_simp [(Real.sqrt_pos.mpr hkp).ne', (Real.sqrt_pos.mpr hq).ne']
      simp only [Real.sq_sqrt hkp.le, mul_assoc]
    _ ≤ B * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z) := by
      have hnum : B * Real.sqrt (‖k‖*‖p‖) ≤ B * rareReturn_splitGreatestLeg z :=
        mul_le_mul_of_nonneg_left hK hB
      have hnum' : 0 ≤ B * Real.sqrt (‖k‖*‖p‖) := mul_nonneg hB (Real.sqrt_nonneg _)
      exact div_le_div₀ (hnum'.trans hnum) hnum (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt huq)

/-- The exact upward fibre block splitting an incident tensor into two
scalar legs, on the laboratory dyad, with common spectators. -/
def rareReturn_tensorScalarBlock {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis) :
    Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν) :=
  rareReturn_gapVertexBlock ν cut D n (rareReturn_tensorScalarVertex c i j)
    (tensorScalarVertex_measurable c i j) (tensorScalarVertexConstant c)
    (tensorScalarVertexConstant_nonneg c) (rareReturn_tensorScalarVertex_bound c cut D n i j)

theorem rareReturn_tensorScalarBlock_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis)
    (f : Lp ℂ 2 (incidentMeasure ν)) :
    rareReturn_tensorScalarBlock ν c cut D n i j f =ᵐ[splitMeasure ν]
      fun z => rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) z.1 *
        f (z.1.1+z.1.2,z.2) := by
  unfold rareReturn_tensorScalarBlock
  exact rareReturn_gapVertexBlock_ae ν _ _ _ _ _ _ _ _ f

end QG.Scalar.Fields
