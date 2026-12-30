import QG.Scalar.Fields.Energy.Traces.CorrectedSeries
import QG.Scalar.Fields.Transfers.FittedCore
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Fields.Operators.PlateauFit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Group.Tannery

/-! Bounded columns for the two signs of the exact wide-window correction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexOrder InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open QG.ScalarModel.BH hiding Windows
open QG.Canonical.BH (Windows)

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem scale_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem correction_selfAdjoint (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) :
    IsSelfAdjoint (h.correction j) := by
  obtain ⟨M, hM, hcor⟩ := (h.main j hj).2
  rw [hcor]
  exact hM.conjugate_self (plateauWindow_spec h.energy (h.activeEnergy j) j 1).1

private def correctionGap (h : Windows b) (j : ℕ) : Op x.H :=
  algebraMap ℝ (Op x.H) ‖h.correction j‖ - h.correction j

private theorem correctionGap_nonneg (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) :
    0 ≤ correctionGap h j :=
  sub_nonneg.mpr (correction_selfAdjoint h hj).le_algebraMap_norm_self

/-- The column whose square gives norm majorant minus signed correction. -/
def correctionPositiveColumn (h : Windows b) (j : ℕ) : Op x.H :=
  if s.floor ≤ j then
    (Real.sqrt ((r j)⁻¹) • CFC.sqrt (correctionGap h j)) *
      freeWindow x (fun t => h.ξ (t / r j))
  else 0

/-- The column whose square gives the norm majorant. -/
def correctionNegativeColumn (h : Windows b) (j : ℕ) : Op x.H :=
  if s.floor ≤ j then
    Real.sqrt (‖h.correction j‖ / r j) • freeWindow x (fun t => h.ξ (t / r j))
  else 0

theorem correctionColumns_zero (h : Windows b) {j : ℕ} (hj : j < s.floor) :
    correctionPositiveColumn h j = 0 ∧ correctionNegativeColumn h j = 0 := by
  simp [correctionPositiveColumn, correctionNegativeColumn, not_le_of_gt hj]

theorem correctionColumns_factor (h : Windows b) (j : ℕ) :
    ∃ Vplus Vminus : Op x.H,
      correctionPositiveColumn h j = Vplus * freeWindow x (fun t => h.ξ (t / r j)) ∧
      correctionNegativeColumn h j = Vminus * freeWindow x (fun t => h.ξ (t / r j)) := by
  by_cases hj : s.floor ≤ j
  · refine ⟨Real.sqrt ((r j)⁻¹) • CFC.sqrt (correctionGap h j),
      Real.sqrt (‖h.correction j‖ / r j) • 1, ?_⟩
    simp [correctionPositiveColumn, correctionNegativeColumn, hj]
  · exact ⟨0, 0, by simp [correctionPositiveColumn, correctionNegativeColumn, hj]⟩

private theorem correctionGap_quad (h : Windows b) {j : ℕ} (hj : s.floor ≤ j) (z : x.H.E) :
    ‖CFC.sqrt (correctionGap h j) z‖ ^ 2 =
      ‖h.correction j‖ * ‖z‖ ^ 2 - (ev z (h.correction j)).re := by
  let D := correctionGap h j
  let L := CFC.sqrt D
  have hL : IsSelfAdjoint L := (CFC.sqrt_nonneg D).isSelfAdjoint
  have hsq : L * L = D := CFC.sqrt_mul_sqrt_self D (correctionGap_nonneg h hj)
  have hz : ⟪L z, L z⟫_ℂ = ⟪z, D z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hL.adjoint_eq]
    exact congrArg (fun A : Op x.H => ⟪z, A z⟫_ℂ) hsq
  change ‖L z‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hz]
  change (⟪z, correctionGap h j z⟫_ℂ).re = _
  rw [correctionGap, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_right, inner_smul_right_eq_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hzNorm : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  simp only [hzNorm, ev]

/-- The two column squares differ by the exact negative correction. The positive
square is at most twice the explicit norm majorant, and the negative is exactly it. -/
theorem correctionColumns_spec (h : Windows b) (v : x.H.E) (j : ℕ) :
    ‖correctionPositiveColumn h j v‖ ^ 2 - ‖correctionNegativeColumn h j v‖ ^ 2 =
      -windowCorrection h v j ∧
    ‖correctionPositiveColumn h j v‖ ^ 2 ≤ 2 * correctionMajorant h v j ∧
    ‖correctionNegativeColumn h j v‖ ^ 2 = correctionMajorant h v j := by
  by_cases hj : s.floor ≤ j
  · let z := freeWindow x (fun t => h.ξ (t / r j)) v
    have hr := scale_pos j
    have hp : ‖correctionPositiveColumn h j v‖ ^ 2 =
        (‖h.correction j‖ * ‖z‖ ^ 2 - (ev z (h.correction j)).re) / r j := by
      rw [correctionPositiveColumn, ite_eq_left hj, mul_apply_eq_comp, smul_apply, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.mpr hr.le),
        correctionGap_quad h hj]
      change (r j)⁻¹ * (‖h.correction j‖ * ‖z‖ ^ 2 - (ev z (h.correction j)).re) = _
      ring
    have hn : ‖correctionNegativeColumn h j v‖ ^ 2 = correctionMajorant h v j := by
      rw [correctionNegativeColumn, ite_eq_left hj, correctionMajorant, ite_eq_left hj,
        smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg (norm_nonneg _) hr.le)]
    have he : ‖correctionPositiveColumn h j v‖ ^ 2 = correctionMajorant h v j -
        windowCorrection h v j := by
      rw [hp, correctionMajorant, windowCorrection, ite_eq_left hj, ite_eq_left hj]
      change (‖h.correction j‖ * ‖z‖ ^ 2 - (ev z (h.correction j)).re) / r j =
        ‖h.correction j‖ / r j * ‖z‖ ^ 2 - (ev z (h.correction j)).re / r j
      ring
    refine ⟨by rw [he, hn]; ring, ?_, hn⟩
    have ha : -correctionMajorant h v j ≤ windowCorrection h v j :=
      (neg_le_neg (abs_windowCorrection_le_majorant h v j)).trans (neg_abs_le _)
    linarith
  · obtain ⟨hp, hn⟩ := correctionColumns_zero h (lt_of_not_ge hj)
    simp [hp, hn, windowCorrection, correctionMajorant, hj]

/-- Summability of the norm majorant gives both column square sums. -/
theorem correctionColumns_summable (h : Windows b) {v : x.H.E}
    (hv : Summable (correctionMajorant h v)) :
    Summable (fun j => ‖correctionPositiveColumn h j v‖ ^ 2) ∧
      Summable (fun j => ‖correctionNegativeColumn h j v‖ ^ 2) :=
  ⟨(hv.mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => (correctionColumns_spec h v j).2.1),
    hv.congr fun j => (correctionColumns_spec h v j).2.2.symm⟩

private theorem wideWindow_commute_roundedCoreProjection (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (N j : ℕ) :
    Commute (roundedCoreProjection S c N) (freeWindow x (fun t => h.ξ (t / r j))) := by
  let A := ShellObservable.charge c.hbar
  unfold freeWindow
  apply bounded_commutes_of_events x.F.energy _ _ (wideWindow_borel h j)
  intro D hD
  rw [hF]
  change Commute (roundedCoreProjection S c N) ((A.spectral S).P (Prod.fst ⁻¹' D))
  exact shell_commute S (roundedObservable c) A measurableSet_Iic (measurable_fst hD)

private theorem correctionMajorant_roundedTail_le (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (N j : ℕ) (v : x.H.E) :
    correctionMajorant h ((1 - roundedCoreProjection S c N) v) j ≤ correctionMajorant h v j := by
  by_cases hj : s.floor ≤ j
  · let A := (roundedObservable c).spectral S
    let Q := roundedCoreProjection S c N
    let W := freeWindow x (fun t => h.ξ (t / r j))
    have hQ : IsStarProjection Q := by
      refine ⟨?_, A.symm _ measurableSet_Iic⟩
      change A.P (Iic (r N)) * A.P (Iic (r N)) = A.P (Iic (r N))
      rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hc := (Commute.one_right W).sub_right
      (wideWindow_commute_roundedCoreProjection h S hF N j).symm
    have he : W ((1 - Q) v) = (1 - Q) (W v) := DFunLike.congr_fun hc.eq v
    have hnorm : ‖W ((1 - Q) v)‖ ≤ ‖W v‖ := by
      rw [he]
      calc
        _ ≤ ‖1 - Q‖ * ‖W v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖W v‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ.one_sub.norm_le (norm_nonneg (W v))
    rw [correctionMajorant, correctionMajorant, ite_eq_left hj, ite_eq_left hj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (div_nonneg (norm_nonneg _) (scale_pos j).le)
  · simp [correctionMajorant, hj]

/-- Both correction columns converge in square sum under the full rounded
exhaustion, using the sum of the explicit norm majorants as domination. -/
theorem correctionColumns_exhaustion (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (T : Op x.H)
    (hT : ∀ N, Commute T (roundedCoreProjection S c N)) (v : x.H.E)
    (hv : Summable (correctionMajorant h (T v))) :
    let tail (N : ℕ) := T ((1 - roundedCoreProjection S c N) v)
    (∀ N, Summable (fun j => ‖correctionPositiveColumn h j (tail N)‖ ^ 2) ∧
      Summable (fun j => ‖correctionNegativeColumn h j (tail N)‖ ^ 2)) ∧
    Tendsto (fun N => ∑' j, ‖correctionPositiveColumn h j (tail N)‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => ∑' j, ‖correctionNegativeColumn h j (tail N)‖ ^ 2) atTop (𝓝 0) := by
  dsimp only
  let tail (N : ℕ) := T ((1 - roundedCoreProjection S c N) v)
  have htail (N : ℕ) : tail N = (1 - roundedCoreProjection S c N) (T v) :=
    DFunLike.congr_fun ((Commute.one_right T).sub_right (hT N)).eq v
  have hdom (N j : ℕ) : correctionMajorant h (tail N) j ≤ correctionMajorant h (T v) j := by
    rw [htail N]
    exact correctionMajorant_roundedTail_le h S hF N j (T v)
  have hlim : Tendsto tail atTop (𝓝 0) := by
    have ht : Tendsto (fun N => (1 - roundedCoreProjection S c N) v) atTop (𝓝 0) := by
      simpa only [sub_apply, one_apply_eq_self, sub_self] using
        (tendsto_const_nhds (x := v)).sub (roundedCoreProjection_strong S v)
    simpa only [Function.comp_def, tail, map_zero] using (T.continuous.tendsto 0).comp ht
  have hlimit (V : ℕ → Op x.H) (C : ℝ) (hC : 0 ≤ C)
      (hV : ∀ j u, ‖V j u‖ ^ 2 ≤ C * correctionMajorant h u j) :
      Tendsto (fun N => ∑' j, ‖V j (tail N)‖ ^ 2) atTop (𝓝 0) := by
    have hpoint (j : ℕ) : Tendsto (fun N => ‖V j (tail N)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((V j).continuous.tendsto 0 |>.comp hlim).norm.pow 2
    have hbound : ∀ᶠ N in atTop, ∀ j, ‖(‖V j (tail N)‖ ^ 2 : ℝ)‖ ≤
        C * correctionMajorant h (T v) j :=
      Eventually.of_forall fun N j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hV j (tail N)).trans (mul_le_mul_of_nonneg_left (hdom N j) hC)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hv.mul_left C) hpoint hbound
  refine ⟨fun N => correctionColumns_summable h (hv.of_nonneg_of_le
    (correctionMajorant_nonneg h (tail N)) (hdom N)), ?_, ?_⟩
  · exact hlimit (correctionPositiveColumn h) 2 (by norm_num) fun j u => (correctionColumns_spec h u j).2.1
  · exact hlimit (correctionNegativeColumn h) 1 zero_le_one fun j u => by
      simpa only [one_mul] using (correctionColumns_spec h u j).2.2.le

end QG.Scalar.Fields
