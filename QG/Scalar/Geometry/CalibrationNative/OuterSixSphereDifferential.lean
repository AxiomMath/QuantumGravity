import QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The published exterior-radius bound makes the exact greatest six-mass
root the local implicit root. Its transverse inverse costs at most two. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.OuterSixSphereDifferential
open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol

open private radial_value_bounds radial_ray_hasDerivAt firstAngle
  areaRadius_deriv_lower_of_superharmonic from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere

private theorem regularSolve_superharmonic {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (x : Space3) : grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0 := by
  apply nonpos_of_neg_nonneg
  obtain ⟨hpos, _, _, _, hx⟩ := hs.2.2.1 x
  rw [hx]
  have hmat (A : Mat3) : 0 ≤ dot3 A A :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hgrad : 0 ≤ ∑ i : Axis, partialD (position (toEnergy units q) sc) i x ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  exact add_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hgrad) hpos.le)
    (mul_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      (mul_nonneg (by positivity) (hmat _))) (zpow_nonneg hpos.le _))

theorem outerSixSphere_control {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (hM : 0 < mass ψ) :
    2 * mass ψ < sSup (sixSphere ψ) ∧
      StrictMonoOn (areaRadius ψ) (Ici (2 * mass ψ)) := by
  have hOuter := regularSolve_outerSixSphere hs hM
  have hsign := regularSolve_superharmonic hs
  obtain ⟨_, _, _, hreg, hint, he, _, _⟩ := hs
  let L := 2 * mass ψ
  let U := 6 * mass ψ
  have hL : 0 < L := by dsimp [L]; positivity
  have hLU : L ≤ U := by dsimp [L, U]; linarith
  have hleft : areaRadius ψ L < U := by
    have hb := radial_value_bounds (hreg 2) hint hsign he hL
    have hv : ψ L ≤ 5 / 4 := by
      have h := hb.2
      dsimp only [L] at h
      field_simp [hM.ne'] at h
      nlinarith only [h]
    unfold areaRadius
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hb.1]) hv 2) hL.le)
    dsimp only [L, U]
    nlinarith only [hM]
  have hright : U ≤ areaRadius ψ U := by
    have hb := (radial_value_bounds (hreg 2) hint hsign he (hL.trans_le hLU)).1
    apply le_trans (le_of_eq (mul_one U).symm) (mul_le_mul_of_nonneg_left _ (hL.trans_le hLU).le)
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb 2
  have hdiff (x : ℝ) (hx : x ∈ Ici L) : DifferentiableAt ℝ (areaRadius ψ) x :=
    (differentiableAt_id.mul ((radial_ray_hasDerivAt (hreg 1) firstAngle (hL.trans_le hx)).differentiableAt.pow 2))
  have hcont : ContinuousOn (areaRadius ψ) (Ici L) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (areaRadius ψ) (Ici L) :=
    strictMonoOn_of_deriv_pos (convex_Ici L) hcont
      (fun x hx => (by norm_num : (0:ℝ) < 1/2).trans_le
        (areaRadius_deriv_lower_of_superharmonic (hreg 2) hint hsign he hM (interior_subset hx)))
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hLU
    (hcont.mono fun _ hx => hx.1) (show U ∈ Icc (areaRadius ψ L) (areaRadius ψ U) from ⟨hleft.le, hright⟩)
  have hLt : L < r :=
    hr.1.lt_of_ne fun h => (ne_of_lt hleft) (by simpa only [h] using heq)
  exact ⟨hLt.trans_le (hOuter.1.2 ⟨hL.trans hLt, heq⟩), hmono⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def root (ψ : E → ℝ → ℝ) (p : E) : ℝ := sSup (sixSphere (ψ p))

def equation (ψ : E → ℝ → ℝ) (p : E × ℝ) : ℝ :=
  areaRadius (ψ p.1) p.2 - 6 * mass (ψ p.1)

/-- Joint regularity of the scalar radius equation gives the exact
greatest-root germ and the explicit transverse derivative constant. -/
theorem root_contDiffAt_and_norm_fderiv {ψ : E → ℝ → ℝ} {p₀ : E} {k : ℕ}
    (hSolve : ∀ᶠ p in 𝓝 p₀, ∃ q a, regularSolve q a (ψ p) ∧ 0 < mass (ψ p))
    (hMass : ContinuousAt (fun p => mass (ψ p)) p₀)
    (hEq : ContDiffAt ℝ (↑k + 1) (equation ψ) (p₀, root ψ p₀)) :
    ContDiffAt ℝ (↑k + 1) (root ψ) p₀ ∧
      ‖fderiv ℝ (root ψ) p₀‖ ≤ 2 *
        ‖(fderiv ℝ (equation ψ) (p₀, root ψ p₀)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)‖ := by
  let ρ₀ := root ψ p₀
  let F := equation ψ
  let d := deriv (areaRadius (ψ p₀)) ρ₀
  obtain ⟨q, a, hs₀, hM₀⟩ := hSolve.self_of_nhds
  have hHalf : (1 / 2 : ℝ) ≤ d := (regularSolve_outerSixSphere hs₀ hM₀).2
  have hRoot₀ := (regularSolve_outerSixSphere hs₀ hM₀).1.1
  have hd : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHalf
  have hn : (↑k + 1 : ℕ∞ω) ≠ 0 := by positivity
  have hD := (hEq.differentiableAt hn).hasFDerivAt
  let right := (fderiv ℝ F (p₀, ρ₀)).comp (ContinuousLinearMap.inr ℝ E ℝ)
  let left := (fderiv ℝ F (p₀, ρ₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let iso := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne')
  have hRightOne : right 1 = d := by
    have h := (hD.comp ρ₀ (hasFDerivAt_prodMk_right p₀ ρ₀)).hasDerivAt.deriv
    change deriv (fun ρ => areaRadius (ψ p₀) ρ - 6 * mass (ψ p₀)) ρ₀ = right 1 at h
    simpa only [deriv_sub_const, d] using h.symm
  have hRight : right = (iso : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      right x = x • right 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      _ = iso x := by rw [hRightOne]; rfl
  have hInvertible : right.IsInvertible := ⟨iso, hRight.symm⟩
  let f := hEq.implicitFunction hn hInvertible
  have hf₀ : f p₀ = ρ₀ := hEq.implicitFunction_apply_self hn hInvertible
  have hf : ContDiffAt ℝ (↑k + 1) f p₀ := hEq.contDiffAt_implicitFunction hn hInvertible
  have hfAbove : ∀ᶠ p in 𝓝 p₀, 2 * mass (ψ p) < f p := by
    have hPos : 2 * mass (ψ p₀) < f p₀ := hf₀ ▸ (outerSixSphere_control hs₀ hM₀).1
    exact (hMass.const_mul 2).eventually_lt hf.continuousAt hPos
  have hFixed : F (p₀, ρ₀) = 0 := sub_eq_zero.mpr hRoot₀.2
  have hfEq : root ψ =ᶠ[𝓝 p₀] f := by
    filter_upwards [hSolve, hfAbove, hEq.eventually_apply_implicitFunction hn hInvertible]
      with p hp hAbove hz
    obtain ⟨qp, ap, hsp, hMp⟩ := hp
    have hRoot := (regularSolve_outerSixSphere hsp hMp).1.1
    have ⟨hRootAbove, hMono⟩ := outerSixSphere_control hsp hMp
    have hVal : areaRadius (ψ p) (f p) = 6 * mass (ψ p) := sub_eq_zero.mp (hz.trans hFixed)
    exact hMono.injOn hRootAbove.le hAbove.le (hRoot.2.trans hVal.symm)
  refine ⟨hf.congr_of_eventuallyEq hfEq, ?_⟩
  rw [(hfEq.fderiv).eq_of_nhds]
  have hfd := (hEq.hasStrictFDerivAt_implicitFunction hn hInvertible).hasFDerivAt.fderiv
  change fderiv ℝ f p₀ = (-right.inverse).comp left at hfd
  rw [hfd, hRight, ContinuousLinearMap.inverse_equiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖iso.symm x‖ ≤ 2 * ‖x‖
  rw [ContinuousLinearEquiv.unitsEquivAut_apply_symm]
  change ‖x * d⁻¹‖ ≤ 2 * ‖x‖
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hd).2 (by linarith only [hHalf])) (norm_nonneg _)

end QG.Scalar.Geometry.OuterSixSphereDifferential
