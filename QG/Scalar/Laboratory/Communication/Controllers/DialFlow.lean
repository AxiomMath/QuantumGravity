import QG.Scalar.Laboratory.Communication.Controllers.Interaction
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The section-space evolution of the moved laboratory dial. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

open private Sections dialOp dialOp_apply dialOp_symmetric from QG.Scalar.Laboratory.Communication.Controllers.Interaction

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {j : ℕ}

local instance : NormedAlgebra ℚ (Sections x →L[ℂ] Sections x) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Sections x →L[ℂ] Sections x)

def dialFlow (x : Realized c) (j : ℕ) (d : Op x.H) (a : ℝ) : Sections x →L[ℂ] Sections x :=
  exp ((-Complex.I * (a / physicalS j : ℝ)) • dialOp x j d)

private theorem dialOp_exp_ae (d : Op x.H) (q : ℂ) (v : Sections x) :
    ⇑(exp (q • dialOp x j d) v) =ᵐ[volume] fun X => exp (q • dialAt x j d X) (v X) := by
  let B : Sections x →L[ℂ] Sections x := q • dialOp x j d
  let C (X : Forty) : Op x.H := q • dialAt x j d X
  let F (n : ℕ) := ((n.factorial⁻¹ : ℂ) • B ^ n) v
  have hAct (u : Sections x) : ⇑(B u) =ᵐ[volume] fun X => C X (u X) := by
    filter_upwards [dialOp_apply (j := j) (d := d) u, Lp.coeFn_smul q (dialOp x j d u)]
      with X h₁ h₂
    change (q • dialOp x j d u) X = q • dialAt x j d X (u X)
    rw [h₂, Pi.smul_apply, h₁]
  have hPow (n : ℕ) : ⇑((B ^ n) v) =ᵐ[volume] fun X => (C X ^ n) (v X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ']
      filter_upwards [hAct ((B^n) v), ih] with X h₁ h₂
      change (B ((B^n) v)) X = C X ((C X ^ n) (v X))
      rw [h₁, h₂]
  have hF (n : ℕ) : ⇑(F n) =ᵐ[volume] fun X => ((n.factorial⁻¹ : ℂ) • C X ^ n) (v X) := by
    filter_upwards [hPow n, Lp.coeFn_smul (n.factorial⁻¹ : ℂ) ((B^n) v)] with X h₁ h₂
    change ((n.factorial⁻¹ : ℂ) • (B^n) v) X = (n.factorial⁻¹ : ℂ) • (C X ^ n) (v X)
    rw [h₂, Pi.smul_apply, h₁]
  have hNorm : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      (((n.factorial⁻¹ : ℂ) • B ^ n).le_opNorm v))
      ((norm_expSeries_summable' (𝕂 := ℂ) B).mul_right ‖v‖)
  have hSum : HasSum F (exp B v) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL (ContinuousLinearMap.apply ℂ (Sections x) v)
  have hPoint := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hNorm)
  rw [hSum.tsum_eq] at hPoint
  filter_upwards [hPoint, ae_all_iff.mpr hF] with X hS hF
  have hFiber : HasSum (fun n => ((n.factorial⁻¹ : ℂ) • C X ^ n) (v X)) (exp (C X) (v X)) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) (C X)).mapL (ContinuousLinearMap.apply ℂ x.H.E (v X))
  exact hS.unique (by simpa only [hF] using hFiber)

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}

/-- The same bounded exponential on the section space acts almost
everywhere by the original position-dependent low wait. -/
theorem dialFlow_eq_lowWait (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (a : ℝ) (v : Sections x) :
    ⇑(dialFlow x j U.d a v) =ᵐ[volume] fun X => Canonical.Timing.lowWait U X a (v X) := by
  filter_upwards [dialOp_exp_ae (j := j) U.d (-Complex.I * (a / physicalS j : ℝ)) v] with X hX
  rw [dialFlow, hX]
  unfold Canonical.Timing.lowWait dialAt
  rw [hB, smul_smul, mul_assoc, ← Complex.ofReal_mul]

theorem dialFlow_norm (d : Op x.H) (hd : IsSelfAdjoint d) (a : ℝ) (v : Sections x) :
    ‖dialFlow x j d a v‖ = ‖v‖ := by
  have hD : IsSelfAdjoint (dialOp x j d) := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact dialOp_symmetric hd u v |>.symm
  let q : ℂ := -Complex.I * (a / physicalS j : ℝ)
  have hq : star q = -q := by simp [q, Complex.conj_I]
  have hSkew : q • dialOp x j d ∈ skewAdjoint (Sections x →L[ℂ] Sections x) := by
    rw [skewAdjoint.mem_iff, star_smul, hD.star_eq, hq]
    exact neg_smul q (dialOp x j d)
  exact ((dialFlow x j d a).norm_map_iff_adjoint_comp_self.mpr
    (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hSkew)).1) v

theorem dialFlow_hasDerivAt (d : Op x.H) (h : ℝ) (v : Sections x) (s : ℝ) :
    HasDerivAt (fun s => dialFlow x j d (h * s) v)
      ((-Complex.I * (h / physicalS j : ℝ)) • dialOp x j d (dialFlow x j d (h * s) v)) s := by
  let B : Sections x →L[ℂ] Sections x := (-Complex.I * (h / physicalS j : ℝ)) • dialOp x j d
  have hScale (s : ℝ) : dialFlow x j d (h * s) = exp (s • B) := by
    have he : -Complex.I * ((h * s) / physicalS j : ℝ) =
        (s : ℂ) * (-Complex.I * (h / physicalS j : ℝ)) := by
      push_cast
      ring
    change exp ((-Complex.I * ((h * s) / physicalS j : ℝ)) • dialOp x j d) =
      exp ((s : ℂ) • B)
    rw [he, mul_smul]
  simp only [hScale]
  have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
  have hDeriv := ((ContinuousLinearMap.apply ℂ (Sections x) v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd
  exact hDeriv

end QG.Scalar.Measurements.Laboratory
