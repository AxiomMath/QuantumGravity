import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeGraph
import QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
import QG.Spectral.Calculus

/-! The dual minimizer on the same carrier as the closed relative form. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert} {s hbar : ℝ}

open private re_inner_twice_le re_inner_twice_le_weighted from QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent

private def dualFilter (s : ℝ) (k : ℝ) : ℂ := (s / (s + max 0 k) : ℝ)

private theorem dualFilter_bb (hs : 0 < s) : IsBoundedBorel (dualFilter s) := by
  refine ⟨by unfold dualFilter; fun_prop, 1, fun k => ?_⟩
  rw [dualFilter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (le_max_left _ _))

/-- Exact minimum of the quadratic dual problem on the full spectral form
domain, with value taken in the input vector's original spectral law. -/
theorem areaDualForm_minimum (A : Spectrum H) (hA : A.nonnegative) (hs : 0 < s) (b : H.E) :
    ∃ u r : H.E, Graph A.root u r ∧
      ‖b-u‖^2 + s⁻¹ * ‖r‖^2 = ∫ k, k / (s+k) ∂A.law b ∧
      ∀ z t : H.E, Graph A.root z t →
        ‖b-u‖^2 + s⁻¹ * ‖r‖^2 ≤ ‖b-z‖^2 + s⁻¹ * ‖t‖^2 := by
  let f := dualFilter s
  let u := A.bounded f b
  have hf : IsBoundedBorel f := dualFilter_bb hs
  have hu : Graph (A.mult f) b u := graphBounded A hf b
  have hdiff : Graph (A.mult (1 - f)) b (b-u) := by
    simpa [sub_eq_add_neg, neg_one_smul] using
      (graphAdd bbOne.1 (hf.1.const_smul (-1 : ℂ)) (graphOne A b) (graphSmul hf.1 hu (-1)))
  have hOp : Graph A.operator u ((s : ℂ) • (b-u)) := by
    apply (graphProduct hf.1 freqMeas hu).mpr
    refine (graphCongr A (hf := freqMeas.mul hf.1) (hg := (bbOne.1.sub hf.1).const_smul (s : ℂ)) ?_).mpr
      (graphSmul (bbOne.1.sub hf.1) hdiff (s : ℂ))
    filter_upwards [positiveAE hA b] with k hk
    have hs' : 0 < s + k := by positivity
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
      freq, f, dualFilter, max_eq_right hk, smul_eq_mul]
    norm_cast
    field_simp
    ring
  obtain ⟨r,hr⟩ := graphExists.mp (operatorToRoot hA hOp.choose)
  refine ⟨u,r,hr,?_,?_⟩
  · let := A.finite b
    have hm : IsBoundedBorel (rad * f) := by
      refine ⟨radMeas.mul hf.1, max 1 s, fun k => ?_⟩
      have hp : 0 ≤ max 0 k := le_max_left _ _
      have hk : (Real.sqrt k)^2 = max 0 k := by
        rcases le_total 0 k with hk | hk
        · rw [max_eq_right hk, Real.sq_sqrt hk]
        · rw [max_eq_left hk, Real.sqrt_eq_zero_of_nonpos hk]; ring
      have hroot : Real.sqrt k ≤ 1 + max 0 k := by
        nlinarith [sq_nonneg (Real.sqrt k - 1)]
      simp only [Pi.mul_apply, norm_mul, rad, f, dualFilter, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ s / (s + max 0 k))]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        Real.sqrt k * s ≤ (1 + max 0 k) * s := mul_le_mul_of_nonneg_right hroot hs.le
        _ = s + s * max 0 k := by ring
        _ ≤ max 1 s * s + max 1 s * max 0 k :=
          add_le_add (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 s) hs.le)
            (mul_le_mul_of_nonneg_right (le_max_right 1 s) hp)
        _ = max 1 s * (s + max 0 k) := by ring
    have hR : Graph (A.mult (rad * f)) b r := (graphProduct hf.1 radMeas hu).mp hr
    have hf' : IsBoundedBorel (1 - f) := ⟨bbOne.1.sub hf.1, 2, fun k =>
      (norm_sub_le _ _).trans (by
        have hk := (show ∀ k, ‖dualFilter s k‖ ≤ 1 from fun k => by
          rw [dualFilter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (le_max_left _ _))) k
        simp only [Pi.one_apply, norm_one]
        linarith)⟩
    rw [graphNorm A hf'.1 hdiff, graphNorm A hm.1 hR, ← integral_const_mul,
      ← integral_add ((A.domain _ hf'.1 _).mp hdiff.choose)
        (((A.domain _ hm.1 _).mp hR.choose).const_mul s⁻¹)]
    apply integral_congr_ae
    filter_upwards [positiveAE hA b] with k hk
    have hsk : 0 < s+k := by positivity
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, norm_mul, mul_pow, radSq hk,
      f, dualFilter, max_eq_right hk]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    ring
  · intro z t hz
    have hi := (formOperatorPair hA hz.choose hOp).mp ⟨t,r,hz,hr,rfl⟩
    have hi' := congrArg Complex.re hi
    simp only [inner_smul_right, Complex.re_ofReal_mul] at hi'
    have hi0 : Complex.re ⟪r,r⟫_ℂ = s * Complex.re ⟪u,b-u⟫_ℂ := by
      have h := (formOperatorPair hA hr.choose hOp).mp ⟨r,r,hr,hr,rfl⟩
      simpa only [inner_smul_right, Complex.re_ofReal_mul] using (congrArg Complex.re h).symm
    have he : Complex.re ⟪t-r,r⟫_ℂ = s * Complex.re ⟪z-u,b-u⟫_ℂ := by
      simp only [inner_sub_left, Complex.sub_re]
      rw [← hi', hi0]
      ring
    have hf : Complex.re ⟪b-u,z-u⟫_ℂ = Complex.re ⟪z-u,b-u⟫_ℂ := by
      rw [← inner_conj_symm (z-u) (b-u), Complex.conj_re]
    have hg : Complex.re ⟪t-r,r⟫_ℂ = Complex.re ⟪t,r⟫_ℂ - ‖r‖^2 := by
      rw [inner_sub_left, Complex.sub_re]
      congr 1
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (x := r)).symm
    have hn : ‖b-z‖^2 =
        ‖b-u‖^2 - 2 * Complex.re ⟪b-u,z-u⟫_ℂ + ‖z-u‖^2 := by
      have h := norm_sub_sq (𝕜 := ℂ) (b-u) (z-u)
      rw [sub_sub_sub_cancel_right] at h
      exact h
    have hc : s⁻¹ * Complex.re ⟪t-r,r⟫_ℂ = Complex.re ⟪z-u,b-u⟫_ℂ := by
      rw [he, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    rw [hg, mul_sub] at hc
    have ht : ‖t-r‖^2 = ‖t‖^2 - 2 * Complex.re ⟪t,r⟫_ℂ + ‖r‖^2 :=
      norm_sub_sq (𝕜 := ℂ) t r
    have hprice : ‖b-z‖^2 + s⁻¹ * ‖t‖^2 =
        (‖b-u‖^2 + s⁻¹ * ‖r‖^2) + (‖z-u‖^2 + s⁻¹ * ‖t-r‖^2) := by
      rw [hn, hf, ht]
      linear_combination 2 * hc
    rw [hprice]
    exact le_add_of_nonneg_right (by positivity)

/-- Enlargement of the commutant gives a pointwise upper bound on each
original relative trial, for arbitrary comparison and input vectors. -/
theorem screenRelativeGraph_bound (F : Fock H hbar) (S : StandardSubspace dialScreen)
    (v : H.E) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    ∃ A : Spectrum H, A.nonnegative ∧
      (∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M F.o v) ∧
      (∀ x a r, (x,a) ∈ relativePairGraph M F.o v → Graph A.root x r → ‖r‖ ^ 2 = ‖a‖ ^ 2) ∧
      ∀ (s : ℝ), 0 < s → ∀ (b : H.E) (X : Op H), X.adjoint ∈ M →
        areaColumnTrial s b v F.o X ≤ ∫ k, k / (s+k) ∂A.law b := by
  intro M
  obtain ⟨A,hA,hDomain,hNorm⟩ := screenRelativeGraph_positive_spectrum F S v J
  refine ⟨A,hA,hDomain,hNorm,fun s hs b X hX => ?_⟩
  obtain ⟨u,r,hr,he,_⟩ := areaDualForm_minimum A hA hs b
  obtain ⟨a,ha⟩ := (hDomain u).mp hr.choose
  have hp : ⟪X.adjoint F.o,a⟫_ℂ = ⟪u,X v⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using relativePairGraph_pair ha hX
  have hspl : (Complex.re ⟪b,X v⟫_ℂ) =
      (Complex.re ⟪b-u,X v⟫_ℂ) + (Complex.re ⟪X.adjoint F.o,a⟫_ℂ) := by
    rw [hp, inner_sub_left, Complex.sub_re, sub_add_cancel]
  rw [← he, hNorm _ _ _ ha hr, areaColumnTrial, hspl]
  have hfirst := re_inner_twice_le (H := H) (b-u) (X v)
  have hsecond := re_inner_twice_le_weighted (H := H) (X.adjoint F.o) a hs
  linarith only [hfirst,hsecond]

/-- Domination of nonnegative closed forms on a common carrier gives
pointwise domination of their bounded relative resolvent costs. -/
theorem areaDualForm_resolvent_le (A B : Spectrum H) (hA : A.nonnegative) (hB : B.nonnegative)
    (hAB : ∀ z t, Graph B.root z t → ∃ r, Graph A.root z r ∧ ‖r‖ ≤ ‖t‖)
    (hs : 0 < s) (b : H.E) :
    (∫ k, k / (s+k) ∂A.law b) ≤ ∫ k, k / (s+k) ∂B.law b := by
  obtain ⟨u,r,_,hAeq,hAmin⟩ := areaDualForm_minimum A hA hs b
  obtain ⟨z,t,ht,hBeq,_⟩ := areaDualForm_minimum B hB hs b
  obtain ⟨w,hw,hle⟩ := hAB z t ht
  rw [← hAeq, ← hBeq]
  exact (hAmin z w hw).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (inv_nonneg.mpr hs.le)) _)

end QG.Scalar.Laboratory.Enlargement
