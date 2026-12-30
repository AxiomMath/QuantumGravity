import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorSeparation
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularSupNorm

/-! Homogeneous Cartesian representatives of the physical angular rows. -/

noncomputable section

open Finset MvPolynomial QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Barriers QG.Scalar.Laboratory
open QG.Scalar.Evaporation.TerminalTensorHarmonics QG.Scalar.Evaporation.TerminalAngularTranslation
open QG.Scalar.Evaporation.TerminalPhysicalReflection QG.Scalar.Evaporation.TerminalAngularSupNorm

namespace QG.Scalar.Measurements.Area.LowBlock

open private parityLift eval_parityLift_add antipode eval_homogeneous_antipode
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorSeparation

def harmonicLiftDegree (j : ModeIndex) : ℕ :=
  j.degree + (if j.type = .odd then 3 else 2)

theorem harmonicLiftDegree_parity (j : ModeIndex) :
    (-1 : ℝ)^(harmonicLiftDegree j) = angularParity j := by
  by_cases hj : j.type = .odd <;>
    simp only [harmonicLiftDegree, angularParity, hj, ite_true, ite_false, pow_add] <;> ring

private theorem component_sphere_polynomial (j : ModeIndex) (a : Component) :
    ∃ P : CartesianPolynomial, P.totalDegree ≤ j.degree+2 ∧
      ∀ u : Angle, angularFiber modes j u.val a = restrictSpherePolynomial P u := by
  by_cases hj : j.type = .scalar
  · rcases a with a | ⟨⟩
    · exact ⟨0, by simp, fun _ => by simp [angularFiber,hj]⟩
    · let P := normalizedHarmonicPolynomial j.degree j.component
      refine ⟨P.val.val, P.val.property.totalDegree_le.trans (Nat.le_add_right _ _), fun u => ?_⟩
      simp only [angularFiber, hj, ite_true, Sum.elim_inr, Harmonics.atMode]
      exact (solidHarmonic_apply ⟨j.degree,j.component⟩ u).symm
  · exact tensorFiber_cartesian_polynomial j hj a

private theorem parityLift_homogeneous_of_totalDegree {n : ℕ}
    (P : CartesianPolynomial) (hP : P.totalDegree ≤ n) (p : ℕ) :
    (parityLift (n/2) p P).IsHomogeneous (2*(n/2)+p) := by
  unfold parityLift
  apply IsHomogeneous.sum
  intro i hi
  by_cases h : i % 2 = p
  · rw [ite_eq_left h]
    have hi' := mem_range.mp hi
    rw [show 2*(n/2)+p = 2*(n/2-i/2)+i by omega]
    exact (radiusSquared_homogeneous.pow (n/2-i/2)).mul (homogeneousComponent_isHomogeneous i P)
  · rw [ite_eq_right h]
    exact isHomogeneous_zero Axis ℝ _

private theorem exists_homogeneous_component_on_sphere (j : ModeIndex) (a : Component) :
    ∃ P : CartesianPolynomial, P.IsHomogeneous (harmonicLiftDegree j) ∧
      ∀ u : Angle, angularFiber modes j u.val a = restrictSpherePolynomial P u := by
  obtain ⟨P,hP,hval⟩ := component_sphere_polynomial j a
  let n := harmonicLiftDegree j
  have hdeg : P.totalDegree ≤ n := hP.trans (by unfold n harmonicLiftDegree; split <;> omega)
  let E := parityLift (n/2) 0 P
  let O := parityLift (n/2) 1 P
  have hE : E.IsHomogeneous (2*(n/2)) := by
    simpa only [add_zero] using parityLift_homogeneous_of_totalDegree P hdeg 0
  have hO : O.IsHomogeneous (2*(n/2)+1) := parityLift_homogeneous_of_totalDegree P hdeg 1
  have hsum (u : Angle) : restrictSpherePolynomial E u + restrictSpherePolynomial O u =
      angularFiber modes j u.val a := by
    have h := DFunLike.congr_fun (eval_parityLift_add (n/2) P) u
    simpa only [ContinuousMap.add_apply, hval u] using h
  have hsignE : (-1 : ℝ)^(2*(n/2)) = 1 := by rw [pow_mul]; norm_num
  have hsignO : (-1 : ℝ)^(2*(n/2)+1) = -1 := by rw [pow_succ, hsignE, one_mul]
  have href (u : Angle) : restrictSpherePolynomial E u - restrictSpherePolynomial O u =
      angularParity j * angularFiber modes j u.val a := by
    have hs := hsum (antipode u)
    rw [eval_homogeneous_antipode hE, eval_homogeneous_antipode hO, hsignE, hsignO,
      one_mul, neg_one_mul] at hs
    change _ = angularFiber modes j (-u.val) a at hs
    rw [angularFiber_neg] at hs
    exact hs
  have hsign : (-1 : ℝ)^n = angularParity j := harmonicLiftDegree_parity j
  by_cases hn : n % 2 = 0
  · have hn' : n = 2*(n/2) := by omega
    have hp : angularParity j = 1 := by
      rw [hn', hsignE] at hsign
      exact hsign.symm
    refine ⟨E,by change E.IsHomogeneous n; rw [hn']; exact hE,fun u => ?_⟩
    have hr := href u
    rw [hp, one_mul] at hr
    linarith only [hsum u, hr]
  · have hn' : n = 2*(n/2)+1 := by omega
    have hp : angularParity j = -1 := by
      rw [hn', hsignO] at hsign
      exact hsign.symm
    refine ⟨O,by change O.IsHomogeneous n; rw [hn']; exact hO,fun u => ?_⟩
    have hr := href u
    rw [hp, neg_one_mul] at hr
    linarith only [hsum u, hr]

/-- A homogeneous real representative of each canonical harmonic component,
with the normalization radius restored in the actual Cartesian coordinates. -/
theorem exists_homogeneous_harmonicLift (j : ModeIndex) (a : Component) :
    ∃ P : MvPolynomial Axis ℝ, P.IsHomogeneous (harmonicLiftDegree j) ∧
      ∀ x : Space3, x ≠ 0 →
        MvPolynomial.eval (fun i => x i) P =
          ‖x‖^(harmonicLiftDegree j) * angularFiber modes j (‖x‖⁻¹ • x) a := by
  obtain ⟨P,hP,hval⟩ := exists_homogeneous_component_on_sphere j a
  refine ⟨P,hP,fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Angle := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩
  have he : ‖x‖ • u.val = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  change polynomialFunction P x = ‖x‖^(harmonicLiftDegree j) * angularFiber modes j u.val a
  conv_lhs => rw [← he, polynomialFunction_homogeneous hP]
  rw [hval u]
  rfl

theorem exists_harmonicLift (j : ModeIndex) (a : Component) :
    ∃ P : MvPolynomial Axis ℝ, P.totalDegree ≤ harmonicLiftDegree j ∧
      ∀ x : Space3, x ≠ 0 →
        MvPolynomial.eval (fun i => x i) P =
          ‖x‖^(harmonicLiftDegree j) * angularFiber modes j (‖x‖⁻¹ • x) a := by
  obtain ⟨P,hP,he⟩ := exists_homogeneous_harmonicLift j a
  exact ⟨P,hP.totalDegree_le,he⟩

/-- A common quadratic bound on all canonical angular components in the
actual solid-angle normalization. -/
theorem exists_angularFiber_sphere_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ModeIndex, ∀ u : Angle, ∀ a : Component,
      |angularFiber modes j u.val a| ≤ C*((j.degree : ℝ)+3)^2 := by
  obtain ⟨C,hC,h⟩ := canonicalCut_pointwise_le
  refine ⟨C,hC,fun j u a => ?_⟩
  let row (n : Angle) (b : Component) := (angularFiber modes j n.val b : ℂ)
  have hl2 : solidL2Norm (packedAngular row) = 1 := by
    have hh := solidL2Norm_modeSum_sq (modes := modes) {j} (fun _ => 1)
    have hs : (fun n => ∑ i ∈ ({j} : Finset ModeIndex),
        (1 : ℂ) • QG.Scalar.Records.solidModeVector modes i n) = packedAngular row := by
      funext n
      simp only [sum_singleton, one_smul, QG.Scalar.Records.solidModeVector, packedAngular, row]
    rw [hs, sum_singleton, norm_one, one_pow] at hh
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (hh.trans (one_pow 2).symm)
  have hr : ‖row u a‖ ≤ C*((j.degree : ℝ)+3)^2 := by
    by_cases hj : j.type = .scalar
    · have hm : row ∈ scalarModeCutSpan j.degree := Submodule.subset_span
        ⟨⟨j,hj,le_rfl⟩,rfl⟩
      simpa only [add_zero, hl2, mul_one] using h hm (Submodule.zero_mem _) u a
    · have hm : row ∈ tensorCutSpan j.degree := Submodule.subset_span
        ⟨⟨j,hj,le_rfl⟩,rfl⟩
      simpa only [zero_add, hl2, mul_one] using h (Submodule.zero_mem _) hm u a
  simpa only [row, Complex.norm_real, Real.norm_eq_abs] using hr

end QG.Scalar.Measurements.Area.LowBlock
