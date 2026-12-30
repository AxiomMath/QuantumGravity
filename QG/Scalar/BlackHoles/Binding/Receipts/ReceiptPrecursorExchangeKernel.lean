import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fixed-radius Fourier extraction of the two-particle column and its Weyl cost. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.Approximation QG.Oscillator QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Binding.ReceiptPrecursorExchangeKernel

open ReceiptPrecursorCompactPair (exchange)
open ReceiptPrecursorSwapComparison (exchangeSign exchange_difference)

variable {K : Hilbert} (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))

/-- Labels on a circle of radius one in the reference Weyl plane. -/
def circleLabel (t : ℝ) : Label := (Real.cos t • B.frame 0, Real.sin t • B.frame 0)

private theorem circleLabel_continuous : Continuous (circleLabel B) := by
  unfold circleLabel
  fun_prop

set_option maxHeartbeats 600000 in
private theorem circleKet_continuous : Continuous (fun t : ℝ => ket one_pos B J (circleLabel B t)) := by
  let f : ℝ → Label × K.E := fun t => (circleLabel B t, occupationBasis one_pos J 0)
  have hf : Continuous f := (circleLabel_continuous B).prodMk continuous_const
  simpa only [Function.comp_def, f, QG.Approximation.ket] using (continuous_disp one_pos B J).comp hf

private theorem circleLabel_project (t : ℝ) :
    B.project (circleLabel B t).1 = EuclideanSpace.single 0 (Real.cos t) ∧
    B.project (circleLabel B t).2 = EuclideanSpace.single 0 (Real.sin t) := by
  simp only [circleLabel, project_smul, kick_projection]
  constructor <;> ext i <;> simp [PiLp.single_apply]

/-- Each circular atom uses a Weyl label of norm exactly one. -/
theorem circleLabel_point_norm (t : ℝ) : ‖PlaneAction.point B (circleLabel B t)‖ = 1 := by
  obtain ⟨hq, hp⟩ := circleLabel_project B t
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  change ‖B.project (circleLabel B t).2‖ ^ 2 + ‖-B.project (circleLabel B t).1‖ ^ 2 = _
  rw [hq, hp, norm_neg]
  simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, one_pow]
  exact Real.sin_sq_add_cos_sq t

private def anglePhase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private theorem anglePhase_norm (t : ℝ) : ‖anglePhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private theorem circleLabel_waveSlot (t : ℝ) : waveSlot B (circleLabel B t) 0 = anglePhase t := by
  obtain ⟨hq, hp⟩ := circleLabel_project B t
  rw [waveSlot, hq, hp, anglePhase, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  simp [EuclideanSpace.single, mul_comm Complex.I]

private theorem circleLabel_vacuumCoeff (t : ℝ) :
    projectionCoeff one_pos B J (circleLabel B t) 0 = (Real.exp (-1 / 4) : ℂ) := by
  rw [projection_zero, ← PlaneAction.point_weight, weightG, circleLabel_point_norm]
  norm_num [temp]

private theorem circleLabel_coeff (t : ℝ) (m : Occupation (1 + 0)) :
    projectionCoeff one_pos B J (circleLabel B t) m =
      (anglePhase t) ^ m 0 * projectionCoeff one_pos B J (circleLabel B 0) m := by
  induction m using occupation_induction with
  | zero =>
    rw [circleLabel_vacuumCoeff, circleLabel_vacuumCoeff]
    simp
  | succ m i ih =>
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    apply (mul_left_cancel₀ (normalization_ne one_pos m 0))
    rw [projection_step, circleLabel_waveSlot, ih]
    rw [mul_left_comm (normalization 1 m 0), projection_step, circleLabel_waveSlot]
    simp only [anglePhase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Pi.add_apply, step_self, pow_succ]
    ring

/-- Absolute coefficient of the occupied circular atom. -/
def atomScale : ℝ := 2 * Real.sqrt 2 * Real.exp (1 / 4)

private theorem atomScale_pos : 0 < atomScale := by unfold atomScale; positivity

private theorem atomScale_coeff :
    (atomScale : ℂ) * projectionCoeff one_pos B J (circleLabel B 0) (fun _ => 2) = 1 := by
  have h := ReceiptPrecursorSwapComparison.reference_two_phase B J (circleLabel B 0)
  have hcoord : (PlaneAction.point B (circleLabel B 0)).fst 0 = 0 ∧
      (PlaneAction.point B (circleLabel B 0)).snd 0 = -1 := by
    obtain ⟨hq,hp⟩ := circleLabel_project B 0
    change B.project (circleLabel B 0).2 0 = 0 ∧ (-B.project (circleLabel B 0).1) 0 = -1
    simp [hq, hp]
  rw [hcoord.1, hcoord.2, circleLabel_vacuumCoeff] at h
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  have hcoef : -(((0 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2 = 1 / 2 := by
    rw [hs]
    simp [Complex.I_sq]
  rw [div_pow, ← neg_div, hcoef] at h
  have hExp : (Real.exp (1 / 4) : ℂ) * (Real.exp (-(1 / 4)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    norm_num
  rw [atomScale, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = 2 * (Real.exp (1 / 4) : ℂ) * ((Real.sqrt 2 : ℂ) *
        projectionCoeff one_pos B J (circleLabel B 0) (fun _ => 2)) := by push_cast; ring
    _ = 1 := by
      rw [h]
      calc
        _ = (Real.exp (1 / 4) : ℂ) * (Real.exp (-(1 / 4)) : ℂ) := by ring
        _ = 1 := hExp

private def circleAtom (t : ℝ) : K.E := (atomScale * anglePhase (-2 * t)) • ket one_pos B J (circleLabel B t)

private theorem circleAtom_continuous : Continuous (circleAtom B J) := by
  unfold circleAtom anglePhase
  exact (by fun_prop : Continuous (fun t : ℝ => (atomScale : ℂ) * Complex.exp (Complex.I * ((-2 * t : ℝ) : ℂ)))).smul
    (circleKet_continuous B J)

private def angles := Set.Ioc (0 : ℝ) (2 * Real.pi)

private theorem angleVolume : (volume : Measure ℝ) angles = ENNReal.ofReal (2 * Real.pi) := by
  simp [angles, Real.volume_Ioc]

private theorem angleLength_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]

private theorem intervalCharacter_integral (n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, ite_eq_right hn]
    have he : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I n using 2
      push_cast
      ring
    rw [he, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private theorem circleAtom_projection (m : Occupation (1 + 0)) (t : ℝ) :
    ⟪occupationBasis one_pos J m, circleAtom B J t⟫_ℂ =
      ((atomScale : ℂ) * projectionCoeff one_pos B J (circleLabel B 0) m) *
        Complex.exp (((m 0 : ℤ) - 2 : ℤ) * Complex.I * (t : ℂ)) := by
  rw [circleAtom, inner_smul_right, ← HilbertBasis.repr_apply_apply]
  change (atomScale * anglePhase (-2 * t)) * projectionCoeff one_pos B J (circleLabel B t) m = _
  rw [circleLabel_coeff]
  have hp : anglePhase (-2 * t) * anglePhase t ^ m 0 =
      Complex.exp (((m 0 : ℤ) - 2 : ℤ) * Complex.I * (t : ℂ)) := by
    rw [anglePhase, anglePhase, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← mul_assoc, mul_assoc (atomScale : ℂ), hp]
  ring

/-- The second occupation vector is the exact average of the fixed-radius
Fourier component of the reference coherent orbit. -/
theorem two_eq_circle_average :
    occupationBasis one_pos J (fun _ => 2) = (⨍ t in angles, circleAtom B J t) := by
  have hInt : IntegrableOn (circleAtom B J) angles volume :=
    (circleAtom_continuous B J).integrableOn_Ioc
  apply eqByTotal (basisTotal (occupationBasis one_pos J))
  intro m
  rw [setAverage_eq, ← Complex.coe_smul, inner_smul_right, ← integral_inner hInt]
  change _ = _ * ∫ t in Ioc 0 (2 * Real.pi), _
  rw [← intervalIntegral.integral_of_le angleLength_pos.le]
  simp_rw [circleAtom_projection]
  rw [intervalIntegral.integral_const_mul, intervalCharacter_integral]
  have hv : volume.real angles = 2 * Real.pi := by
    rw [measureReal_def, angleVolume, ENNReal.toReal_ofReal angleLength_pos.le]
  rw [hv]
  by_cases hm : m 0 = 2
  · have he : m = (fun _ => 2) := by
      ext i
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim ..
      subst i
      exact hm
    have hi : (m 0 : ℤ) = 2 := by exact_mod_cast hm
    have hmode : ((m 0 : ℤ) - 2 : ℤ) = 0 := sub_eq_zero.mpr hi
    rw [ite_eq_left hmode, he, atomScale_coeff, one_mul, inner_self_eq_norm_sq_to_K,
      (occupationBasis one_pos J).orthonormal.1]
    exact (Complex.ofReal_mul _ _).symm.trans (by rw [inv_mul_cancel₀ angleLength_pos.ne']; norm_num) |>.symm
  · have he : m ≠ (fun _ => 2) := fun h => hm (congrFun h 0)
    have hmode : ((m 0 : ℤ) - 2 : ℤ) ≠ 0 := by
      intro h
      exact hm (by exact_mod_cast (sub_eq_zero.mp h))
    rw [ite_eq_right hmode, mul_zero, mul_zero, (occupationBasis one_pos J).orthonormal.2 he]

private theorem zeroKet : ket one_pos B J 0 = occupationBasis one_pos J 0 := by
  rw [QG.Approximation.ket, disp_zero]

private theorem zeroPoint : PlaneAction.point B 0 = 0 := by
  simp [PlaneAction.point, project_zero]

private theorem ket_norm (z : Label) : ‖ket one_pos B J z‖ = 1 := by
  rw [QG.Approximation.ket, (disp one_pos B J z).norm_map]
  exact (occupationBasis one_pos J).orthonormal.1 0

/-- The reference vector for the signed exchange has finite coherent
approximations with a common unit radius and coefficient budget. -/
theorem exists_signed_approximation {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (z : ι → Label),
      (∀ i, ‖PlaneAction.point B (z i)‖ ≤ 1) ∧ (∑ i, ‖a i‖) = 1 + atomScale ∧
      ‖(occupationBasis one_pos J 0 + occupationBasis one_pos J (fun _ => 2)) -
        ∑ i, a i • ket one_pos B J (z i)‖ < δ := by
  let S := convexHull ℝ (Set.range (circleAtom B J))
  have hd : occupationBasis one_pos J (fun _ => 2) ∈ closure S := by
    rw [two_eq_circle_average B J]
    have h₀ : volume angles ≠ 0 := by rw [angleVolume]; exact ne_of_gt (ENNReal.ofReal_pos.mpr angleLength_pos)
    have ht : volume angles ≠ ∞ := by rw [angleVolume]; exact ENNReal.ofReal_ne_top
    exact (convex_convexHull ℝ _).set_average_mem_closure h₀ ht
      (Eventually.of_forall fun t => subset_convexHull ℝ _ ⟨t, rfl⟩)
      (circleAtom_continuous B J).integrableOn_Ioc
  obtain ⟨y, hy, hDy⟩ := Metric.mem_closure_iff.mp hd δ hδ
  obtain ⟨ι, hι, w, u, hw, hws, hu, hyu⟩ := mem_convexHull_iff_exists_fintype.mp hy
  let := hι
  choose t ht using hu
  let a : Option ι → ℂ := fun i => i.elim 1 fun j => (w j : ℂ) * (atomScale * anglePhase (-2 * t j))
  let z : Option ι → Label := fun i => i.elim 0 fun j => circleLabel B (t j)
  refine ⟨Option ι, inferInstance, a, z, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | none => simp [z, zeroPoint]
    | some i => exact (circleLabel_point_norm B (t i)).le
  · rw [Fintype.sum_option]
    change ‖(1 : ℂ)‖ + ∑ i, ‖(w i : ℂ) * (atomScale * anglePhase (-2 * t i))‖ = _
    simp_rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _),
      Real.norm_of_nonneg atomScale_pos.le, anglePhase_norm, mul_one]
    rw [← Finset.sum_mul, hws, one_mul]
  · have hsum : (∑ i, a i • ket one_pos B J (z i)) = occupationBasis one_pos J 0 + y := by
      rw [Fintype.sum_option, ← hyu]
      change (1 : ℂ) • ket one_pos B J 0 + ∑ i, a (some i) • ket one_pos B J (z (some i)) = _
      rw [one_smul, zeroKet]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← ht i, circleAtom, ← Complex.coe_smul, smul_smul]
      rfl
    rw [hsum, add_sub_add_left_eq_sub]
    simpa only [dist_eq_norm] using hDy

/-- The fixed Gaussian moment used in the weighted Lebesgue comparison. -/
def gaussianExchangeMoment (m : ℕ) : ℝ :=
  ∫ w : PhaseSpace (1 + 0), weightG 1 w * (1 + ‖w‖) ^ m

theorem gaussianExchangeMoment_integrable (m : ℕ) :
    Integrable (fun w : PhaseSpace (1 + 0) => weightG 1 w * (1 + ‖w‖) ^ m) := by
  apply (exp_weight_int (n := 1 + 0) one_pos (m : ℝ)).mono'
    (((weightG_continuous (n := 1 + 0) 1).mul (by fun_prop)).aestronglyMeasurable)
  refine Eventually.of_forall fun w => ?_
  change ‖weightG 1 w * (1 + ‖w‖) ^ m‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (weightG_pos 1 w).le (by positivity))]
  apply mul_le_mul_of_nonneg_left _ (weightG_pos 1 w).le
  change (1 + ‖w‖) ^ m ≤ Real.exp ((m : ℝ) * ‖w‖)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ‖w‖) m

private theorem gaussianExchangeMoment_nonneg (m : ℕ) : 0 ≤ gaussianExchangeMoment m := by
  apply integral_nonneg
  intro w
  exact mul_nonneg (weightG_pos 1 w).le (by positivity)

/-- A polynomial Weyl estimate on a common entering vector implies a
Lipschitz estimate for the exact signed swaps, with a fixed Gaussian moment
and a coefficient independent of the comparison and the entering vector. -/
theorem signed_exchange_difference {H : Hilbert} (ht : Total (ket one_pos B J))
    (A C : PlaneAction H (1 + 0)) (U V : Unitary H H)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) = exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    (hV : ∀ i v, V ((C.columns B J ht).V i v) = exchangeSign (-1) i • (C.columns B J ht).V (exchange i) v)
    (v : H.E) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ∀ t, ‖A.W t v - C.W t v‖ ≤ ε * (1 + ‖t‖) ^ m) :
    ‖U v - V v‖ ≤ (1 + atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
      (ε * 3 ^ m) * gaussianExchangeMoment m) := by
  let d := occupationBasis one_pos J 0 + occupationBasis one_pos J (fun _ => 2)
  let M := 1 + atomScale
  let D := 2 * (‖d‖ + M) * ‖v‖
  let G := ‖(gVolume 1 (1 + 0))⁻¹‖ * (ε * 3 ^ m) * gaussianExchangeMoment m
  have hM : 0 ≤ M := by dsimp [M]; linarith [atomScale_pos]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change ‖U v - V v‖ ≤ M ^ 2 * G
  refine le_of_forall_pos_le_add fun η hη => ?_
  let δ := η / (D + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨ι, hι, a, z, hz, ha, hd⟩ := exists_signed_approximation B J hδ
  let := hι
  let x := ∑ i, a i • ket one_pos B J (z i)
  have hx : ‖x‖ ≤ M := by
    change ‖∑ i, a i • ket one_pos B J (z i)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, ket_norm, mul_one, ha, M, le_refl]
  have hmain := exchange_difference B J ht A C U V (σ := -1) (Or.inr rfl)
    hU hV Finset.univ a z v m ε hε hW
  simp only [neg_one_smul, sub_neg_eq_add] at hmain
  change ‖U v - V v‖ ≤ 2 * (‖d‖ + ‖x‖) * ‖d - x‖ * ‖v‖ + _ at hmain
  refine hmain.trans ?_
  have he : 2 * (‖d‖ + ‖x‖) * ‖d - x‖ * ‖v‖ ≤ η := by
    calc
      _ ≤ 2 * (‖d‖ + M) * δ * ‖v‖ := by gcongr
      _ = D * δ := by dsimp [D]; ring
      _ ≤ (D + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by dsimp [δ]; field_simp
  suffices hb : _ ≤ M ^ 2 * G by linarith
  calc
    _ ≤ ∑ i, ∑ j, (‖a i‖ * ‖a j‖) * G := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_conj]
      dsimp only [G, gaussianExchangeMoment]
      have hc : 1 + ‖PlaneAction.point B (z i)‖ + ‖PlaneAction.point B (z j)‖ ≤ 3 := by linarith [hz i, hz j]
      gcongr
      exact gaussianExchangeMoment_nonneg m
    _ = ∑ i, ‖a i‖ * ((∑ j, ‖a j‖) * G) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = M ^ 2 * G := by
      rw [← Finset.sum_mul, ha]
      dsimp [M, G]
      ring

end QG.Scalar.Binding.ReceiptPrecursorExchangeKernel
