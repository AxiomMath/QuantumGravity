import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationJointSpectator
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The coherent matrix estimate for the squared annular symbol bound. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open Scattering
open private occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

section Estimates
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [∀ j, DecidableEq (I j)] in
private theorem responseCalibration_jointAnalysis_continuous
    (R : Finset (∀ j, I j → ℕ)) (u : (∀ j, I j → ℕ) → E) :
    Continuous (responseCalibrationJointAnalysis I R u) := by
  have hCoeff (j : J) (a : I j → ℕ) :
      Continuous (responseCalibrationCoherentCoeff a : (I j → ℂ) → ℂ) := by
    unfold responseCalibrationCoherentCoeff responseCalibrationRadiusSq occupationCoefficient
    fun_prop
  unfold responseCalibrationJointAnalysis
  exact continuous_finsetSum _ fun a _ =>
    (Complex.continuous_conj.comp (continuous_finsetProd _ fun j _ =>
      (hCoeff j (a j)).comp (continuous_apply j))).smul continuous_const

/-- Apply Cauchy--Schwarz with the squared symbol on the occupied
input and the coherent identity on the other endpoint. Each $l_j$
counts the quintic slots in annulus $j$. The same estimate on the
opposite endpoint follows by conjugating the symbol and switching
the two endpoints. This is the anti-normal coherent matrix bound. -/
theorem responseCalibration_coherent_matrix_le
    (R T : Finset (∀ j, I j → ℕ)) (u v : (∀ j, I j → ℕ) → E)
    (l n : J → ℕ) (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j)
    (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (r : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (P : (∀ j, I j → ℂ) → ℂ) (hP : Measurable P)
    (hb : ∀ z, ‖P z‖ ^ 2 ≤ C^2 *
      ∏ j, ((s j / r^2) * responseCalibrationRadiusSq (z j)) ^ l j) :
    ‖∫ z, P z * ⟪responseCalibrationJointAnalysis I T v z,
        responseCalibrationJointAnalysis I R u z⟫_ℂ‖ ≤
      (∏ j, Real.pi ^ Fintype.card (I j)) * C *
        Real.sqrt (∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^l j) *
        Real.sqrt (∑ a ∈ R, ‖u a‖^2) * Real.sqrt (∑ a ∈ T, ‖v a‖^2) := by
  let f (z : ∀ j, I j → ℂ) := ‖P z‖ * ‖responseCalibrationJointAnalysis I R u z‖
  let g (z : ∀ j, I j → ℂ) := ‖responseCalibrationJointAnalysis I T v z‖
  let W (z : ∀ j, I j → ℂ) := (∏ j, ((s j / r^2) * responseCalibrationRadiusSq (z j)) ^ l j) *
    ‖responseCalibrationJointAnalysis I R u z‖ ^ 2
  let πd := ∏ j, Real.pi ^ Fintype.card (I j)
  let K := ∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^l j
  let U := ∑ a ∈ R, ‖u a‖^2
  let V := ∑ a ∈ T, ‖v a‖^2
  have hf₀ (z) : 0 ≤ f z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hg₀ (z) : 0 ≤ g z := norm_nonneg _
  have hfM : AEStronglyMeasurable f volume :=
    hP.norm.aestronglyMeasurable.mul (responseCalibration_jointAnalysis_continuous I R u).norm.aestronglyMeasurable
  have hgM : AEStronglyMeasurable g volume :=
    (responseCalibration_jointAnalysis_continuous I T v).norm.aestronglyMeasurable
  have hW := responseCalibration_joint_spectator_divided I R u l n hn s hs r
  have hgSq : Integrable (fun z => g z ^ 2) ∧ (∫ z, g z ^ 2) = πd * V := by
    simpa only [g, πd, V, pow_zero, Finset.prod_const_one, one_mul, Nat.ascFactorial_zero, Nat.cast_one] using
      responseCalibration_joint_spectator_moment I T v (fun _ => 0)
  have hLE (z) : f z ^ 2 ≤ C^2 * W z := by
    dsimp only [f, W]
    rw [mul_pow ‖P z‖ _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)
  have hfSq : Integrable (fun z => f z ^ 2) :=
    (hW.1.const_mul (C^2)).mono' (hfM.pow 2) <| ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hLE z
  have hf : MemLp f 2 volume := (memLp_two_iff_integrable_sq hfM).mpr hfSq
  have hg : MemLp g 2 volume := (memLp_two_iff_integrable_sq hgM).mpr hgSq.1
  have hI : ‖∫ z, P z * ⟪responseCalibrationJointAnalysis I T v z,
        responseCalibrationJointAnalysis I R u z⟫_ℂ‖ ≤ ∫ z, f z * g z := by
    apply norm_integral_le_of_norm_le (hf.integrable_mul hg)
    exact ae_of_all _ fun z => by
      rw [norm_mul]
      calc
        _ ≤ ‖P z‖ * (‖responseCalibrationJointAnalysis I T v z‖ *
            ‖responseCalibrationJointAnalysis I R u z‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = _ := by
          change _ = f z * g z
          dsimp only [f, g]
          ring
  have hF : (∫ z, f z ^ 2) ≤ C^2 * (πd * K * U) := by
    refine (integral_mono hfSq (hW.1.const_mul _) hLE).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW.2 (sq_nonneg _)
  have hπ : 0 ≤ πd := Finset.prod_nonneg fun _ _ => pow_nonneg Real.pi_pos.le _
  have hK : 0 ≤ K := Finset.prod_nonneg fun j _ =>
    pow_nonneg (mul_nonneg (div_nonneg (hs j) (sq_nonneg _)) (Nat.cast_nonneg _)) _
  refine hI.trans ((integral_mul_le_sqrt_integral_sq_mul hf hg hf₀ hg₀).trans ?_)
  rw [hgSq.2]
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC,
    Real.sqrt_mul (mul_nonneg hπ hK), Real.sqrt_mul hπ,
    Real.sqrt_mul hπ]
  calc
    _ = (Real.sqrt πd)^2 * C * Real.sqrt K * Real.sqrt U * Real.sqrt V := by ring
    _ = _ := by rw [Real.sq_sqrt hπ]

omit [∀ j, DecidableEq (I j)] in
/-- Square the five separate ladder factors and collect repeated annuli.
Every slot in the ordered assignment contributes one power of its
annular squared radius. -/
theorem responseCalibration_five_slot_square [DecidableEq J]
    (slot : Fin 5 → J) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (r : ℝ) (z : ∀ j, I j → ℂ) :
    (∏ a : Fin 5, Real.sqrt (s (slot a)) *
      Real.sqrt (responseCalibrationRadiusSq (z (slot a))) / r)^2 =
      ∏ j, ((s j / r^2) * responseCalibrationRadiusSq (z j))^
        (Finset.univ.filter (fun a => slot a = j)).card := by
  rw [← Finset.prod_pow, ← Finset.prod_fiberwise' Finset.univ slot (fun j =>
    (Real.sqrt (s j) * Real.sqrt (responseCalibrationRadiusSq (z j)) / r)^2)]
  apply Finset.prod_congr rfl
  intro j _
  have hz : 0 ≤ responseCalibrationRadiusSq (z j) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Finset.prod_const, div_pow, mul_pow, Real.sq_sqrt (hs j), Real.sq_sqrt hz]
  congr 1
  ring

/-- The finite coherent matrix bound in the form used by the deterministic five-leg
inequality. The factor $C$ includes the inner pair taper, the small-leg gain and the signed
incident cost. The assignment can repeat a radius and then uses its coherent vector in
every corresponding slot. -/
theorem responseCalibration_five_coherent_matrix_le [DecidableEq J]
    (R T : Finset (∀ j, I j → ℕ)) (u v : (∀ j, I j → ℕ) → E)
    (slot : Fin 5 → J) (n : J → ℕ) (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j)
    (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (r C : ℝ) (hC : 0 ≤ C)
    (P : (∀ j, I j → ℂ) → ℂ) (hP : Measurable P)
    (hb : ∀ z, ‖P z‖ ≤ C * ∏ a : Fin 5, Real.sqrt (s (slot a)) *
      Real.sqrt (responseCalibrationRadiusSq (z (slot a))) / r) :
    let l (j : J) := (Finset.univ.filter (fun a => slot a = j)).card
    ‖∫ z, P z * ⟪responseCalibrationJointAnalysis I T v z,
        responseCalibrationJointAnalysis I R u z⟫_ℂ‖ ≤
      (∏ j, Real.pi ^ Fintype.card (I j)) * C *
        Real.sqrt (∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^l j) *
        Real.sqrt (∑ a ∈ R, ‖u a‖^2) * Real.sqrt (∑ a ∈ T, ‖v a‖^2) := by
  intro l
  apply responseCalibration_coherent_matrix_le I R T u v l n hn s hs r C hC P hP
  intro z
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2).trans_eq ?_
  rw [mul_pow, responseCalibration_five_slot_square I slot s hs r z]

end Estimates

end QG.Scalar.Fields
