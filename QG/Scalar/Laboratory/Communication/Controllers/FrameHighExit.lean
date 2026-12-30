import QG.Scalar.Laboratory.Communication.Controllers.FrameMoment
import QG.Scalar.Laboratory.Controls.LabClockFit
import QG.Scalar.Laboratory.Controls.LabFrameCarrierGuard

/-! The second-moment estimate for exits from the original high support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private FrameL2 from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation
open private QG.Scalar.Laboratory.clock_mass_units from QG.Scalar.Laboratory.Controls.LabClockFit

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {j : ℕ}

private def frameDisplacement (c : Constants) (j : ℕ) (p : Forty) (i : Fin 40) : Space3 :=
  c.length • p i - (side i * bandSlot j i) • axis 2

private theorem frameDisplacement_coordinate (p : Forty) (i : Fin 40) (k : Axis) :
    frameDisplacement c j p i k = c.length * p i k - side i * bandSlot j i * (axis k) 2 := by
  have hAxis : (axis 2) k = (axis k) 2 := by
    simp only [axis, PiLp.single_apply, eq_comm]
  simp only [frameDisplacement, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hAxis]

private theorem frame_highSet_measurable :
    MeasurableSet {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2} := by
  have hHigh : MeasurableSet {p : Forty | highSupport c j p} := by
    rw [show {p : Forty | highSupport c j p} = ⋂ i : Fin 40,
      {p : Forty | |c.length * ‖p i‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)} by
        ext p
        simp [highSupport]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt ((measurable_pi_apply i).norm.const_mul _ |>.sub_const _ |>.abs) measurable_const
  have hTotal : Measurable (fun p : Forty => ‖(freeTotal c.hbar p).2‖) := by
    simp only [Boson.freeTotal_space]
    fun_prop
  exact hHigh.inter (measurableSet_le hTotal measurable_const)

set_option maxRecDepth 1024 in
private theorem frame_displacement_sq_on_exit (hj : 5 ≤ j) {p : Forty}
    (hp : p ∈ {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}ᶜ) :
    ((j : ℝ) ^ 3)⁻¹ ^ 2 ≤ ∑ i, ‖frameDisplacement c j p i‖ ^ 2 := by
  let r := ((j : ℝ) ^ 3)⁻¹
  let V := frameDisplacement c j p
  have hj₅ : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : 0 < (j : ℝ) := by positivity
  have hr : 0 < r := inv_pos.mpr (pow_pos hj₀ 3)
  have h40 : 40 * r ≤ (1 / 2 : ℝ) := by
    dsimp only [r]
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hj₀ 3)]
    have hj₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hj₅ 3
    norm_num at hj₃
    linarith only [hj₃]
  by_contra! hout
  have hv (i : Fin 40) : ‖V i‖ < r :=
    (sq_lt_sq₀ (norm_nonneg _) hr.le).mp ((Finset.single_le_sum
      (fun m _ => sq_nonneg ‖V m‖) (Finset.mem_univ i)).trans_lt hout)
  apply hp
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hUnits := QG.Scalar.Laboratory.clock_mass_units c
  rw [div_mul_eq_mul_div, div_eq_iff c.quantum.ne', one_mul] at hUnits
  have hMass : c.hbar / c.length = c.mass := (div_eq_iff hL.ne').2 (by rw [mul_comm, hUnits])
  have hMass₀ : 0 ≤ c.mass := Real.sqrt_nonneg _
  refine ⟨fun i => ?_, ?_⟩
  · have hBand : 0 ≤ bandSlot j i := by
      unfold bandSlot carrier
      positivity
    have hSide : |side i| = 1 := by unfold side; split <;> norm_num
    have hC : ‖(side i * bandSlot j i) • axis 2‖ = bandSlot j i := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hSide, abs_of_nonneg hBand, one_mul]
      simp [axis]
    have hD := abs_norm_sub_norm_le (c.length • p i) ((side i * bandSlot j i) • axis 2)
    rw [norm_smul c.length, Real.norm_of_nonneg hL.le, hC] at hD
    have hRadius : r = (j : ℝ) ^ (-3 : ℤ) := by rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, zpow_neg]; rfl
    exact (hD.trans_lt (hv i)).trans_eq hRadius
  · have hSum : (∑ i, V i) = c.length • ∑ i, p i := by
      simp only [V, frameDisplacement]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
        momentumCycle, zero_smul, sub_zero]
    have hMomentum : (freeTotal c.hbar p).2 = c.mass • ∑ i, V i := by
      rw [← hMass, hSum, smul_smul, div_mul_cancel₀ _ hL.ne', Finset.smul_sum, Boson.freeTotal_space]
    have hSumLe : ‖∑ i, V i‖ ≤ 40 * r := by
      calc
        _ ≤ ∑ i, ‖V i‖ := norm_sum_le (E := Space3) Finset.univ V
        _ ≤ ∑ _i : Fin 40, r := Finset.sum_le_sum fun i _ => (hv i).le
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
    rw [hMomentum, norm_smul, Real.norm_of_nonneg hMass₀]
    calc
      _ ≤ c.mass * (1 / 2) := mul_le_mul_of_nonneg_left (hSumLe.trans h40) hMass₀
      _ = _ := by ring

/-- The original forty high shells and the half-mass total-momentum cut miss at
most the integrated second-moment budget times `120 * j⁶ / S²`. -/
theorem frameFourier_high_exit (u : ℕ → FrameL2 x) (hj : 5 ≤ j)
    {B : ℝ≥0∞} (h : ∀ (i : Fin 40) (k : Axis), ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑' l, ENNReal.ofReal (‖frameTranslate x (Function.update 0 i (r • axis k)) (u l) -
        cis (physicalS j * side i * bandSlot j i * (r • axis k) 2) • u l‖ ^ 2)) ≤
        ENNReal.ofReal (r ^ 2) * B) :
    (∑' l, ∫⁻ p in {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}ᶜ,
      ENNReal.ofReal (‖frameFourier x j (u l) p‖ ^ 2)) ≤
      ENNReal.ofReal (120 * (j : ℝ) ^ 6 / (physicalS j) ^ 2) * B := by
  let E := {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}ᶜ
  let f (l : ℕ) := frameFourier x j (u l)
  let w (i : Fin 40) (k : Axis) (p : Forty) :=
    (physicalS j * (c.length * p i k - side i * bandSlot j i * (axis k) 2)) ^ 2
  let G (l : ℕ) (i : Fin 40) (k : Axis) (p : Forty) := ENNReal.ofReal (w i k p * ‖f l p‖ ^ 2)
  let K := (j : ℝ) ^ 6 / (physicalS j) ^ 2
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast ((by decide : 0 < 5).trans_le hj)
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hE : MeasurableSet E := frame_highSet_measurable.compl
  have hw (i : Fin 40) (k : Axis) (p : Forty) : 0 ≤ w i k p := sq_nonneg _
  have hG (l : ℕ) (i : Fin 40) (k : Axis) : AEMeasurable (G l i k) volume := by
    have hW : Continuous (w i k) := by unfold w; fun_prop
    exact (hW.aemeasurable.mul ((Lp.aestronglyMeasurable (f l)).norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have hPrice (p : Forty) (hp : p ∈ E) : 1 ≤ K * ∑ i, ∑ k, w i k p := by
    have hW : (∑ i, ∑ k, w i k p) = physicalS j ^ 2 * ∑ i, ‖frameDisplacement c j p i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [w, frameDisplacement_coordinate, mul_pow]
    calc
      1 = K * (physicalS j ^ 2 * (((j : ℝ) ^ 3)⁻¹ ^ 2)) := by
        dsimp only [K]
        field_simp [hS.ne', hj₀.ne']
      _ ≤ K * (physicalS j ^ 2 * ∑ i, ‖frameDisplacement c j p i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (frame_displacement_sq_on_exit hj hp) (sq_nonneg _)) hK
      _ = _ := by rw [hW]
  have hPoint (l : ℕ) (p : Forty) (hp : p ∈ E) :
      ENNReal.ofReal (‖f l p‖ ^ 2) ≤ ENNReal.ofReal K * ∑ i, ∑ k, G l i k p := by
    calc
      _ ≤ ENNReal.ofReal (K * (∑ i, ∑ k, w i k p) * ‖f l p‖ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hPrice p hp) (sq_nonneg ‖f l p‖)
      _ = _ := by
        rw [mul_assoc, ENNReal.ofReal_mul hK, Finset.sum_mul,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Finset.sum_nonneg fun k _ => hw i k p) (sq_nonneg _))]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw i k p) (sq_nonneg _))]
  have hInt (l : ℕ) : (∫⁻ p in E, ENNReal.ofReal (‖f l p‖ ^ 2)) ≤
      ENNReal.ofReal K * ∑ i, ∑ k, ∫⁻ p, G l i k p := by
    calc
      _ ≤ ∫⁻ p in E, ENNReal.ofReal K * ∑ i, ∑ k, G l i k p :=
        lintegral_mono_ae ((ae_restrict_iff' hE).mpr (ae_of_all _ (hPoint l)))
      _ ≤ ∫⁻ p, ENNReal.ofReal K * ∑ i, ∑ k, G l i k p :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_finsetSum' _ (fun i _ => Finset.aemeasurable_fun_sum _ fun k _ => hG l i k)]
        simp_rw [lintegral_finsetSum' _ (fun k _ => hG l _ k)]
  calc
    _ ≤ ∑' l, ENNReal.ofReal K * ∑ i, ∑ k, ∫⁻ p, G l i k p := ENNReal.tsum_le_tsum hInt
    _ = ENNReal.ofReal K * ∑ i, ∑ k, ∑' l, ∫⁻ p, G l i k p := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp_rw [← lintegral_count]
      rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
      simp_rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
    _ ≤ ENNReal.ofReal K * ∑ _i : Fin 40, ∑ _k : Axis, B := by
      gcongr with i _ k _
      exact frameFourier_coordinate_moment u i k (h i k)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hFactor : ENNReal.ofReal (120 * (j : ℝ) ^ 6 / (physicalS j) ^ 2) =
          (120 : ℝ≥0∞) * ENNReal.ofReal K := by
        rw [show 120 * (j : ℝ) ^ 6 / (physicalS j) ^ 2 = 120 * K by dsimp only [K]; ring,
          ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [hFactor]
      calc
        _ = (40 * 3 : ℝ≥0∞) * ENNReal.ofReal K * B := by ac_rfl
        _ = _ := by norm_num

end QG.Scalar.Measurements.Laboratory
