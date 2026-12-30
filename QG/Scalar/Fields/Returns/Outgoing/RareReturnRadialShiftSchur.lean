import QG.Scalar.Scattering.Shifts.HardShiftCartesianBound
import Mathlib.Analysis.SpecificLimits.Normed

/-! The physical squared hard-shift bound with its original dyadic power. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace QG.Scalar.Fields
open ScalarModel Canonical.HardShift QG.Scalar.Scattering
open private mem_hardShiftDyad from QG.Scalar.Scattering.Shifts.HardShiftDyadicSum
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private measurable_hardShiftCartesian from QG.Scalar.Scattering.Shifts.HardShiftCartesian

private def sharpDyadWeight (j : ℕ) : ℝ := ((j : ℝ)+2)^2 * (4 : ℝ)⁻¹^j

private theorem summable_sharpDyadWeight : Summable sharpDyadWeight := by
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(4 : ℝ)⁻¹‖ < 1 by norm_num)
  have h₀ := ((h 2).add ((h 1).mul_left (4 : ℝ))).add ((h 0).mul_left (4 : ℝ))
  convert h₀ using 1
  funext j
  dsimp [sharpDyadWeight]
  ring

private def sharpShiftSlabConstant : ℝ≥0∞ :=
  solid univ * ENNReal.ofReal ((Real.log 32 + 2) * (6*hardShiftJitterBound) / ((2*Real.pi)^3 * 2))

private theorem sharpShiftSlabPrice_le (c : Constants) {D : ℝ} (hD : 0 < D) (hDc : D ≤ c.mass)
    (j : ℕ) : hardShiftSlabPrice c (hardShiftDyad D j) ≤
      sharpShiftSlabConstant * ENNReal.ofReal
        ((D/2)^2 * (1 + |Real.log (D/c.mass)|)^2 * sharpDyadWeight j) := by
  let t := hardShiftDyad D j
  let q := 1 + |Real.log (D/c.mass)|
  let K := (2*Real.pi)^3 * 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hmass : 0 < c.mass := hD.trans_le hDc
  have ht : 0 < t := by dsimp [t, hardShiftDyad]; positivity
  have hlog : Real.log (t/c.mass) = Real.log (D/c.mass) - ((j : ℝ)+1)*Real.log 2 := by
    have h₀ : t/c.mass = (D/c.mass) * ((2 : ℝ)⁻¹)^ (j+1) := by
      dsimp [t, hardShiftDyad]
      rw [pow_succ]
      ring
    rw [h₀, Real.log_mul (div_pos hD hmass).ne' (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hlog₂₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog₂₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogD : Real.log (D/c.mass) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hmass).mpr hDc)
  have hlogt : Real.log (t/c.mass) ≤ 0 := by
    rw [hlog]
    linarith [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) hlog₂₀]
  have hq : 1 ≤ q := le_add_of_nonneg_right (abs_nonneg _)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hw : 1 + |Real.log (t/c.mass)| ≤ q*((j : ℝ)+2) := by
    rw [abs_of_nonpos hlogt, hlog]
    have hj := mul_le_mul_of_nonneg_left hlog₂₁ (show 0 ≤ (j : ℝ)+1 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hq (show 0 ≤ (j : ℝ)+1 by positivity)
    dsimp only [q] at *
    rw [abs_of_nonpos hlogD] at *
    nlinarith only [hj, hmul]
  have hlog32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hcost : Real.log 32 - 2*Real.log (t/c.mass) ≤
      (Real.log 32 + 2) * (q*((j : ℝ)+2)) := by
    calc
      _ ≤ (Real.log 32 + 2)*(1 + |Real.log (t/c.mass)|) := by
        rw [abs_of_nonpos hlogt]
        nlinarith only [mul_nonneg hlog32 (neg_nonneg.mpr hlogt)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hJ := hardShiftJitterBound_nonneg
  have hf : 0 ≤ t^2/K * (Real.log 32 - 2 * Real.log (t/c.mass)) := by
    exact mul_nonneg (div_nonneg (sq_nonneg _) hK.le) (by linarith)
  have hT : t^2 = (D/2)^2 * ((4 : ℝ)⁻¹)^j := by
    dsimp [t,hardShiftDyad]
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change (solid univ * ENNReal.ofReal (t^2 / K * (Real.log 32 - 2 * Real.log (t/c.mass)))) *
    ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (t/c.mass)|) * 6) ≤ _
  rw [sharpShiftSlabConstant, mul_assoc (solid univ), mul_assoc (solid univ),
    ← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul (by positivity :
      0 ≤ (Real.log 32 + 2)*(6*hardShiftJitterBound)/K)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (t^2/K * ((Real.log 32 + 2)*(q*((j : ℝ)+2)))) *
        (hardShiftJitterBound * (q*((j : ℝ)+2)) * 6) := by
      have h₁ := mul_le_mul_of_nonneg_left hcost (div_nonneg (sq_nonneg t) hK.le)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hJ) (by norm_num : (0 : ℝ) ≤ 6)
      exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by rw [hT]; dsimp only [q,sharpDyadWeight]; ring

private def sharpShiftConstant : ℝ≥0∞ :=
  4 * (sharpShiftSlabConstant * ENNReal.ofReal (∑' j, sharpDyadWeight j))

/-- The squared physical Schur price is `D²` times two logarithmic
powers at the active outgoing ceiling `D`. This keeps the original
square-root order of the unweighted shift. -/
theorem rareReturn_hardShiftCutSquare_sharp (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) ≤
      (sharpShiftConstant * ENNReal.ofReal ((D/2)^2*(1 + |Real.log (D/c.mass)|)^2)) *
        ∫⁻ p, F p ∂occupationSpectralMeasure 0 := by
  let h := hardShiftDyad D
  let g (j : ℕ) := hardShiftSlabSquare c B (h j) i F
  let Z := ∫⁻ p, F p ∂occupationSpectralMeasure 0
  let a := (D/2)^2*(1 + |Real.log (D/c.mass)|)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hh (j : ℕ) : 0 < h j := by unfold h hardShiftDyad; positivity
  have hupper (j : ℕ) : 2 * h j ≤ D := by
    calc
      _ = D * (2 : ℝ)⁻¹ ^ j := by dsimp [h,hardShiftDyad]; ring
      _ ≤ D := mul_le_of_le_one_right hD.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hg (j : ℕ) := measurable_hardShiftSlabSquare c B (h j) i hF
  have hpoint (k : Shell 3) : hardShiftCutSquare c B D i F k ≤ ∑' j, 4 * g j k := by
    unfold hardShiftCutSquare
    split_ifs with good
    · have he := (norm_nonneg (total k).2).trans_lt (future_total_of_massShell good.1)
      obtain ⟨j,hj⟩ := mem_hardShiftDyad he good.2.2
      refine le_trans ?_ (ENNReal.le_tsum (f := fun j => 4 * g j k) j)
      unfold g hardShiftSlabSquare
      rw [ite_eq_left ⟨good.1, good.2.1, hj⟩, ← mul_assoc,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hr : 0 < radius k := norm_pos_iff.mpr (good.1.1 2)
      have hdiv := div_le_div_of_nonneg_right hj.2 hr.le
      calc
        _ ≤ (2 * h j / radius k)^2 := pow_le_pow_left₀ (div_nonneg he.le hr.le) hdiv 2
        _ = _ := by ring
    · exact bot_le
  calc
    _ ≤ ∑' j, 4 * ∫⁻ k, g j k ∂occupationSpectralMeasure 1 := by
      refine (lintegral_mono hpoint).trans_eq ?_
      rw [lintegral_tsum (fun j => ((hg j).const_mul 4).aemeasurable)]
      congr 1
      funext j
      exact lintegral_const_mul 4 (hg j)
    _ ≤ ∑' j, (4 * (sharpShiftSlabConstant * ENNReal.ofReal (a*sharpDyadWeight j))) * Z := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [mul_assoc]
      exact mul_le_mul_right (((hardShiftSlabSquare_bound c hB hsmall (hh j)
        ((hupper j).trans hDc) i hF)).trans (mul_le_mul_left (sharpShiftSlabPrice_le c hD hDc j) _)) _
    _ = _ := by
      simp only [ENNReal.ofReal_mul ha]
      have hfactor (j : ℕ) : (4 * (sharpShiftSlabConstant *
          (ENNReal.ofReal a * ENNReal.ofReal (sharpDyadWeight j)))) * Z =
          (4 * sharpShiftSlabConstant * ENNReal.ofReal a * Z) * ENNReal.ofReal (sharpDyadWeight j) := by
        ac_rfl
      simp_rw [hfactor]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun j => show 0 ≤ sharpDyadWeight j by unfold sharpDyadWeight; positivity) summable_sharpDyadWeight]
      change _ = (sharpShiftConstant * ENNReal.ofReal a) * Z
      unfold sharpShiftConstant
      ac_rfl

/-- The improved shift price in the lab Cartesian normalization, for
one marked outgoing spin component and every signed free time. -/
theorem rareReturn_hardShift_cartesian_sharp (c : Constants) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {B D : ℝ}, 0 < B → B ≤ c.mass / 2 → 0 < D → D ≤ c.mass →
    ∀ {u : Sector 2}, (∀ j, Measurable (fun p => u p j)) → (∀ p, SpinScreened p (u p)) →
    ∀ (a : Spins 3) (t : ℝ),
      (∫⁻ k, ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2)) ≤
        (C * ENNReal.ofReal ((D/2)^2 * (1 + |Real.log (D/c.mass)|)^2)) *
          ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2) := by
  let C := 4 * ENNReal.ofReal (|c.vertex|^2) * sharpShiftConstant
  have hC : C < ⊤ := by
    have hSlab : sharpShiftSlabConstant < ⊤ := by
      let : IsFiniteMeasure solid := by unfold solid; infer_instance
      exact ENNReal.mul_lt_top (measure_lt_top solid _) ENNReal.ofReal_lt_top
    unfold C sharpShiftConstant
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hSlab ENNReal.ofReal_lt_top))
  refine ⟨C,hC,?_⟩
  intro B D hB hsmall hD hDc u hu hs a t
  let F := hardShiftSpinSquare u
  let K := ENNReal.ofReal ((D/2)^2 * (1 + |Real.log (D/c.mass)|)^2)
  let Z := ∫⁻ p, F p ∂occupationSpectralMeasure 0
  let w := ENNReal.ofReal (|c.vertex|^2)
  have hF := measurable_hardShiftSpinSquare hu
  have hM (i : Fin 2) := measurable_hardShiftCutSquare c B D i hF
  have hSpectral :
      (∫⁻ k, ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k a‖^2) ∂occupationSpectralMeasure 1) ≤
        (C*K) * Z := by
    calc
      _ ≤ ∫⁻ k, hardShiftMarkedMajorant c B D u k ∂occupationSpectralMeasure 1 :=
        lintegral_mono (fun k => hardShiftFreeMarked_sq_le c hB hsmall t hu hs k a)
      _ = (2*w) * ∑ i : Fin 2, ∫⁻ k, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1 := by
        unfold hardShiftMarkedMajorant
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hM i),
          lintegral_finsetSum _ (fun i _ => hM i)]
      _ ≤ (2*w) * ∑ _i : Fin 2, ((sharpShiftConstant*K) * Z) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => rareReturn_hardShiftCutSquare_sharp c hB hsmall hD hDc i hF) _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num only [Nat.cast_ofNat]
        have h₂ : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
        unfold C
        change (2*w)*(2*((sharpShiftConstant*K)*Z)) = _
        rw [show (2*w)*(2*((sharpShiftConstant*K)*Z)) = (2*2)*w*sharpShiftConstant*K*Z by ac_rfl, h₂]
  have h := hSpectral
  have hm := measurable_hardShiftFreeMarked c B D t hu a
  dsimp only [Z,F] at h
  rw [lintegral_hardShiftCartesian_sq c 1 hm, lintegral_hardShiftCartesian_spinSq c hu] at h
  have hN : spectralNormalization ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)^4)).ne'
  have hT : spectralNormalization ≠ ⊤ := ENNReal.ofReal_ne_top
  let X := ∫⁻ k, ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2)
  let Y := ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2)
  change spectralNormalization * X ≤ (C*K) * (spectralNormalization * Y) at h
  change X ≤ (C*K) * Y
  calc
    _ = spectralNormalization⁻¹ * (spectralNormalization * X) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hN hT, one_mul]
    _ ≤ spectralNormalization⁻¹ * ((C*K) * (spectralNormalization * Y)) := mul_le_mul_right h _
    _ = (spectralNormalization⁻¹ * spectralNormalization) * ((C*K) * Y) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hN hT, one_mul]

/-- The outgoing homogeneous energy weight in the same Cartesian column
adds exactly the power of the local ceiling. -/
theorem rareReturn_hardShift_cartesian_homogeneous (c : Constants) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {B D q : ℝ}, 0 < B → B ≤ c.mass / 2 → 0 < D → D ≤ c.mass → 0 ≤ q →
    ∀ {u : Sector 2}, (∀ j, Measurable (fun p => u p j)) → (∀ p, SpinScreened p (u p)) →
    ∀ (a : Spins 3) (t : ℝ),
      (∫⁻ k, ENNReal.ofReal (((freeTotal c.hbar k).1)^(2*q) *
          ‖cartesian c (hardShiftFreeMarked c B D t u) k a‖^2)) ≤
        (ENNReal.ofReal (D^(2*q)) * (C * ENNReal.ofReal ((D/2)^2 * (1 + |Real.log (D/c.mass)|)^2))) *
          ∫⁻ k, ∑ i : Spins 2, ENNReal.ofReal (‖cartesian c u k i‖^2) := by
  obtain ⟨C,hC,hBound⟩ := rareReturn_hardShift_cartesian_sharp c
  refine ⟨C,hC,?_⟩
  intro B D q hB hsmall hD hDc hq u hu hs a t
  let f (k : Shell 3) := cartesian c (hardShiftFreeMarked c B D t u) k a
  have hf : Measurable f := measurable_hardShiftCartesian c (measurable_hardShiftFreeMarked c B D t hu a)
  have hDq : 0 ≤ D^(2*q) := Real.rpow_nonneg hD.le _
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (D^(2*q)) * ENNReal.ofReal (‖f k‖^2) := by
      apply lintegral_mono
      intro k
      change ENNReal.ofReal ((freeTotal c.hbar k).1^(2*q) * ‖f k‖^2) ≤
        ENNReal.ofReal (D^(2*q)) * ENNReal.ofReal (‖f k‖^2)
      by_cases he : (freeTotal c.hbar k).1 ≤ D
      · rw [← ENNReal.ofReal_mul hDq]
        apply ENNReal.ofReal_le_ofReal
        have hE : 0 ≤ (freeTotal c.hbar k).1 := by
          rw [freeTotal_eq_total, total, Prod.fst_sum]
          exact Finset.sum_nonneg fun i _ => norm_nonneg ((c.hbar • k) i)
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hE he (by positivity)) (sq_nonneg _)
      · have hf₀ : f k = 0 := by
          unfold f cartesian hardShiftFreeMarked
          have hk : ¬Canonical.HardShift.energy (c.hbar • k) ≤ D := by
            simpa only [freeTotal_eq_total c k, Canonical.HardShift.energy] using he
          simp [hk]
        simp only [hf₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero]
        exact le_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul _ (hf.norm.pow_const 2).ennreal_ofReal, mul_assoc]
      exact mul_le_mul_right (hBound hB hsmall hD hDc hu hs a t) _

end QG.Scalar.Fields
