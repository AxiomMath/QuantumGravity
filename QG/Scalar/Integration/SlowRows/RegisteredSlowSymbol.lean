import QG.Scalar.Integration.SlowRows.RegisteredSlowAnnulus
import QG.Scalar.Integration.SlowRows.RegisteredSlowSplitterPrice

/-! The absolute shell price. Sharpen the full-cut radial majorant
before integrating over the physical daughter leg. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering
open private weightTerm weightTerm_bounds from QG.Boson.Dyadic
open private constantScale legScale_eq constantScale_pos sqrt_mul_radius_div
  from QG.Boson.WhiteSymbol.Scaling
open private trialEinsteinCubicCoefficient_bound trialEinsteinCubicBound
  trialEinsteinCubicBound_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private shellWeight_le from QG.Scalar.Fields.Occupation.OccupiedCreationShell
open private slow_shell_bounds slow_log_bound from QG.Scalar.Integration.SlowRows.RegisteredSlowAnnulus
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh
open private cubicMixedSplitter from QG.Scalar.Fields.Occupation.OccupiedMixedRow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

private theorem slow_radial_ratio (R : ℝ) (d : Fin 3 → ℝ) (hr : 2 ≤ R)
    (hd : ∀ i, 0 < d i)
    (h : ∀ i, R * d i ≤ 2 ∧ 1 < R * Real.sqrt (Real.log (2 + R)) * d i) (i : Fin 3) :
    (∑ l, d l) / Real.sqrt (∏ l, d l) ≤
      24 * (1 + Real.log R) / Real.sqrt R * (1 / d i) := by
  let s := ∑ l, d l
  let p := ∏ l, d l
  let L := Real.sqrt (Real.log (2 + R))
  have hR : 0 < R := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ R by linarith)
  have hL : L^3 ≤ 4 * (1 + Real.log R)^2 := by
    have hsq : L^2 ≤ 2 * Real.log R := by
      rw [show L = _ from rfl, Real.sq_sqrt (Real.log_nonneg (by linarith : 1 ≤ 2 + R))]
      exact slow_log_bound hr
    have hl : L ≤ 1 + Real.log R := by nlinarith [sq_nonneg (L-1)]
    rw [pow_succ]
    exact (mul_le_mul hsq hl (Real.sqrt_nonneg _) (by positivity)).trans (by nlinarith)
  have hs : 0 ≤ s := Finset.sum_nonneg fun l _ => (hd l).le
  have hp : 0 < p := Finset.prod_pos fun l _ => hd l
  have hsum : R * s ≤ 6 := by
    unfold s
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (s := Finset.univ) fun l _ => (h l).1).trans_eq (by norm_num)
  have hprod : 1 ≤ (R * L) ^ 3 * p := by
    calc
      _ ≤ ∏ l, R * L * d l := Finset.one_le_prod₀ fun l _ => (h l).2.le
      _ = _ := by simp [p, Finset.prod_mul_distrib]
  have hnum : s ≤ 12 * (1 + Real.log R) * Real.sqrt R * Real.sqrt p := by
    apply (mul_le_mul_iff_right₀ hR).mp
    apply (sq_le_sq₀ (mul_nonneg hR.le hs) (by positivity)).mp
    calc
      _ ≤ (6 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hsum 2
      _ ≤ 36 * ((R * L)^3 * p) := by linarith
      _ = 36 * R^3 * p * L^3 := by ring
      _ ≤ 36 * R^3 * p * (4 * (1 + Real.log R)^2) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hp.le]
        ring
  calc
    _ ≤ 12 * (1 + Real.log R) * Real.sqrt R :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr hnum
    _ = (12 * (1 + Real.log R) / Real.sqrt R) * R := by
      rw [div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.mpr hR).ne', mul_assoc,
        Real.mul_self_sqrt hR.le]
    _ ≤ (12 * (1 + Real.log R) / Real.sqrt R) * (2 / d i) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (hd i)).mpr (h i).1) (by positivity)
    _ = _ := by ring

private theorem slow_white_bound (c : Constants) (cut : ShearCut) {j : ℕ} (hr : 2 ≤ r j)
    (k : Shell 3) (a : Spins 3) (i : Fin 3) :
    ‖cubicLabWhiteShell c cut j k a‖ ≤
      (constantScale c * trialEinsteinCubicBound c * 24 * (1 + Real.log (r j)) /
        Real.sqrt (r j)) * shellMajorant j (k i) := by
  let H := constantScale c
  let C := trialEinsteinCubicBound c
  let P := ∏ l, ‖k l‖
  let R := ∑ l, ‖k l‖
  let w := weightTerm cut k (j-cut.first)
  have hH : 0 < H := constantScale_pos c
  have hC : 0 < C := trialEinsteinCubicBound_pos c
  have hlog := Real.log_nonneg (radialDyad_one_le j)
  have hnn : 0 ≤ (H*C*24*(1+Real.log (r j))/Real.sqrt (r j)) * shellMajorant j (k i) :=
    mul_nonneg (by positivity) (shellMajorant_nonneg _ _)
  rw [cubicLabWhiteShell]
  split
  next hj =>
    by_cases hw : w = 0
    · unfold w at hw
      rw [hw, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
      exact hnn
    have he := slow_shell_bounds cut j hj k hw
    have hk (l : Fin 3) : k l ≠ 0 := by
      intro hz
      have ht := (he l).2
      rw [hz, norm_zero, mul_zero] at ht
      exact (not_lt_of_ge (by norm_num : (0:ℝ) ≤ 1)) ht
    have hp : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (hk l)
    have hw₀ : 0 ≤ w := (weightTerm_bounds cut k _).1
    have hw₁ : w ≤ 1 := (shellWeight_le cut k _).trans (weight_bounds cut k).2
    have ht : ‖trialEinsteinCubicCoefficient c k a‖ ≤ C * R / P :=
      trialEinsteinCubicCoefficient_bound c k hk a
    have hrad := slow_radial_ratio (r j) (fun l => ‖k l‖) hr
      (fun l => norm_pos_iff.mpr (hk l)) he i
    have hi : ‖k i‖ ≤ 2 / (2:ℝ)^j :=
      (le_div_iff₀ (radialDyad_pos j)).mpr ((mul_comm _ _).trans_le (he i).1)
    rw [norm_mul, Complex.norm_real, legScale_eq, shellMajorant, ite_eq_left hi]
    change ‖w * (H * Real.sqrt P)‖ * _ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ w * (H * Real.sqrt P))]
    calc
      _ ≤ H * Real.sqrt P * (C * R / P) :=
        mul_le_mul (mul_le_of_le_one_left (by positivity) hw₁) ht (norm_nonneg _) (by positivity)
      _ = H * C * (R / Real.sqrt P) := by
        rw [show H * Real.sqrt P * (C * R / P) =
          H * C * (Real.sqrt P * (R / P)) by ring, sqrt_mul_radius_div _ _ hp]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrad (mul_pos hH hC).le).trans_eq (by
        unfold H C
        ring)
  next =>
    rw [norm_zero]
    exact hnn

/-- The laboratory one-to-two fibre estimate is uniform in the starting
cut, spin and spectator count. The absolute shell price is inverse dyadic
up to one power of the logarithm. -/
theorem slow_mixed_splitter (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (k m : ℕ) (a : Spins 3),
      2 ≤ r k → ‖cubicMixedSplitter c cut k m a‖ ≤ C * (1 + Real.log (r k)) / r k := by
  let B := constantScale c * trialEinsteinCubicBound c * 24
  let A := (Fintype.card (Spins 3) : ℝ) * (3 * B)
  have hB : 0 ≤ B := mul_nonneg
    (mul_pos (constantScale_pos c) (trialEinsteinCubicBound_pos c)).le (by norm_num)
  obtain ⟨C, hC, hsplit⟩ := slow_splitter_price A (by unfold A; positivity)
  refine ⟨C, hC, fun cut k m a hr => hsplit c cut k m a fun q => ?_⟩
  let p := cubicMixedPlane q
  unfold cubicLabMixed cubicProjectSpins
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, 3 * ((B * (1 + Real.log (r k)) / Real.sqrt (r k)) * shellMajorant k q.1) :=
      Finset.sum_le_sum fun b _ => by
        rw [norm_mul, norm_prod]
        refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
          (fun _ _ => norm_nonneg _) (fun _ _ => cubicScreenCoordinate_norm_le _ _ _))).trans ?_
        have hphase (i : Component) : ‖cubicCreationPhase i‖ = 1 := by
          unfold cubicCreationPhase
          split_ifs <;> simp
        have he : ‖cubicLabMixedRaw c cut k p b‖ =
            3 * ‖cubicLabWhiteShell c cut k (cubicMixedSigned p) b‖ := by
          simp [cubicLabMixedRaw, cubicMixedPhase, hphase]
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [show cubicMixedSigned p 0 = -q.1 from rfl, shellMajorant, norm_neg] using
          slow_white_bound c cut hr (cubicMixedSigned p) b 0
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]; ring

end QG.Scalar.Integration.RegisteredSplitting
