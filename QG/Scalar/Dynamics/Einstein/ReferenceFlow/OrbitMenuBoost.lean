import QG.Approximation.Symbols.MetricTests
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Total boundedness in the second physical label norm. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Laboratory
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_split_bound xNorm_sub_le_add)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private first_weight_toAmp from QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The first label controls the infrared part of the second label. For
the remaining part, a single order-three bound upgrades the energy metric
uniformly to the order-two metric. -/
theorem orbit_menu_boost (c : Constants) {ι : Type} {z : ι → Amp} {B : ℝ}
    (hz : ∀ i, SmoothEnergy (z i)) (hB : ∀ i, xNorm 3 (z i) ≤ B)
    (hEnergy : TotallyBounded (range fun i => ampLp (z i)))
    (hFirst : ∀ i, Amplitude (weightAmp (newtonFirstWeight c) (z i)))
    (hFirstCompact : TotallyBounded (range fun i => ampLp (weightAmp (newtonFirstWeight c) (z i)))) :
    TotallyBounded (range fun i => ampLp (weightAmp (labelWeight 2) (toAmp c (z i)))) := by
  let E (i : ι) := ampLp (z i)
  let F (i : ι) := ampLp (weightAmp (newtonFirstWeight c) (z i))
  let G (i : ι) := ampLp (weightAmp (labelWeight 2) (toAmp c (z i)))
  let P (i : ι) := (E i, F i)
  let Q : ℝ := (2 : ℝ) ^ (2 + 1 : ℕ) / Real.sqrt c.hbar
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hEnergyAmp (i : ι) : Amplitude (z i) := (amplitude_norm_of_order (hz i 0)).1
  have hSecondAmp (i : ι) : Amplitude (weightAmp (labelWeight 2) (toAmp c (z i))) :=
    (newton_label_recovery c (hz i) (hFirst i)).2 2
  have hDistE (i j : ι) : dist (E i) (E j) = normAmp (z i - z j) := by
    simp only [E, dist_eq_norm]
    rw [← ampLp_sub (hEnergyAmp i) (hEnergyAmp j),
      ampLp_norm (amplitude_sub (hEnergyAmp i) (hEnergyAmp j))]
  have hDist (i j : ι) : dist (G i) (G j) ≤
      4 * dist (F i) (F j) + Q * xNorm 2 (z i - z j) := by
    let d := z i - z j
    have hd (m : ℕ) : X m d := x_sub (hz i m) (hz j m)
    have hFirstDiff : Amplitude (weightAmp (newtonFirstWeight c) d) := by
      simp only [d, weightAmp_sub]
      exact amplitude_sub (hFirst i) (hFirst j)
    have hDistF : dist (F i) (F j) = normAmp (weightAmp (newtonFirstWeight c) d) := by
      simp only [F, dist_eq_norm]
      rw [← ampLp_sub (hFirst i) (hFirst j), ← weightAmp_sub,
        ampLp_norm hFirstDiff]
    obtain ⟨hAmp, hLabels⟩ := newton_label_recovery c hd hFirstDiff
    obtain ⟨hZero, hZeroNorm⟩ := newton_lower_label (by decide : 0 ≤ 1) hAmp (hLabels 1)
    rw [first_weight_toAmp, ← hDistF] at hZeroNorm
    have hAE := toEnergy_toAmp c d
    have hBound := newton_label_norm_le_of_energy c 2 hZero (hLabels 2) (X_ae (hd 2) hAE.symm)
    rw [xNorm_eq_of_ae 2 hAE] at hBound
    simp only [G, dist_eq_norm]
    rw [← ampLp_sub (hSecondAmp i) (hSecondAmp j), ← weightAmp_sub,
      ← toAmp_sub_eq, ampLp_norm (hLabels 2)]
    have hPrice := hBound.trans (add_le_add (mul_le_mul_of_nonneg_left hZeroNorm (by positivity))
      (le_refl (Q * xNorm 2 d)))
    norm_num only [show (2 : ℝ)^2 = 4 by norm_num] at hPrice
    simpa only [dist_eq_norm] using hPrice
  have hPair : TotallyBounded (P '' (univ : Set ι)) := by
    apply Approximation.tb_pair
    · simpa only [P, image_univ] using hEnergy
    · simpa only [P, image_univ] using hFirstCompact
  change TotallyBounded (range G)
  rw [← image_univ]
  apply Approximation.tb_factor hPair
  intro ε hε
  let K := max 0 (B + B)
  let A := 1 + (Q * K) / (ε / 2)
  have hK : 0 ≤ K := le_max_left _ _
  have hA : 0 < A :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hQ hK) (half_pos hε).le)
  have hTail : Q * (A⁻¹ * K) ≤ ε / 2 := by
    rw [mul_left_comm Q, ← div_eq_inv_mul, div_le_iff₀ hA]
    dsimp only [A]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (half_pos hε).ne']
    exact le_add_of_nonneg_left (half_pos hε).le
  let C := 4 + Q * A^2
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hQ (sq_nonneg _))
  let δ := (ε / 2) / C
  refine ⟨δ, div_pos (half_pos hε) hC, fun i _ j _ hNear => ?_⟩
  have hNearPair : dist (E i) (E j) ≤ δ ∧ dist (F i) (F j) ≤ δ := by
    simpa only [P, Prod.dist_eq, max_le_iff] using hNear
  have hNorm3 : xNorm 3 (z i - z j) ≤ K :=
    (xNorm_sub_le_add (hz i 3) (hz j 3)).trans
      ((add_le_add (hB i) (hB j)).trans (le_max_right _ _))
  have hNorm2 : xNorm 2 (z i - z j) ≤ A^2 * dist (E i) (E j) + A⁻¹ * K := by
    rw [hDistE i j]
    exact (xNorm_split_bound hA (x_sub (hz i 3) (hz j 3))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm3 (inv_nonneg.mpr hA.le)))
  have hHead : C * δ = ε / 2 := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  calc
    dist (G i) (G j) ≤ 4 * dist (F i) (F j) + Q * xNorm 2 (z i - z j) := hDist i j
    _ ≤ 4 * δ + Q * (A^2 * δ + A⁻¹ * K) := add_le_add
      (mul_le_mul_of_nonneg_left hNearPair.2 (by norm_num))
      (mul_le_mul_of_nonneg_left (hNorm2.trans (add_le_add
        (mul_le_mul_of_nonneg_left hNearPair.1 (sq_nonneg _)) le_rfl)) hQ)
    _ = C * δ + Q * (A⁻¹ * K) := by dsimp only [C]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hHead.le hTail
    _ = ε := add_halves ε

end QG.Scalar.Dynamics.Einstein
