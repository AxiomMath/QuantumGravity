import QG.Scalar.Geometry.Flow.WordDynamics
import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair
import QG.Scalar.Integration.Propagation.RegisteredConeTolerance

/-! Spatial word estimates on the angular cutoff band and absorption by the weak scale. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering QG.Scalar.Geometry.Dirichlet
open Canonical.CellRegion (bandScale)
open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice coneJetPrice_pos)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The radial Hamiltonian multiplier costs one weighted energy order. -/
private theorem vectorField_norm_le_xNorm_one {u : Amp} (hu : X 1 u) :
    normAmp (vectorField u) ≤ xNorm 1 u := by
  have hWeight (k : Space3) : |‖k‖| ≤ 1 * bracket k ^ 1 := by
    rw [abs_of_nonneg (norm_nonneg _), one_mul, pow_one, bracket]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hW := weighted_amplitude_of_X hu measurable_norm hWeight
  have hI := amplitude_smul (-Complex.I) hW.1
  have he : vectorField u = (-Complex.I) • weightedAmp u (fun k => ‖k‖) := by
    funext k i
    simp only [vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc]
  rw [he, ← ampLp_norm hI, ampLp_smul _ hW.1, norm_smul, norm_neg, Complex.norm_I,
    one_mul, ampLp_norm hW.1]
  simpa only [one_mul] using hW.2

/-- A vector fixed by the cutoff admits a smooth energy representative.
All weighted moment bounds use the same weak norm, and a differentiated
Hamiltonian vector field costs one order beyond its spatial word. -/
theorem high_angular_word (N : ℕ) (v : ↥freeSpace) (hv : newtonCut N v = v) :
    ∃ (y : Amp) (hy : SmoothEnergy y), trialStrongPoint (hy 2) = v ∧
      (∀ m : ℕ, xNorm m y ≤ (1 + (N : ℝ)) ^ m * weakNorm v) ∧
      ∀ (n : ℕ) (a : Fin n → Axis),
        normAmp (vectorField (spatialWord a y)) ≤ (1 + (N : ℝ)) ^ (n + 1) * weakNorm v := by
  obtain ⟨u, hu, huv⟩ := freeSpace_realize v.property
  have hPoint : trialStrongPoint hu = v := Subtype.ext huv
  let y := energyCutoff N u
  have hy : SmoothEnergy y := energyCutoff_smooth hu N
  have hyv : trialStrongPoint (hy 2) = v := by
    calc
      _ = newtonCut N (trialStrongPoint hu) := (newtonCut_apply N hu).symm
      _ = v := by rw [hPoint]; exact hv
  have hWeak : xNorm 0 u = weakNorm v := by
    rw [xNorm_zero_eq_normAmp, ← hPoint, weakNorm_physical]
  let R := 1 + (N : ℝ)
  have hR : 0 ≤ R := add_nonneg zero_le_one (Nat.cast_nonneg N)
  have hNorm (m : ℕ) : xNorm m y ≤ R ^ m * weakNorm v := by
    let S := ball (0 : Space3) (N : ℝ)
    let w : Space3 → ℝ := S.indicator (fun k => bracket k ^ m)
    have hw : Measurable w :=
      (show Measurable (fun k : Space3 => bracket k ^ m) by unfold bracket; fun_prop).indicator
        measurableSet_ball
    have hWeight (k : Space3) : |w k| ≤ R ^ m * bracket k ^ 0 := by
      change |S.indicator (fun l => bracket l ^ m) k| ≤ R ^ m * bracket k ^ 0
      by_cases hk : k ∈ S
      · have hkN : ‖k‖ ≤ (N : ℝ) := (mem_ball_zero_iff.mp hk).le
        have hbr : bracket k ≤ R := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨hR, ?_⟩
          have hSq := pow_le_pow_left₀ (norm_nonneg _) hkN 2
          dsimp only [R]
          nlinarith only [hSq, Nat.cast_nonneg (α := ℝ) N]
        have hbr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
        rw [indicator_of_mem hk, abs_of_nonneg (pow_nonneg hbr₀ _), pow_zero, mul_one]
        exact pow_le_pow_left₀ hbr₀ hbr _
      · rw [indicator_of_notMem hk, abs_zero, pow_zero, mul_one]
        exact pow_nonneg hR _
    have he : xWeight m y = weightedAmp u w := by
      funext k
      by_cases hk : k ∈ S <;> simp [xWeight, weightedAmp, y, energyCutoff, w, S, hk]
    rw [xNorm, he, ← hWeak]
    exact (weighted_amplitude_of_X (lower_X (Nat.zero_le 2) hu).1 hw hWeight).2
  refine ⟨y, hy, hyv, hNorm, ?_⟩
  intro n a
  obtain ⟨hWord, hBound⟩ := spatialWord_bound 1 a (hy (1 + n))
  exact (vectorField_norm_le_xNorm_one hWord).trans
    (hBound.trans (by simpa only [Nat.add_comm 1 n] using hNorm (1 + n)))

/-- The reserve in the chosen cone tolerance absorbs every band power
through twice the stage. The remaining stage decay is bounded by the
fourth power of the weak scale on the prescribed clock range. -/
theorem high_angular_word_absorption {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∀ {s d : ℝ}, 0 < s → 0 < d → A ≤ s * d ^ 2 →
      s ≤ K * (j : ℝ) ^ 2 → ∀ (N m : ℕ), m ≤ 2 * j →
      (1 + (N : ℝ)) ^ m * (coneJetPrice j * ((1 + (N : ℝ)) ^ (2 * j))⁻¹) ≤ d ^ 4 := by
  have hTop : Tendsto (fun j : ℕ => (j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun j : ℕ => (j : ℝ) ^ 4 * Real.exp (-(j : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← pow_mul] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hTop
  have hAK : 0 < A / K := div_pos hA hK
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hDecay.eventually_lt_const (pow_pos hAK 2)] with j hj hSmall
  intro s d _hs hd hClock hScale N m hm
  have hj₀ : 0 < (j : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hj)
  have hLower : A / K ≤ (j : ℝ) ^ 2 * d ^ 2 := by
    apply (div_le_iff₀ hK).mpr
    calc
      _ ≤ s * d ^ 2 := hClock
      _ ≤ (K * (j : ℝ) ^ 2) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hScale (pow_nonneg hd.le _)
      _ = _ := by ring
  have hSquare : (A / K) ^ 2 ≤ (j : ℝ) ^ 4 * d ^ 4 := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hAK.le hLower 2
  have hExp : Real.exp (-(j : ℝ) ^ 2) ≤ d ^ 4 :=
    le_of_mul_le_mul_left (hSmall.le.trans hSquare) (pow_pos hj₀ 4)
  have hCone : coneJetPrice j ≤ Real.exp (-(j : ℝ) ^ 2) := by
    unfold coneJetPrice
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  let R := 1 + (N : ℝ)
  have hR : 1 ≤ R := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hPow : R ^ m * (R ^ (2 * j))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos (zero_lt_one.trans_le hR) _)]
    exact pow_le_pow_right₀ hR hm
  calc
    _ = coneJetPrice j * (R ^ m * (R ^ (2 * j))⁻¹) := by dsimp only [R]; ring
    _ ≤ coneJetPrice j := mul_le_of_le_one_right (coneJetPrice_pos j).le hPow
    _ ≤ d ^ 4 := hCone.trans hExp

end QG.Scalar.Fields
