import QG.Scalar.Measurements.Stations.Ward.StationWardRiesz
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Smooth truncation gives a bounded annular form with a local probe cost. -/

open QG.ScalarModel Metric Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private annular_weight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private bracket_pos bracket_contDiff from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

/-- A cutoff preserves the reading on the given annular probe and the
support and weighted norm bound on local tests. -/
theorem stationWardTruncate {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {j : ℕ} {K : ℝ} (hK : 0 ≤ K) (bound : ∀ f, Annular f → |L f| ≤ K * xNorm j f)
    (m : ℕ) {v : Amp} (hv : Annular v) :
    ∃ a : Amp, Amplitude a ∧ L (xWeight m v) = 2 * (pairAmp v a).im ∧
      ∀ s ≥ (2:ℝ), ∀ p : Space3, ‖p‖ = 1 →
      ∀ f : Amp, Annular f → normAmp f = 1 → tsupport f ⊆ ball (s^2 • p) 10 →
      ∃ g : Amp, Annular g ∧ tsupport g ⊆ ball (s^2 • p) 10 ∧
        normAmp g ≤ 11^m * (1+s^2)^m ∧ L g = 2 * (pairAmp f a).im := by
  obtain ⟨R, hR, hvSupp⟩ : ∃ R > (0 : ℝ), tsupport v ⊆ closedBall (0 : Space3) R := by
    obtain ⟨_, _, r, R, hr, hrR, hShell⟩ := hv
    refine ⟨R, hr.trans hrR, closure_minimal ?_ isClosed_closedBall⟩
    intro k hk
    rw [mem_closedBall, dist_zero_right]
    by_contra hn
    exact hk (hShell k fun hm => hn hm.2)
  obtain ⟨χ, hχ, hRange, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (lt_add_one R) : closedBall (0 : Space3) R ⊆ ball 0 (R + 1))
  let weight (q : ℕ) (k : Space3) := bracket k ^ q * χ k
  let cut (f : Amp) := weightedAmp f (weight m)
  have hSmooth (q n : ℕ) : ContDiff ℝ n (weight q) :=
    ((bracket_contDiff n).pow q).mul (hχ.of_le (WithTop.coe_le_coe.mpr le_top))
  have hAnn {f : Amp} (hf : Annular f) : Annular (cut f) :=
    annular_weight hf (hSmooth m)
  have hBracket (k : Space3) : bracket k ≤ 1 + ‖k‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
  have hWeightBound (q : ℕ) {B : ℝ} {k : Space3} (hk : bracket k ≤ B) :
      |weight q k| ≤ B ^ q := by
    have hχAbs : |χ k| ≤ 1 := by
      have h := hRange (mem_range_self k)
      exact (abs_of_nonneg h.1).trans_le h.2
    have hNonneg := pow_nonneg (bracket_pos k).le q
    change |bracket k ^ q * χ k| ≤ B ^ q
    rw [abs_mul, abs_of_nonneg hNonneg]
    exact (mul_le_of_le_one_right hNonneg hχAbs).trans
      (pow_le_pow_left₀ (bracket_pos k).le hk q)
  let C := (R + 2) ^ (j + m)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCost {f : Amp} (hf : Annular f) : xNorm j (cut f) ≤ C * normAmp f := by
    have hEq : xWeight j (cut f) = weightedAmp f (weight (j + m)) := by
      funext k
      change bracket k ^ j • ((bracket k ^ m * χ k) • f k) = (bracket k ^ (j + m) * χ k) • f k
      rw [smul_smul, pow_add, mul_assoc]
    rw [xNorm, hEq]
    refine normAmp_weighted_le hf.1 (hSmooth (j + m) 0).continuous.measurable hC (fun k => ?_)
    by_cases hk : k ∈ ball (0 : Space3) (R + 1)
    · rw [mem_ball, dist_zero_right] at hk
      exact hWeightBound _ ((hBracket k).trans (by linarith))
    · have hOff : χ k = 0 := Function.notMem_support.mp (fun h => hk (hSupp ▸ h))
      simp only [weight, hOff, mul_zero, abs_zero]
      exact hC
  have hLin (f : Amp) (hf : Annular f) (g : Amp) (hg : Annular g) (t : ℝ) :
      L (cut (f + t • g)) = L (cut f) + t * L (cut g) := by
    have he : cut (f + t • g) = cut f + t • cut g := by
      funext k
      simp only [cut, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (weight m k) t]
    rw [he]
    exact lin _ (hAnn hf) _ (hAnn hg) t
  have hBound (f : Amp) (hf : Annular f) : |L (cut f)| ≤ (K * C) * normAmp f := by
    calc
      _ ≤ K * xNorm j (cut f) := bound _ (hAnn hf)
      _ ≤ K * (C * normAmp f) := mul_le_mul_of_nonneg_left (hCost hf) hK
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨a, ha, hRead⟩ := stationWardRiesz (L := fun f => L (cut f)) hLin
    (mul_nonneg hK hC) hBound
  have hSame : cut v = xWeight m v := by
    funext k
    by_cases hk : k ∈ tsupport v
    · simp only [cut, weight, weightedAmp, xWeight, (hOne k).mp (hvSupp hk), mul_one]
    · have hOff : v k = 0 := Function.notMem_support.mp (fun h => hk (subset_tsupport v h))
      simp only [cut, weightedAmp, xWeight, hOff, smul_zero]
  refine ⟨a, ha, hSame ▸ hRead v hv, ?_⟩
  intro s _ p hp f hf hfNorm hfSupp
  let U := ball (s^2 • p) 10
  have hSuppCut : tsupport (cut f) ⊆ U :=
    (tsupport_smul_subset_right (weight m) f).trans hfSupp
  have hLocalEq : cut f = weightedAmp f (U.indicator (weight m)) := by
    funext k
    by_cases hk : k ∈ U
    · simp only [cut, weightedAmp, indicator_of_mem hk]
    · have hOff : f k = 0 := Function.notMem_support.mp (fun h => hk (hfSupp (subset_tsupport f h)))
      simp only [cut, weightedAmp, hOff, smul_zero]
  refine ⟨cut f, hAnn hf, hSuppCut, ?_, hRead f hf⟩
  rw [hLocalEq]
  have hLocalNonneg : 0 ≤ (11 * (1 + s^2)) ^ m := by positivity
  have hU : IsOpen U := isOpen_ball
  refine (normAmp_weighted_le hf.1 ((hSmooth m 0).continuous.measurable.indicator hU.measurableSet)
    hLocalNonneg (fun k => ?_)).trans_eq ?_
  · by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]
      have hkn : ‖k‖ ≤ s^2 + 10 := by
        have hk' : ‖k - s^2 • p‖ < 10 := by
          simpa only [U, mem_ball, dist_eq_norm] using hk
        calc
          ‖k‖ = ‖(k - s^2 • p) + s^2 • p‖ := by rw [sub_add_cancel]
          _ ≤ ‖k - s^2 • p‖ + ‖s^2 • p‖ := norm_add_le _ _
          _ ≤ s^2 + 10 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), hp, mul_one]
            linarith
      exact hWeightBound _ ((hBracket k).trans (by nlinarith [sq_nonneg s]))
    · rw [indicator_of_notMem hk, abs_zero]
      exact hLocalNonneg
  · rw [hfNorm, mul_one, mul_pow]

end QG.Scalar.Measurements.Stations
