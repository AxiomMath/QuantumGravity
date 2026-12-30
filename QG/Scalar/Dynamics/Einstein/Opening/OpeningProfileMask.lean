import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallProfile

/-! The opening mask reduces to its carrier exclusion on small-square wave support. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a K : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- On the prescribed opening wave support, the mask acts by the carrier
exclusion alone. -/
theorem opening_profile_mask (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ j i : ℕ, L^(2/3 : ℝ) ≤ r (Z.window.d + i) →
      ∀ v : completedHilbert.E,
        (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
          Canonical.RadialDelay.energy c k ≤ L^(5/4 : ℝ) ∧
            (∑ l, frequency c (k l)^2) ≤ K * (W.stage (L^5) : ℝ)^(-5/8 : ℝ)) →
        ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n (Y.mask j i v) k =
          ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) • completedSectors.wave n v k := by
  filter_upwards [opening_small_profile c W hδ ha hK, eventually_ge_atTop (1 : ℝ)]
    with L hProfile hL
  intro j i hs v hv n
  have hL₀ := zero_lt_one.trans_le hL
  have hEnergyCut : L^(5/4 : ℝ) ≤ r (Z.window.d + i)^2 := calc
    _ ≤ L^((2/3 : ℝ) * (2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^(2/3 : ℝ))^2 := Real.rpow_mul_natCast hL₀.le _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hs 2
  have hIndex : Z.window.J i = (W.stage (r (Z.window.d + i)) : ℝ) := Z.scheduled.index i
  have hStage (h : r (Z.window.d + i) ≤ L^5) : Z.window.J i ≤ (W.stage (L^5) : ℝ) :=
    hIndex.trans_le (Nat.cast_le.mpr (W.increasing h))
  filter_upwards [Y.profiles j i n v, hv n] with k hWave hk
  rw [hWave]
  by_cases hz : completedSectors.wave n v k = 0
  · rw [hz, smul_zero, smul_zero]
  · obtain ⟨hEnergy, hSquares⟩ := hk hz
    have hEnergy' : Canonical.RadialDelay.energy c k ≤ L^2 :=
      hEnergy.trans ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (5/4 : ℝ) ≤ 2)).trans_eq
        (Real.rpow_two L))
    have hCut := hProfile (r j) (r (Z.window.d + i)) (Z.window.J i) hs
      (Z.window.stage i).1 (Z.window.stage i).2 hStage k hEnergy' hSquares
    simp only [newtonColourGlobal, ite_eq_left (hEnergy.trans hEnergyCut), hCut, mul_one]

/-- The opening mask fixes waves that also avoid the exclusion threshold. -/
theorem opening_profile_mask_fixed (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ j i : ℕ, L^(2/3 : ℝ) ≤ r (Z.window.d + i) →
      ∀ v : completedHilbert.E,
        (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
          Canonical.RadialDelay.energy c k ≤ L^(5/4 : ℝ) ∧
            (∑ l, frequency c (k l)^2) ≤ K * (W.stage (L^5) : ℝ)^(-5/8 : ℝ)) →
        (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
          ¬ Canonical.CellRegion.carrier c W Ec k ∨
            (∑ l, frequency c (k l)^2) < (W.stage (r j) : ℝ)^(-2/3 : ℝ)) →
        Y.mask j i v = v := by
  filter_upwards [opening_profile_mask Y hδ ha hK] with L hMask
  intro j i hs v hv hOutside
  apply completedSectors.ext
  intro n
  filter_upwards [hMask j i hs v hv n, hOutside n] with k hWave hk
  rw [hWave]
  by_cases hz : completedSectors.wave n v k = 0
  · rw [hz, smul_zero]
  · have hKeep : ¬ (Canonical.CellRegion.carrier c W Ec k ∧
        (W.stage (r j) : ℝ)^(-2/3 : ℝ) ≤ outerSmallSquare c (r j) k) := by
      intro hExclude
      rcases hk hz with hCarrier | hSquare
      · exact hCarrier hExclude.1
      · have hTotal : outerSmallSquare c (r j) k ≤ ∑ l, frequency c (k l)^2 := by
          unfold outerSmallSquare
          exact Finset.sum_le_sum fun l _ => by split <;> simp only [le_refl, sq_nonneg]
        exact hSquare.not_ge (hExclude.2.trans hTotal)
    simp only [newtonColourExclusion, ite_eq_right hKeep, Complex.ofReal_one, one_smul]

end QG.Scalar.Dynamics.Einstein
