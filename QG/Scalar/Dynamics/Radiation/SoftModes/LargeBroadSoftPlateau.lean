import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergyProfile

/-! The two occupation cutoffs are flat at a sufficiently small weighted centre. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem broad_profile_weighted_square (c : Constants) (l B t : ℝ) {f : Amp}
    (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 2) f)) :
    0 ≤ newtonProfileCentre c l B t f ∧
      newtonProfileCentre c l B t f ≤ c.length^2 * normAmp (weightAmp (labelWeight 2) f)^2 := by
  let W := newtonChargeWeight c l B t
  let R (k : Space3) := Real.sqrt (W k)
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hW (k : Space3) : 0 ≤ W k := by
    dsimp only [W, newtonChargeWeight]
    split <;> positivity
  have hDom (k : Space3) : |R k| ≤ c.length * |labelWeight 2 k| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (labelWeight_nonneg 2 k)]
    have hLabel : ‖k‖ ≤ labelWeight 2 k := calc
      _ ≤ (1 + ‖k‖)^2 := by nlinarith only [norm_nonneg k, sq_nonneg ‖k‖]
      _ ≤ _ := by
        rw [labelWeight]
        exact le_mul_of_one_le_right (sq_nonneg _)
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
    have hFreq : 0 ≤ frequency c k := mul_nonneg hLength (norm_nonneg _)
    calc
      _ ≤ Real.sqrt (frequency c k ^ 2) :=
        Real.sqrt_le_sqrt (newtonChargeWeight_le_square c l B t k)
      _ = frequency c k := Real.sqrt_sq hFreq
      _ ≤ _ := mul_le_mul_of_nonneg_left hLabel hLength
  obtain ⟨hR, hNorm⟩ := weightAmp_budget hf (newtonChargeWeight_measurable c l B t).sqrt
    hfW hLength hDom
  have hPair : newtonProfileCentre c l B t f = normAmp (weightAmp R f)^2 := by
    rw [newtonProfileCentre, window_weight_pair, ← energy_annuli_density_norm _ hR]
    apply integral_congr_ae
    filter_upwards with k
    rw [sq_weightAmp, Real.sq_sqrt (hW k)]
  rw [hPair, ← mul_pow]
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2⟩

/-- The square-root stage weight puts each occupation centre inside its plateau. -/
theorem broad_square_profile_plateaus {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ (l B : ℝ) (i : ℕ) {f : Amp} (_hf : Amplitude f),
      Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight 2) f)^2 * Real.sqrt (1 + w.J i) ≤ ε →
      let s := idealColourCutRadius w i
      let u := w.J i
      let x := newtonProfileCentre c l B (1 / s) f
      let z := newtonProfileCentre c l B (u^32 / s) f
      (newtonColourLogFactor δ a u =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (newtonColourAffineFactor δ u =ᶠ[𝓝 z] (fun _ => 1)) := by
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  obtain ⟨ε,hε,hPlateau⟩ := broad_plateau_of_bound w hδ ha (sq_pos_of_pos hLength)
  exact ⟨ε,hε,fun l B i {f} hf hfW hn => hPlateau l B i
    (fun t => broad_profile_weighted_square c l B t hf hfW) hn⟩

/-- A uniform weighted square bound puts each occupation centre inside its plateau. -/
theorem broad_soft_profile_plateaus {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ (l B : ℝ) (i : ℕ) {f : Amp} (_hf : Amplitude f),
      Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight 2) f)^2 * (1 + w.J i) ≤ ε →
      let s := idealColourCutRadius w i
      let u := w.J i
      let x := newtonProfileCentre c l B (1 / s) f
      let z := newtonProfileCentre c l B (u^32 / s) f
      (newtonColourLogFactor δ a u =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (newtonColourAffineFactor δ u =ᶠ[𝓝 z] (fun _ => 1)) := by
  obtain ⟨ε,hε,h⟩ := broad_square_profile_plateaus w hδ ha
  refine ⟨ε,hε,?_⟩
  intro l B i f hf hfW hn
  have hu : 1 ≤ 1 + w.J i := le_add_of_nonneg_right
    ((by norm_num : (0:ℝ) ≤ 3).trans (w.stage i).1)
  refine h l B i hf hfW ((mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans hn)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_self_of_one_le hu (by norm_num)

/-- A sufficiently small incident centre leaves only the cubic velocity on a near shell. -/
theorem broad_soft_plateau {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i j : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight 2) f)^2 * (1 + w.J i) ≤ ε →
      broadNearDirection C w δ a j hl hf i = newtonCubicVelocity C w i hl hf := by
  obtain ⟨ε, hε, plateau⟩ := broad_soft_profile_plateaus w hδ ha
  refine ⟨ε, hε, ?_⟩
  intro l hl i j f hf hfW hn
  obtain ⟨hχ,hψ⟩ := plateau l (r j) i hf hfW hn
  simp only [broadNearDirection, newtonCubicDirection, broadProfileDirection,
    hχ.eq_of_nhds, hψ.eq_of_nhds, hχ.deriv_eq, hψ.deriv_eq]
  simp

end QG.Scalar.Dynamics.Radiation
