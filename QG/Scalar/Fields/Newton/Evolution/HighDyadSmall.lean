import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! A relative bound on each late row of the selected signed trial. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The saturation cap and the active mass collar bound the signed row
by one thousandth of the incident energy, uniformly on late dyads. -/
theorem high_dyad_small {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀) :
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*S.blocks.a)/4 →
      L * normAmp (toEnergy c f)^2/4 ≤ c.mass*S.blocks.a*scale i →
      |newtonSignedValue S.design trial.stages f L i| ≤ normAmp (toEnergy c f)^2/1000 := by
  let a := S.blocks.a
  let d := S.design
  let P := trial.stages
  let R := S.fit.region
  have ha : 0 < a := S.blocks.a_pos
  have hm := planck_pos c
  let ε := P.b₀ * a^3 / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity [P.positive]
  obtain ⟨J, B, _, η, hη, hCopy⟩ := newton_copy_limit (c := c) ha P.positive trial.positive hε
  have hFree : S.core.fullSignedRealization.F = completedSectors.fock c.hbar := rfl
  obtain ⟨_, _, hRead⟩ := newton_ordered_value (x := S.core.fullSignedRealization)
    completedSectors hFree ha
  have hZero : Graph ((completedSectors.fock c.hbar).energy.power 1) (0 : completedHilbert.E) 0 :=
    graphMem.mpr ((completedSectors.fock c.hbar).energy.power 1).graph.zero_mem
  let β (j : ℕ) := (bits j : ℝ)
  let Bcopy := c.mass⁻¹ ^ 2 * (P.b₀ * a^3)
  have hBcopy : 0 ≤ Bcopy := by dsimp only [Bcopy]; positivity [P.positive]
  have hstage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_ge_atTop S.blocks.trialPower, hstage.eventually (eventually_ge_atTop J),
    (trial.unbounded.comp hstage).eventually_ge_atTop B, (trial.width.comp hstage).eventually_ge_atTop 1]
    with i hi hJ hB hw
  intro L hL f hf hfW hE hY hLower
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 < scale i := by unfold scale; positivity
  have hScale := div_pos hr hL₀
  have he := (amplitude_norm_of_X hE).1
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
  let w := newtonDyadWick d a β ℓ f L i
  change |newtonDyadValue d P f L i w| ≤ _
  erw [newtonDyadValue, dite_eq_left hi]
  change |scale i / L * newtonGramValue d R f L i ^ 2 *
    newtonGramSoftValue (P.words j) f L (scale i) w| ≤ _
  by_cases hActive : newtonGramValue d R f L i = 0
  · simp only [hActive, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, abs_zero]
    positivity
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 := left_ne_zero_of_mul hActive
  let z (q : ℝ) := newtonOrderedCenter c R.profiles j q (scale i) (trialOrderedHeight (β j)) f L
  let t (q : ℝ) := newtonOrderedCopyValue c a j (β j) (P.words j).saturation (P.words j).slack
    (z q) (w q)
  have hh : 1 ≤ trialOrderedHeight (β j) := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hEdge (q : ℝ) (hq : q = 1 ∨ q = 2) : |t q| ≤ Bcopy := by
    have hz : ‖z q‖ ≤ 16 * a := (hRead R.profiles j q (scale i) _ hr hh hL hf hfW he hLower hZero).1
    have hTaylor : |(w q).1| ≤ ε :=
      newton_wick_margin ha (opening_radii trial.margin).1 β ℓ j hw hL₀ hr hf hE hY hMass q
    obtain ⟨hUnit, hReserve⟩ := trialPlanckGrams (x := S.core.fullSignedRealization)
      completedSectors hFree ha β ℓ
      (P.start.trans j.property) (P.lower j j.property) (P.upper j j.property)
      (P.widths j j.property) hL₀ hr hf hfW he hMass q hq
    have hErr := hCopy j hJ (β j) hB (P.words j) (trial.controls j) (z q) (w q) 0 hη.le hz hTaylor
      (by simpa only [w, newtonDyadWick, j, β, add_zero] using hUnit)
      (by simpa only [w, newtonDyadWick, j, β, add_zero, div_eq_mul_inv, mul_comm (↑(bits ↑j) : ℝ)⁻¹]
        using hReserve)
    let v := newtonBiasedCopyValue c a j (β j) (P.words j).saturation (P.words j).slack (z q) (w q)
    have hAbs : |v| ≤ P.b₀ * a^3 := calc
      _ ≤ |v - (w q).1| + |(w q).1| := by
        simpa only [sub_zero] using abs_sub_le v (w q).1 0
      _ ≤ ε + ε := add_le_add hErr hTaylor
      _ = _ := by dsimp only [ε]; ring
    change |c.mass⁻¹ ^ 2 * v| ≤ Bcopy
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hAbs (sq_nonneg _)
  have hSoft : |newtonGramSoftValue (P.words j) f L (scale i) w| ≤ 2 * Bcopy := by
    let s := trialOrderedSineSymbol a (z 1)
    change |t 1 + (1/7:ℝ) * s^2 * (t 1 - t 2)| ≤ _
    have hCoeff : (1/7:ℝ) * s^2 ≤ 1/7 := by
      rw [← sq_abs s]
      exact mul_le_of_le_one_right (by norm_num)
        ((pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2))
    have hDiff : |t 1 - t 2| ≤ Bcopy + Bcopy := by
      have hTriangle : |t 1 - t 2| ≤ |t 1| + |t 2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (t 1) (-(t 2))
      exact hTriangle.trans (add_le_add (hEdge 1 (Or.inl rfl)) (hEdge 2 (Or.inr rfl)))
    calc
      _ ≤ |t 1| + |((1/7:ℝ) * s^2) * (t 1 - t 2)| := abs_add_le _ _
      _ = |t 1| + ((1/7:ℝ) * s^2) * |t 1 - t 2| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (1/7:ℝ) * s^2 by positivity)]
      _ ≤ Bcopy + (1/7) * (Bcopy + Bcopy) :=
        add_le_add (hEdge 1 (Or.inl rfl)) (mul_le_mul hCoeff hDiff (abs_nonneg _) (by norm_num))
      _ ≤ _ := by linarith only [hBcopy]
  have hOuter : |newtonGramValue d R f L i| ≤ 2 / a := by
    have hAct : |newtonActivationValue d R.profiles a i (trialOrderedExteriorTaper d.windows i) f L| ≤ 1 :=
      abs_newtonActivationSymbol_le a (R.profiles.epsilon j) (fun l =>
        newtonReading f L (scale i)
          (newtonActivationLeg c R.profiles j (scale i) (trialOrderedExteriorTaper d.windows i) l))
    rw [newtonGramValue, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hAct).trans
      (movingOrderedWaitTaylorMassProfile_bound c ha _)
  have hEnergy : (scale i/L) * (5/8*(c.mass*a)) ≤ normAmp (toEnergy c f)^2 := by
    have hSupport := (movingOrderedWaitTaylorMassProfile_support c ha hMass).1
    have hRatio : (scale i/L) * (L/scale i) = 1 := by field_simp
    calc
      _ ≤ (scale i/L) * (L/scale i * normAmp (toEnergy c f)^2) :=
        mul_le_mul_of_nonneg_left hSupport.le hScale.le
      _ = _ := by rw [← mul_assoc, hRatio, one_mul]
  have hCap : (2/a)^2 * (2 * Bcopy) = c.mass*a/28800 := by
    dsimp only [Bcopy]
    rw [show P.b₀ = c.mass^3/230400 from trial.saturation]
    field_simp [ha.ne', hm.ne']
    ring
  rw [abs_mul, abs_mul, abs_of_nonneg hScale.le, abs_pow]
  calc
    _ ≤ (scale i/L * (2/a)^2) * (2 * Bcopy) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hOuter 2) hScale.le)
        hSoft (abs_nonneg _) (by positivity)
    _ = (scale i/L) * (c.mass*a/28800) := by rw [mul_assoc, hCap]
    _ ≤ normAmp (toEnergy c f)^2/1000 := by
      have hNonneg := mul_nonneg hScale.le (mul_pos hm ha).le
      linarith only [hEnergy, hNonneg]

end QG.Scalar.Fields
