import QG.Scalar.Fields.Newton.Evolution.HighIncidentMargin

/-! The separated temporal margin along the moving live segment. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_nonneg)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private high_live_uniform_date high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

/-- The incident floors and the moving relative band give the scalar
margin at every date with the separated defect bound. -/
theorem high_arc_margin {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (hW : TrialOnsets S.design.windows) (ha : S.blocks.a ≤ 1)
    (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    {y : ℕ → ℝ → Amp} {I : Set ℝ}
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hDefect : ∀ᶠ n in atTop, ∀ s ∈ I,
      xNorm 0 (y n s)^2/100000 ≤ xNorm 0 (y n s)^2 - ‖flux (y n s)‖) :
    ∀ᶠ n in atTop, ∀ s ∈ I,
      ‖L n • flux (y n s)‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 (y n s)^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n s)) (L n) i) := by
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  have hSmall (m : ℕ) {a : ℝ} (ha : 0 < a) : ∀ᶠ n in atTop, ∀ s, xNorm m (y n s) ≤ a := by
    apply high_live_uniform_date
    intro s
    refine ((high_live_energy_tendsto c (hEntry s).input hb m).eventually_le_const ha).mono ?_
    intro n hn
    exact (xNorm_eq_of_ae m (toEnergy_toAmp c (y n (s n)))).symm.trans_le hn
  filter_upwards [hL.eventually (high_separated_margin S trial hW ha hslow
      (c₀ := 1/2) (by norm_num)), hFloor, hLive, hPath, hDefect, hL.eventually_gt_atTop 0,
    hSmall 2 hRadius, hSmall 0 zero_lt_one]
    with n hPay hf hList hPath hDef hl hSmall₂ hSmall₀
  intro s hs
  let e₀ := xNorm 0 (toEnergy c (x n))^2
  let e := xNorm 0 (y n s)^2
  let d₀ := L n * e₀
  obtain ⟨hy, hAmp, hBand⟩ := hPath s
  have hd₀ : 0 < d₀ := (Real.rpow_pos_of_pos hl _).trans_le hf.2
  have hSize : e ≤ 2 :=
    (pow_le_pow_left₀ (xNorm_nonneg 0 _) (hSmall₀ s) 2).trans (by norm_num)
  have hLower : (31/32:ℝ)*e₀ ≤ e := by
    apply le_of_mul_le_mul_left _ hl
    calc
      L n * ((31/32:ℝ)*e₀) = (31/32:ℝ)*d₀ := by dsimp only [d₀]; ring
      _ ≤ L n * e := hBand.1
  have hShare : (1/2:ℝ)*(broadShareStage S.design.windows (L n))^(-6:ℝ) ≤ e := calc
    _ ≤ (1/2:ℝ)*e₀ := mul_le_mul_of_nonneg_left hf.1.le (by norm_num)
    _ ≤ (31/32:ℝ)*e₀ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ ≤ _ := hLower
  have hClock : L n^(99/100:ℝ)/4 ≤ L n * e := calc
    _ ≤ (31/32:ℝ) * L n^(99/100:ℝ) := by
      linarith only [Real.rpow_nonneg hl.le (99/100:ℝ)]
    _ ≤ (31/32:ℝ) * d₀ := mul_le_mul_of_nonneg_left hf.2 (by norm_num)
    _ ≤ _ := hBand.1
  exact hPay (y := y n s) hy hAmp (fun p => (hEntry (fun _ => s)).input.weighted n p)
    (hSmall₂ s) hSize hShare hClock (hDef s hs) hd₀ hBand hList

end QG.Scalar.Fields
