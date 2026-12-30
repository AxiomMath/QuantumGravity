import QG.Scalar.Fields.Newton.Evolution.HighRadialCover
import QG.Scalar.Fields.Newton.Angular.HighConeMargin
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
import QG.Scalar.Fields.Newton.Activation.HighSelectedEstimate

/-! The fitted margin and inactive radial graph cover the same live
bank, including dates where the defect changes between the two ranges. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private high_live_uniform_date high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F)
    (hWin : R₀.d.windows = S.design.windows)
    (hOrder : QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ 1 1)
    (ha : S.blocks.a ≤ highFlightCap c)
    (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hW : TrialOnsets S.design.windows) (hSlow : ∀ᶠ j in atTop, bits j ≤ j)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))

include hWin hOrder ha hWide hW hSlow hL hb hx hFloor hLive

omit hx in
/-- The incident floors pay the fitted margin uniformly on the moving collar. -/
theorem high_arc_cover {z : ℕ → ℝ → Amp}
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (z n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (z n s) ∧ Amplitude (toAmp c (z n s)) ∧
        L n*xNorm 0 (z n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, HighRadialCover S R₀ (L n) (z n s)
      (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (z n s)) (L n) i) ε := by
  intro ε hε
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  have hSmall (m : ℕ) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ s, xNorm m (z n s) ≤ r := by
    apply high_live_uniform_date
    intro s
    refine ((high_live_energy_tendsto c (hEntry s).input hb m).eventually_le_const hr).mono ?_
    intro n hn
    exact (xNorm_eq_of_ae m (toEnergy_toAmp c (z n (s n)))).symm.trans_le hn
  have hCap : ∀ᶠ n in atTop, ∀ s, xNorm 0 (z n s)^2 ≤ 2 := by
    apply high_live_uniform_date
    intro s
    refine (high_live_cap hb (hEntry s)).mono ?_
    intro n hn
    simpa only [xNorm_eq_of_ae 0 (toEnergy_toAmp c (z n (s n)))] using hn
  filter_upwards [hL.eventually (high_cone_margin c S trial hW
      (ha.trans (high_flight_cap c).2) hSlow hWide (c₀ := 1/2) (by norm_num)),
    hFloor, hLive, hPath, hL.eventually_ge_atTop (1:ℝ), hSmall 2 hRadius, hSmall 1 hε, hCap]
    with n hPay hf hList hPath hl hSmall₂ hSmall₁ hCap
  intro s
  let e₀ := xNorm 0 (toEnergy c (x n))^2
  let e := xNorm 0 (z n s)^2
  let d₀ := L n * e₀
  have hl₀ := zero_lt_one.trans_le hl
  by_cases hDef : L n^(94/100:ℝ) ≤ L n*e - ‖L n • flux (z n s)‖
  · obtain ⟨hy, hAmp, hBand⟩ := hPath s
    have hd₀ : 0 < d₀ := (Real.rpow_pos_of_pos hl₀ _).trans_le hf.2
    have hLower : (31/32:ℝ)*e₀ ≤ e := by
      apply le_of_mul_le_mul_left _ hl₀
      calc
        L n * ((31/32:ℝ)*e₀) = (31/32:ℝ)*d₀ := by dsimp only [d₀]; ring
        _ ≤ L n * e := hBand.1
    have hShare : (1/2:ℝ)*(broadShareStage S.design.windows (L n))^(-6:ℝ) ≤ e := calc
      _ ≤ (1/2:ℝ)*e₀ := mul_le_mul_of_nonneg_left hf.1.le (by norm_num)
      _ ≤ (31/32:ℝ)*e₀ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ _ := hLower
    have hClock : L n^(99/100:ℝ)/4 ≤ L n*e := calc
      _ ≤ (31/32:ℝ) * L n^(99/100:ℝ) := by
        linarith only [Real.rpow_nonneg hl₀.le (99/100:ℝ)]
      _ ≤ (31/32:ℝ) * d₀ := mul_le_mul_of_nonneg_left hf.2 (by norm_num)
      _ ≤ _ := hBand.1
    exact Or.inl (hPay (y := z n s) hy hAmp
      (fun p => (hEntry (fun _ => s)).input.weighted n p)
      (hSmall₂ s) (hCap s) hShare hClock hDef hd₀ hBand hList)
  · have hPower : L n^(94/100:ℝ) ≤ L n^(95/100:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    exact Or.inr ⟨high_inactive_live_graph S R₀ hWin hOrder,
      (lt_of_not_ge hDef).le.trans hPower, hSmall₁ s⟩

/-- The incident label is the constant path through the same cover. -/
theorem high_incident_cover :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, let y := toEnergy c (x n)
      HighRadialCover S R₀ (L n) y
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i) ε := by
  have hPath : ∀ᶠ n in atTop, ∀ s : ℝ,
      SmoothEnergy (toEnergy c (x n)) ∧ Amplitude (toAmp c (toEnergy c (x n))) ∧
        L n*xNorm 0 (toEnergy c (x n))^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)) := by
    filter_upwards [(hx.labels hL hb S.design.windows).1.smooth, hL.eventually_ge_atTop 0]
      with n hs hl s
    have hd : 0 ≤ L n*xNorm 0 (toEnergy c (x n))^2 := mul_nonneg hl (sq_nonneg _)
    exact ⟨hs.1, hs.2, by constructor <;> linarith only [hd]⟩
  intro ε hε
  filter_upwards [high_arc_cover S trial R₀ hWin hOrder ha hWide hW hSlow hL hb hFloor hLive
      (z := fun n _ => toEnergy c (x n)) (fun _ => QG.Scalar.Dynamics.Einstein.orbit_entry_energy hx)
      hPath ε hε] with n hn
  exact hn 0

end QG.Scalar.Fields
