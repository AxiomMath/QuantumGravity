import QG.Scalar.Fields.Newton.Evolution.HighDyadSmall
import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Conservation of the signed energy confines a continuous physical path
to the incident energy collar of its fixed live dyads. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The signed interaction of the fixed live list is too small on either
boundary of the incident collar for a continuous energy path to reach it. -/
theorem high_live_collar {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits ℓ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {e₀ : ℝ} {B : Finset ℕ},
      L^(99/100:ℝ) ≤ L*e₀ → HighLive (c.mass*S.blocks.a) (L*e₀) B →
      ∀ {τ : ℝ}, 0 ≤ τ → ∀ y : ℝ → Amp,
        xNorm 0 (y 0)^2 = e₀ →
        ContinuousOn (fun s => xNorm 0 (y s)) (Icc (-τ) τ) →
        (∀ s, |s| ≤ τ → SmoothEnergy (y s) ∧ Amplitude (toAmp c (y s)) ∧
          (∀ p, Amplitude (weightAmp (labelWeight p) (toAmp c (y s)))) ∧
          xNorm 2 (y s) ≤ Real.sqrt (c.mass*S.blocks.a)/4) →
        (∀ s, |s| ≤ τ →
          xNorm 0 (y s)^2 + ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (y s)) L i =
          xNorm 0 (y 0)^2 + ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (y 0)) L i) →
        ∀ s, |s| ≤ τ → L*xNorm 0 (y s)^2 ∈ Icc (31/32*(L*e₀)) (33/32*(L*e₀)) := by
  let a := c.mass*S.blocks.a
  have ha : 0 < a := mul_pos (planck_pos c) S.blocks.a_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (high_dyad_small S trial)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (2*(a*scale N))]
    with L hL hLarge
  intro e₀ B hLower hLive τ hτ y hE₀ hCont hPath hConserve
  let d₀ := L*e₀
  let e (s : ℝ) := xNorm 0 (y s)^2
  let d (s : ℝ) := L*e s
  let V (s : ℝ) := ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (y s)) L i
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ : 0 < d₀ := (Real.rpow_pos_of_pos hL₀ _).trans_le hLower
  have hdStart : d 0 = d₀ := congrArg (fun x : ℝ => L*x) hE₀
  have hStart : d 0 ∈ Icc (31/32*d₀) (33/32*d₀) := by
    rw [hdStart]
    constructor <;> linarith only [hd₀]
  have hLate (i : ℕ) (hi : i ∈ B) : N ≤ i := by
    have hiUpper := ((hLive i).mp hi).2
    by_contra! hlt
    have hScale : scale i ≤ scale N := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt.le
    have hScale₀ : 0 < a * scale N := mul_pos ha (by unfold scale; positivity)
    linarith only [hLarge, hLower, hiUpper, hScale₀, mul_le_mul_of_nonneg_left hScale ha.le]
  have hCard : (B.card : ℝ) ≤ 2 := by exact_mod_cast hLive.card ha
  have hSigned (s : ℝ) (hs : |s| ≤ τ) (hd : d s ∈ Icc (31/32*d₀) (33/32*d₀)) :
      |V s| ≤ e s/500 := by
    obtain ⟨hy, hf, hw, hSmall⟩ := hPath s hs
    have hAE : toEnergy c (toAmp c (y s)) =ᵐ[volume] y s := toEnergy_toAmp c (y s)
    have hNorm : normAmp (toEnergy c (toAmp c (y s))) = xNorm 0 (y s) := by
      rw [← xNorm_zero_eq_normAmp, Geometry.xNorm_eq_of_ae 0 hAE]
    have hSmall' : xNorm 2 (toEnergy c (toAmp c (y s))) ≤ Real.sqrt a/4 :=
      (Geometry.xNorm_eq_of_ae 2 hAE).trans_le hSmall
    have hNear := (hLive.move hd₀ hd).1
    have hRow (i : ℕ) (hi : i ∈ B) :
        |newtonSignedValue S.design trial.stages (toAmp c (y s)) L i| ≤ e s/1000 := by
      have hFloor : d s/4 ≤ a*scale i := by
        have hdNonneg : 0 ≤ d s := by dsimp only [d, e]; positivity
        linarith only [hdNonneg, (hNear i hi).1]
      have h := hN i (hLate i hi) hL hf hw (X_ae (hy 2) hAE.symm) hSmall'
        (by rw [hNorm]; exact hFloor)
      simpa only [hNorm, e] using h
    calc
      |V s| ≤ ∑ i ∈ B, |newtonSignedValue S.design trial.stages (toAmp c (y s)) L i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ B, e s/1000 := Finset.sum_le_sum hRow
      _ = (B.card : ℝ) * (e s/1000) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (e s/1000) := mul_le_mul_of_nonneg_right hCard (by dsimp only [e]; positivity)
      _ = e s/500 := by ring
  have hScaled (s : ℝ) (hs : |s| ≤ τ) (hd : d s ∈ Icc (31/32*d₀) (33/32*d₀)) :
      |L * V s| ≤ d s/500 := by
    rw [abs_mul, abs_of_pos hL₀]
    exact (mul_le_mul_of_nonneg_left (hSigned s hs hd) hL₀.le).trans_eq
      (by dsimp only [d]; ring)
  have hZero : |(0 : ℝ)| ≤ τ := by simpa only [abs_zero] using hτ
  have hInitial := abs_le.mp (hScaled 0 hZero hStart)
  rw [hdStart] at hInitial
  have hInterior (s : ℝ) (hs : |s| ≤ τ) (hd : d s ∈ Icc (31/32*d₀) (33/32*d₀)) :
      d s ∈ Ioo (31/32*d₀) (33/32*d₀) := by
    have hEnergy : d s + L*V s = d₀ + L*V 0 := by
      have hEq : e s + V s = e 0 + V 0 := hConserve s hs
      have hScaledEq := congrArg (fun x : ℝ => L*x) hEq
      change L*(e s + V s) = L*(e 0 + V 0) at hScaledEq
      rw [mul_add, mul_add] at hScaledEq
      change d s + L*V s = d 0 + L*V 0 at hScaledEq
      rwa [hdStart] at hScaledEq
    have hBound := abs_le.mp (hScaled s hs hd)
    exact ⟨by linarith only [hEnergy, hInitial.1, hBound.2, hd₀],
      by linarith only [hEnergy, hInitial.2, hBound.1, hd₀]⟩
  have hdCont : ContinuousOn d (Icc (-τ) τ) := continuousOn_const.mul (hCont.pow 2)
  intro s hs
  have hsI := abs_le.mp hs
  have hZeroI := abs_le.mp hZero
  change d s ∈ Icc (31/32*d₀) (33/32*d₀)
  constructor
  · by_contra! hlt
    have hMid : 31/32*d₀ ∈ Icc (d s) (d 0) :=
      ⟨hlt.le, by rw [hdStart]; linarith only [hd₀]⟩
    obtain ⟨q, hq, hqValue⟩ := isPreconnected_Icc.intermediate_value hsI hZeroI hdCont hMid
    have hqCollar : d q ∈ Icc (31/32*d₀) (33/32*d₀) := by
      rw [hqValue]
      exact ⟨le_rfl, by linarith only [hd₀]⟩
    have h := (hInterior q (abs_le.mpr hq) hqCollar).1
    exact (lt_irrefl _) (hqValue ▸ h)
  · by_contra! hlt
    have hMid : 33/32*d₀ ∈ Icc (d 0) (d s) :=
      ⟨by rw [hdStart]; linarith only [hd₀], hlt.le⟩
    obtain ⟨q, hq, hqValue⟩ := isPreconnected_Icc.intermediate_value hZeroI hsI hdCont hMid
    have hqCollar : d q ∈ Icc (31/32*d₀) (33/32*d₀) := by
      rw [hqValue]
      exact ⟨by linarith only [hd₀], le_rfl⟩
    have h := (hInterior q (abs_le.mpr hq) hqCollar).2
    exact (lt_irrefl _) (hqValue ▸ h)

end QG.Scalar.Fields
