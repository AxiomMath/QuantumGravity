import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingSoftColourLeakage
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedLowerGain
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullOuter

/-! Rapid leakage of the literal dressed low incident word in laboratory energy graphs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral

open private closing_splitting_graphs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullOuter
open private closingColour_exp_inverse_power
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourGraphs
open private outgoing_leg_cap
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_projection_contract
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {c : Constants} {x : Realized c}

/-- An arbitrary incident first-kick energy cap suffices for rapid strict
output leakage from the fixed low incident part. The prefix and outer
factor are the installed maps. The estimate holds for the full signed
free orbit and every fixed laboratory graph order. -/
theorem rareReturn_outgoing_dressed_low_incident_leakage {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z P O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (hO : GraphControl x.F.energy O)
    {b₀ dMax : ℝ} (hb₀ : 0 < b₀) (hMax : 0 < dMax)
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (A : Shear c) {f : Amp} (hf : Annular f)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1/2) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ {p : ℝ}, 0 ≤ p → ∀ j : ℕ,
      ∃ K > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b t : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let E := x.F.energy
          let u := rareReturnOutgoingFirstKickFrame A S f L b w
          let v := E.P (Iic d) (x.F.free t u)
          E.graphBound p (E.P (Ioi b₀) (Z v)) (K/L^j*‖w‖) ∧
          E.graphBound p (E.P (Ioi b₀) (O (Z (P v))))
            (K/L^j*‖w‖) := by
  obtain ⟨d, hd₀, hdb, hdMax, γ, hγ, hLeak⟩ :=
    rareReturn_outgoing_soft_colour_leakage_norm C ramp hρ hρ₀ hρ₁ windows hd hcap S Z hZ hb₀ hMax
  obtain ⟨hZGraph, _⟩ := closing_splitting_graphs C ramp hρ hρ₀ hρ₁ windows hd hcap S hF Z hZ
  refine ⟨d, hd₀, hdb, hdMax, fun {p} hp j => ?_⟩
  obtain ⟨k, K₀, hK₀, hMap⟩ := rareReturn_closing_radial_projected_input O hO
    (measurableSet_Ioi (a := b₀)) hp
  let m := max p (k : ℝ)
  have hm : 0 ≤ m := hp.trans (le_max_left _ _)
  obtain ⟨q, D, hq, hD, hZPower⟩ := hZGraph (2*m) (by positivity)
  obtain ⟨K₁, hK₁, hDecay⟩ := closingColour_exp_inverse_power (half_pos hγ) (4*j)
  let E := x.F.energy
  let J := D*(1+d)^q
  let K := (max 1 K₀)*Real.sqrt (2*J)*K₁
  have hJ : 0 < J := mul_pos hD (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  have hGrow := (tendsto_rpow_atTop
    (show 0 < 1-η-1/100-1/4 by linarith)).const_mul_atTop c.quantum
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually hLeak,
    hGrow.eventually_ge_atTop 1, (tendsto_rpow_atTop hη).eventually_ge_atTop (c.hbar*(2*M))]
    with L hL hLeak hLarge hAnnLarge
  intro R hR hRupper b t w hw E' u v'
  have hL₀ := zero_lt_one.trans_le hL
  let a := L^(1/4 : ℝ)
  have ha₀ : 0 < a := Real.rpow_pos_of_pos hL₀ _
  have ha₁ : 1 ≤ a := Real.one_le_rpow hL (by norm_num)
  have hEnergy : R*L^η/L ≤ c.hbar/a := by
    apply (div_le_div_iff₀ hL₀ ha₀).mpr
    have hProduct : L^(1/100 : ℝ)*L^η*a = L^(1/100+η+1/4 : ℝ) := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
    have hAbsorb : L^(1/100+η+1/4 : ℝ) ≤ c.hbar*L := by
      simpa only [one_mul, mul_assoc, ← Real.rpow_add hL₀,
        show 1-η-1/100-1/4+(1/100+η+1/4 : ℝ) = 1 by ring, Real.rpow_one] using
        mul_le_mul_of_nonneg_right hLarge
          (Real.rpow_nonneg hL₀.le (1/100+η+1/4 : ℝ))
    calc
      _ ≤ L^(1/100 : ℝ)*L^η*a := by gcongr
      _ = _ := hProduct
      _ ≤ _ := hAbsorb
  have hKAnn : c.hbar*(2*M) ≤ R*L^η :=
    hAnnLarge.trans (le_mul_of_one_le_left (by positivity) hR)
  have hFree := rareReturn_outgoing_capped_first_kick_soft A S hF hf.1 hδ hM hL₀
    hKAnn hAnn b t hw
  let v := E.P (Iic d) (x.F.free t u)
  have hv : E.P (Iic d) v = v :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl (a := d))).1 (x.F.free t u)
  have hvMax : boundedEnergy x dMax v := boundedEnergy_mono hdMax hv
  have hVNorm : ‖v‖ ≤ ‖w‖ := (reached_projection_contract E measurableSet_Iic _).trans_eq
    ((QG.Scalar.Scattering.free_norm _ _).trans
      ((rareReturnOutgoingFirstKickFrame A S f L b).norm_map _))
  have hSoftFree : (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, 1/a < ‖k j‖) →
      S.wave n (x.F.free t u) k = 0) := by
    intro n
    filter_upwards [hFree n] with k hk ⟨i, hi⟩
    exact hk ⟨i, hEnergy.trans_lt (by
      simpa only [mul_one_div] using mul_lt_mul_of_pos_left hi c.quantum)⟩
  let B := relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi (1/a)}
    (measurableSet_Ioi.preimage continuous_norm.measurable)
  let F := (B.spectral S).P (Iio 1)
  have hFreeFix : F (x.F.free t u) = x.F.free t u :=
    (outgoing_leg_cap S (1/a) _).mpr hSoftFree
  have hVFix : F v = v := by
    change F (E.P (Iic d) (x.F.free t u)) = v
    have hComm := wickVertexDyadic_energyShell_commute S c.hbar B
      (indBB (measurableSet_Iio (a := (1 : ℝ)))) (indBB (measurableSet_Iic (a := d))) (x.F.free t u)
    rw [boundedInd _ measurableSet_Iio, boundedInd _ measurableSet_Iic] at hComm
    rw [← hF] at hComm
    change F (E.P (Iic d) (x.F.free t u)) = E.P (Iic d) (F (x.F.free t u)) at hComm
    rw [hComm, hFreeFix]
  have hvS : (S.fock c.hbar).energy.P (Iic d) v = v := by rw [← hF]; exact hv
  let ε := Real.exp (-(γ/2)*a^(1/16 : ℝ))
  have hNorm : ‖E.P (Ioi b₀) (Z v)‖ ≤ 2*ε^2*‖v‖ := by
    have h := hLeak v ((outgoing_leg_cap S (1/a) v).mp hVFix) hvS
    rw [← hF] at h
    have he : ε^2 = Real.exp (-γ*a^(1/16 : ℝ)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [he]
  have hPos := (freeOrbit x.F c.quantum).positive
  obtain ⟨z, hz, hzN⟩ := positivePower_of_upper_support E hPos hq hd₀.le (v := v) (by
    change ∀ᵐ e ∂E.law v, e ∈ Iic d
    rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨y, hy, hyN⟩ := closing_apply_graphControl hZPower hz
  let zHigh := E.P (Ioi b₀) (Z v)
  have hyHigh := projectionGraph (measurableSet_Ioi (a := b₀)) (powerMeas (2*m)) hy
  obtain ⟨r, hr, hrN⟩ := powerMidpoint hPos (show (0 : ℝ) ≤ 2*m by positivity)
    ((powerZero E zHigh zHigh).mpr rfl) hyHigh
  rw [show (0+2*m)/2 = m by ring] at hr
  have hyHighN : ‖E.P (Ioi b₀) y‖ ≤ J*‖v‖ :=
    (reached_projection_contract E measurableSet_Ioi y).trans
      ((hyN.trans (mul_le_mul_of_nonneg_left hzN hD.le)).trans_eq (by dsimp only [J]; ring))
  have hrB : ‖r‖ ≤ Real.sqrt (2*J)*ε*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact (hrN.trans (mul_le_mul hNorm hyHighN (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hOcap (z : x.H.E) (hz : boundedEnergy x b₀ z) : boundedEnergy x b₀ (O z) := by
    rwa [hOuter z hz]
  have hScale : a^(4*j) = L^j := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hε : ε ≤ K₁/L^j := by
    have h := hDecay (L := a) ha₀
    rw [hScale] at h
    exact (le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ ha₁)).trans h
  have hrPrice : (max 1 K₀)*‖r‖ ≤ K/L^j*‖w‖ := by
    calc
      _ ≤ (max 1 K₀)*(Real.sqrt (2*J)*(K₁/L^j)*‖w‖) :=
        mul_le_mul_of_nonneg_left (hrB.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg _)) hVNorm
            (norm_nonneg _) (by positivity))) (by positivity)
      _ = _ := by dsimp only [K]; ring
  obtain ⟨rₚ, hrₚ, hrₚN⟩ := powerMono hPos (le_max_left p (k : ℝ)) hr
  obtain ⟨rₖ, hrₖ, hrₖN⟩ := powerMono hPos (le_max_right p (k : ℝ)) hr
  refine ⟨⟨rₚ, hrₚ, (hrₚN.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))).trans hrPrice⟩, ?_⟩
  change E.graphBound p (E.P (Ioi b₀) (O (Z (P v)))) _
  rw [hPrefix v hvMax, rareReturn_closing_radial_high_input_eq O hOcap]
  obtain ⟨s, hs, hsN⟩ := hMap hrₖ
  exact ⟨s, hs, (hsN.trans (mul_le_mul (le_max_right 1 K₀) hrₖN
    (norm_nonneg _) (by positivity))).trans hrPrice⟩

end QG.Scalar.Fields
