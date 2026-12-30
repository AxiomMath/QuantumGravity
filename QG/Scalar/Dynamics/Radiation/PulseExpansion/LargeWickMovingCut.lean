import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

/-! Installed cutoff approximation on the two low-energy columns of the moving generator. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private pulseCentre_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private pulseWick_clipped_borel pulseWick_multiplierGraph
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false

variable {H : Hilbert} {c : Constants} {x : Realized c} {N : ℕ}

private theorem moving_cut_comoving_graph (S : Sectors H) (c : Constants)
    {L d : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (p : ℕ) {u : H.E}
    (hu : (S.fock c.hbar).energy.P (Iic d) u = u) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm u) (‖u‖*(1+L*d)^p) := by
  let E := (S.fock c.hbar).energy
  let v := (S.scaling L).symm u
  have hDilation := moving_free_energy_gate_dilation c S hL
    (indBB (measurableSet_Iic (a := d))) v
  have hSymbol : (fun t : ℝ => ind (Iic d) (t/L)) = ind (Iic (L*d)) := by
    funext t
    simp only [ind, indicator, mem_Iic, div_le_iff₀ hL, Pi.one_apply, mul_comm d L]
  change E.bounded (ind (Iic d)) ((S.scaling L) v) =
    (S.scaling L) (E.bounded (fun t => ind (Iic d) (t/L)) v) at hDilation
  rw [hSymbol, boundedInd E measurableSet_Iic, boundedInd E measurableSet_Iic,
    show (S.scaling L) v = u from LinearIsometryEquiv.apply_symm_apply _ _, hu] at hDilation
  have hCap : E.P (Iic (L*d)) v = v := (S.scaling L).injective
    (hDilation.symm.trans ((S.scaling L).apply_symm_apply u).symm)
  simpa only [Real.rpow_natCast, v, LinearIsometryEquiv.norm_map, mul_comm] using
    reached_wait_capped_power E (S.energyScale c.quantum).nonnegative
      (mul_nonneg hL.le hd) (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)) hCap

/-- A single window choice at each prefix gives the desired approximation on
both laboratory columns below the clipping energy, uniformly in the centre. -/
theorem PulseColourApprox.moving_low {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H}
    {T : ℕ → Fin 2 → ((idealColourEnergyPower S c).domain →ₗ[ℂ] x.H.E)}
    (h : PulseColourApprox S w U T) (A : ℕ → ℝ) (q : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ i {y}, PulseCentre c L A y →
      ∀ u : (idealColourEnergyPower S c).domain,
        (S.fock c.hbar).energy.P (Iic (L^(-96/1000:ℝ))) u = (u : x.H.E) →
        let D := S.displacement (dilate L (L • toAmp c y))
        let A₀ := idealColourFinitePrefix w S U i M k
        ∃ huD : D (u : x.H.E) ∈ (idealColourEnergyPower S c).domain,
          ‖A₀ u - T M i u‖ ≤ (L⁻¹)^q * ‖(u : x.H.E)‖ ∧
          ‖A₀ (D (u : x.H.E)) - T M i ⟨D (u : x.H.E), huD⟩‖ ≤ (L⁻¹)^q * ‖(u : x.H.E)‖ := by
  filter_upwards [h A q, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).eventually_ge_atTop 2]
    with L hL hL₁ hGain
  have hL₀ := zero_lt_one.trans_le hL₁
  let d := L^(-96/1000 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg hL₀.le _
  have hCap : 1+L*d ≤ L^(181/200 : ℝ) := by
    have hId : L*d = L^(904/1000 : ℝ) := by
      rw [show L*d = L^(1:ℝ) * L^(-96/1000:ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hL₀]
      norm_num
    have hBase : 1 ≤ L*d := by
      rw [hId]
      exact Real.one_le_rpow hL₁ (by norm_num)
    calc
      _ ≤ 2*(L*d) := by linarith
      _ ≤ L^(1/1000:ℝ) * (L*d) := mul_le_mul_of_nonneg_right hGain (mul_nonneg hL₀.le hd)
      _ = _ := by rw [hId, ← Real.rpow_add hL₀]; norm_num
  intro M
  filter_upwards [hL M] with k hk
  intro i y hy u hu D A₀
  let v := (S.scaling L).symm (u : x.H.E)
  have hv : ‖v‖ ≤ ‖(u : x.H.E)‖ := by dsimp only [v]; rw [LinearIsometryEquiv.norm_map]
  obtain ⟨z, hz, hzN⟩ := moving_cut_comoving_graph S c hL₀ hd (pulseCutOrder q) hu
  have hGraph : (S.fock c.hbar).energy.graphBound (pulseCutOrder q) v
      (‖(u : x.H.E)‖*(L^(181/200:ℝ))^(pulseCutOrder q)) :=
    ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hCap _) (norm_nonneg _))⟩
  have hLeft := hk i hv hGraph (pulseCentre_zero hL₁ hy)
  have hRight := hk i hv hGraph hy
  simp only [toAmp_zero, smul_zero, S.displacement_zero, v,
    LinearIsometryEquiv.apply_symm_apply] at hLeft
  simp only [S.scaling_displacement hL₀ (line_valid hy.amplitude L), v,
    LinearIsometryEquiv.apply_symm_apply] at hRight
  obtain ⟨_, hA⟩ := hLeft
  obtain ⟨huD, hAD⟩ := hRight
  have hPower : L^(-(q:ℝ)) = (L⁻¹)^q := by rw [Real.rpow_neg hL₀.le, Real.rpow_natCast, inv_pow]
  rw [hPower] at hA hAD
  exact ⟨huD, hA, hAD⟩

/-- The bounded clipped multiplier preserves the laboratory graph domain. -/
theorem idealColourFinite_moving_cut_domain (S : Sectors H) (c : Constants)
    (q : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : (idealColourEnergyPower S c).domain) :
    let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
    W (v : H.E) ∈ (idealColourEnergyPower S c).domain :=
  (pulseWick_multiplierGraph S c (pulseWick_clipped_borel q (pow_nonneg hd q)) v).property

end QG.Scalar.Dynamics.Radiation
