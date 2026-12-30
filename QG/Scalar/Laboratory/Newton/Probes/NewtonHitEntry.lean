import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFitted
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOpening
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnLoad
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPrices
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnShear

/-! The position tests at the actual fitted entrance label. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The fixed physical entrance label meets the fitted detector's bounds
at the entry scale of the forward colour pair. -/
theorem NewtonHitFitted.entry {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {D : Bool → NewtonLocalGroup c} {A : Shear c}
    (h : NewtonHitFitted s visible first stage K near D A)
    {z : Label} (hz : 0 < normAmp (energyData c z)) {p b : ℝ} (hp : 17 ≤ p) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let θ := 1 / (64 * p)
      let E := completedSectors.jointEnergy c.hbar 1
      let x := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      ∀ {H : Bool → ℕ → ℕ → Op completedHilbert} {y : Amp},
        NewtonColourPair c s visible stage K H near false b L p ((1 + L^θ)^p)
          ((1 + L^θ)^p * L^(1/64:ℝ)) x y →
        ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
          NewtonRayPosition c s visible first stage K near D L x v := by
  let f := amplitude c.hbar z
  have hfEnergy : X 2 (toEnergy c f) := Canonical.CarrierLabels.smoothLabels c z 2
  obtain ⟨η, hη, fitted⟩ := h (energyData c z) hfEnergy hz
  have hNear : xNorm 2 (toEnergy c f - energyData c z) ≤ η := by
    change xNorm 2 (energyData c z - energyData c z) ≤ η
    simpa only [sub_self, Geometry.xNorm_zero] using hη.le
  let R := normAmp (weightAmp (labelWeight 3) f)
  obtain ⟨B, hB, shear⟩ := newton_turn_shear A (show 0 ≤ R from Real.sqrt_nonneg _)
  obtain ⟨U, hU, load⟩ := newton_turn_load c hB
  filter_upwards [eventually_ge_atTop (1 : ℝ), newton_turn_entry_label (c := c) z,
    shear, newton_turn_prices hp hη, fitted (U := U) (R := 1) hU hb le_rfl]
    with L hL₁ label fit prices position
  intro hL θ E x H y pair v hv hvN
  have hL₆₄ : 0 < L^(1/64:ℝ) := by positivity
  have hPrice : (1 + L^θ)^p * L^(1/64:ℝ) ≤ L^(1/4:ℝ) :=
    (prices hL₆₄ hL₆₄ hL₆₄ le_rfl le_rfl le_rfl).1
  obtain ⟨_, _, hxEnergy, hLower, hInput⟩ := newton_ray_incident hL₁ hp hPrice pair
  obtain ⟨hv', hvGraph⟩ := hInput hv hvN
  obtain ⟨hx, hxW, hx₁, hx₆₅⟩ := fit hL label.1 label.2.1 le_rfl label.2.2
  obtain ⟨hMean, hUpper⟩ := load hx hxW hx₁
  exact position hL label.1 hfEnergy hNear hx hxW hxEnergy
    (by simpa only [one_mul] using hx₆₅) hMean hLower hUpper v hv' hvN hvGraph

end QG.Scalar.Laboratory
