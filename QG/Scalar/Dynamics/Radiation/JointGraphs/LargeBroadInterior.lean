import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadReference
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Interior energy bands and the ceiling for the reference shell. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false

/-- A reference shell between two Newton masks preserves the enlarged
energy band for an input at the interior ceiling. -/
theorem broad_reference_band {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∀ᶠ L : ℝ in atTop, ∀ {D : ℝ} (hD : 0 ≤ D), 2*L^(201/200 : ℝ) ≤ D →
      ∀ i, let B := L^(201/200 : ℝ)
        let X := (base c).F.energy.P (Iic ((3/2)*B))
        (3/2)*B + 2*w.C₁/idealColourCutRadius w i ≤ D ∧
        ∀ {M}, NewtonColourMask c M → ∀ v, boundedEnergy (base c) B v →
          X ((M*broadReference C w hD i*M) v) = (M*broadReference C w hD i*M) v := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 201/200 by norm_num)).eventually_ge_atTop
    (4*w.C₁)] with L hLarge
  intro D hD hCeiling i B X
  have hC₁ : 0 ≤ w.C₁ := (mul_nonneg (by norm_num) c.quantum.le).trans w.energy
  have hB : 0 ≤ B := (mul_nonneg (by norm_num) hC₁).trans hLarge
  have hTransfer : 2*w.C₁/idealColourCutRadius w i ≤ B/2 :=
    (div_le_self (mul_nonneg (by norm_num) hC₁) (idealColourCut_radius_one w i)).trans
      (by linarith only [show 4*w.C₁ ≤ B from hLarge])
  refine ⟨by linarith only [hTransfer, show 2*B ≤ D from hCeiling], ?_⟩
  intro M hM v hv
  have hMask {d : ℝ} {u : completedHilbert.E} (hu : boundedEnergy (base c) d u) :
      boundedEnergy (base c) d (M u) :=
    (DFunLike.congr_fun (hM.energy (measurableSet_Iic (a := d))).eq.symm u).trans (congrArg M hu)
  have hInput : boundedEnergy (base c) B (M v) := hMask hv
  let E := (completedSectors.fock c.hbar).energy
  obtain ⟨z, hz, _⟩ := reached_wait_capped_power E (completedSectors.energyScale c.quantum).nonnegative
    hB (by norm_num : (0 : ℝ) ≤ 253) hInput
  let u : (idealColourEnergyPower completedSectors c).domain := ⟨M v, hz.1⟩
  have hReference := broad_reference_interior C w hD i u hInput
    (by linarith only [hB, hTransfer, show 2*B ≤ D from hCeiling])
  have hOut : boundedEnergy (base c) ((3/2)*B) (broadReference C w hD i u.val) := by
    rw [hReference]
    exact boundedEnergy_mono (by linarith only [hTransfer]) (broad_cubic_energy C w i u hInput)
  exact hMask hOut

/-- The choice `2*L^(201/200)` fits both the broad clipping ceiling and the
physical ceiling at every near dyad. -/
theorem broad_reference_ceiling (c : Constants) :
    ∀ᶠ L : ℝ in atTop, 2*L^(201/200 : ℝ) ≤ L^(11/10 : ℝ) ∧
      ∀ {s}, L^(98/100 : ℝ) ≤ s → 2*L^(201/200 : ℝ) ≤ c.mass*s^2 := by
  have hMass := mass_pos c
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 19/200 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 191/200 by norm_num)).eventually_ge_atTop (2/c.mass)]
    with L hL hClip hPhysical
  have hL₀ := zero_lt_one.trans_le hL
  have hB : 0 ≤ L^(201/200 : ℝ) := Real.rpow_nonneg hL₀.le _
  constructor
  · calc
      _ ≤ L^(19/200 : ℝ)*L^(201/200 : ℝ) := mul_le_mul_of_nonneg_right hClip hB
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  · intro s hs
    have hBelow : 2 ≤ c.mass*L^(191/200 : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hMass).mp hPhysical
    calc
      _ ≤ (c.mass*L^(191/200 : ℝ))*L^(201/200 : ℝ) := mul_le_mul_of_nonneg_right hBelow hB
      _ = c.mass*(L^(98/100 : ℝ))^2 := by
        rw [mul_assoc, ← Real.rpow_add hL₀, ← Real.rpow_mul_natCast hL₀.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hs 2) hMass.le

end QG.Scalar.Dynamics.Radiation
