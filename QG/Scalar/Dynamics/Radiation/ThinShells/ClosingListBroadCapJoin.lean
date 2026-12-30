import QG.Scalar.Fields.Newton.Profiles.NewtonColourExclusion
import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Joining the physical energy cap with a wave support and applying the exclusion. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false

theorem broad_energy_join (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {u z b : completedHilbert.E} {d : ℝ},
      ‖u-z‖ ≤ d → ‖u-b‖ ≤ d → boundedEnergy (base c) (L^(201/200 : ℝ)) b →
      ∃ x : completedHilbert.E, ‖u-x‖ ≤ 3*d ∧
        ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n x k ≠ 0 →
          Canonical.RadialDelay.energy c k ≤ L^(101/100 : ℝ) ∧
            completedSectors.wave n z k ≠ 0 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).eventually_ge_atTop c.mass⁻¹]
    with L hL hGrowth
  intro u z b d huz hub hb
  let B := c.mass*L^(101/100 : ℝ)
  let Q : Op completedHilbert := (base c).F.energy.P (Iic B)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hCap : L^(201/200 : ℝ) ≤ B := calc
    _ = (c.mass*c.mass⁻¹)*L^(201/200 : ℝ) := by rw [mul_inv_cancel₀ hm.ne', one_mul]
    _ ≤ (c.mass*L^(1/200 : ℝ))*L^(201/200 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrowth hm.le) (by positivity)
    _ = _ := by dsimp only [B]; rw [mul_assoc, ← Real.rpow_add hL₀]; norm_num
  have hFix : Q b = b := boundedEnergy_mono hCap hb
  have hBZ : ‖b-z‖ ≤ d+d :=
    (norm_sub_le_norm_sub_add_norm_sub b u z).trans
      (add_le_add (by rwa [norm_sub_rev]) huz)
  have hClose : ‖b-Q z‖ ≤ d+d := by
    rw [← hFix, ← map_sub]
    exact (response_projection_contract (x := base c) (base c).F.energy
      (measurableSet_Iic (a := B)) (b-z)).trans hBZ
  refine ⟨Q z, ?_, ?_⟩
  · calc
      _ ≤ ‖u-b‖ + ‖b-Q z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ d+(d+d) := add_le_add hub hClose
      _ = _ := by ring
  · intro n
    have hWave : ∀ᵐ k ∂volume, completedSectors.wave n (Q z) k =
        if (freeTotal c.hbar k).1 ∈ Iic B then completedSectors.wave n z k else 0 :=
      energy_wave (x := base c) (measurableSet_Iic (a := B)) n z
    filter_upwards [hWave] with k hk hNonzero
    by_cases hK : (freeTotal c.hbar k).1 ∈ Iic B
    · rw [ite_eq_left hK] at hk
      exact ⟨(div_le_iff₀ hm).mpr (by simpa only [B, mul_comm] using (mem_Iic.mp hK)),
        hk ▸ hNonzero⟩
    · exact False.elim (hNonzero (hk.trans (ite_eq_right hK)))

theorem broad_exclusion_norm (c : Constants) (W : Canonical.RadialDelay.Windows) (start : ℝ)
    {u x : completedHilbert.E} {d : ℝ} (h : ‖u-x‖ ≤ d)
    (hx : ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n x k ≠ 0 →
      ¬(k ∈ Canonical.RadialDelay.windowSet c W n ∨ Canonical.CellRegion.carrier c W start k))
    {B : ℝ} (P : Op completedHilbert) (hP : NewtonColourMask c P)
    (wave : ∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
      ((newtonColourExclusion c W start B).value n k : ℂ) • completedSectors.wave n v k) :
    ‖P u-u‖ ≤ 2*d := by
  have hFix : P x = x := by
    apply completedSectors.ext
    intro n
    filter_upwards [wave n x, hx n] with k hk hs
    by_cases hZero : completedSectors.wave n x k = 0
    · rw [hk, hZero, smul_zero]
    · have hCarrier : ¬ Canonical.CellRegion.carrier c W start k :=
        fun hc => hs hZero (Or.inr hc)
      rw [hk]
      simp [newtonColourExclusion, hCarrier]
  calc
    _ ≤ ‖P u-P x‖ + ‖P x-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖P (u-x)‖ + ‖u-x‖ := by rw [map_sub, hFix, norm_sub_rev x u]
    _ ≤ d+d := add_le_add ((hP.contract (u-x)).trans h) h
    _ = _ := (two_mul d).symm

end QG.Scalar.Dynamics.Radiation
