import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Placement.RegisteredOccupiedSandwich
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftTail

/-! The inverse occupied and conversion factors on the opening column. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Witness
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (NewtonSoftPosition newton_soft_conversion)
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
open private soft_tail_rate from QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftTail
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- The inverse occupied pair and inverse conversion move the opening
column by at most the incident cutoff error. -/
theorem opening_soft_tail {c : Constants} (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (Sa Ss R : Unitary completedHilbert completedHilbert)
    (hSa : let P := occupiedProjection c W start; ∀ u, Sa u - u = P (Sa (P u) - P u))
    (hSs : let P := occupiedProjection c W start; ∀ u, Ss u - u = P (Ss (P u) - P u))
    {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {K : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    (hR : Installed D c s stage ha K B first R) (hB : 0 < B)
    (hK : NewtonSoftPosition c first K) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (toEnergy c f)^2 ≤ 1 → normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v : completedHilbert.E}, (completedSectors.fock c.hbar).energy.graphBound 16 v (L^(1/4:ℝ)) →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        (∃ y, ‖u-y‖ ≤ (L^12)⁻¹ * L^(1/4:ℝ) ∧
          ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n y k ≠ 0 →
            ¬Canonical.CellRegion.carrier c W start k) →
        ‖((Sa.trans Ss).symm.trans R.symm) u - u‖ ≤ L⁻¹ := by
  filter_upwards [newton_soft_conversion hR hB hK 1, eventually_ge_atTop (6:ℝ)]
    with L hConv hL
  intro f hf hfW hfE hEnergy hWeight v hv u hApprox
  obtain ⟨z, hz, hzN⟩ := hv
  obtain ⟨y, hy, hSupport⟩ := hApprox
  let P := occupiedProjection c W start
  have hZero : P y = 0 := by
    apply wave_extensionality (base c).F
    intro n
    have hWaveZero : completedSectors.wave n (0 : completedHilbert.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using completedSectors.wave_smul n (0 : ℂ) (0 : completedHilbert.E)
    filter_upwards [occupiedProjection_wave c W start n y, hSupport n, hWaveZero]
      with k hWave hk hZeroWave
    change (base c).F.wave n (P y) k = completedSectors.wave n (0 : completedHilbert.E) k
    rw [hWave, hZeroWave]
    change _ = (0 : Spins n → ℂ)
    by_cases hOn : Canonical.CellRegion.carrier c W start k
    · rw [ite_eq_left hOn]
      change completedSectors.wave n y k = 0
      by_contra hn
      exact hk hn hOn
    · rw [ite_eq_right hOn]
  have hFixed (V : Unitary completedHilbert completedHilbert)
      (hV : ∀ w, V w - w = P (V (P w) - P w)) : V.symm y = y := by
    have hVy : V y = y := sub_eq_zero.mp (by rw [hV, hZero, map_zero, sub_zero, map_zero])
    exact V.symm_apply_eq.mpr hVy.symm
  let U := (Sa.trans Ss).symm
  have hUy : U y = y := by
    change Sa.symm (Ss.symm y) = y
    rw [hFixed Ss hSs, hFixed Sa hSa]
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le hL₁
  have hN := Real.rpow_nonneg hL₀.le (1/4:ℝ)
  have hInv : (L^12)⁻¹ ≤ (L^10)⁻¹ :=
    inv_anti₀ (pow_pos hL₀ 10) (pow_le_pow_right₀ hL₁ (by decide))
  have hOcc : ‖U u - u‖ ≤ 2 * (L^10)⁻¹ * L^(1/4:ℝ) := calc
    _ ≤ ‖U u - y‖ + ‖y - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖U (u - y)‖ + ‖u - y‖ := by rw [map_sub, hUy, norm_sub_rev y u]
    _ = 2 * ‖u - y‖ := by rw [U.norm_map, two_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right hInv hN)) (by norm_num)
  have hConversion : ‖R.symm u - u‖ ≤ 4 * (L^5)⁻¹ * L^(1/4:ℝ) :=
    (hConv hf hfW hfE hEnergy hWeight hz).trans (mul_le_mul_of_nonneg_left hzN (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.symm u) _).trans ?_
  change ‖R.symm (U u) - R.symm u‖ + _ ≤ _
  rw [← map_sub, R.symm.norm_map]
  exact (add_le_add hOcc hConversion).trans (soft_tail_rate hL hN le_rfl)

/-- The same estimate for the installed anchor, slow and conversion
factors of the selected physical word. -/
theorem opening_physical_soft_tail {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {n j₀ visible : ℕ} {η δ : ℝ}
    {cube : WickVertexCubeFamily n} {Z : Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell) :
    let V : Unitary completedHilbert completedHilbert := (Q.Sa.map.trans Q.Ss.map).symm.trans Q.R.map.symm
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (toEnergy c f)^2 ≤ 1 → normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v : completedHilbert.E}, (completedSectors.fock c.hbar).energy.graphBound 16 v (L^(1/4:ℝ)) →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        (∃ y, ‖u-y‖ ≤ (L^12)⁻¹ * L^(1/4:ℝ) ∧
          ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n y k ≠ 0 →
            ¬Canonical.CellRegion.carrier c S.design.windows S.fit.region.carrierStart k) →
        ‖V u - u‖ ≤ L⁻¹ :=
  opening_soft_tail S.design.windows S.fit.region.carrierStart Q.Sa.map Q.Ss.map Q.R.map
    Q.anchor.sandwich Q.slow.sandwich Q.conversion
    (half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))) Q.lastPosition

end QG.Scalar.Dynamics.Einstein
