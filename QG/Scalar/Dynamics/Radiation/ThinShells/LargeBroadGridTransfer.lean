import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadExteriorGrid

/-! A grid certificate excludes the common carrier before and after a masked dated shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono)
open private datedShell_energy_band from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
open private intervalTest
  from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The common carrier fixes the grid-certified input and the output of
every dated shell on its masked input above the raw lower radius. -/
theorem broad_grid_transfer
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Op completedHilbert),
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      ∀ {l d t : ℝ}, 0 < l → 2 * Z.window.C₁ * 1000 ≤ d →
        t + 2 * (6 * c.hbar * l / c.mass) ≤ 3 * t / 2 →
        ∀ (I : Finset (Set ℝ)), (∀ V ∈ I, MeasurableSet V) →
          (∀ m (k : Shell m), (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 →
            (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 3 * t / 2) →
            ¬ Canonical.CellRegion.carrier c W Ec k) →
          ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
            (base c).F.energy.P (newtonColourBand d 3) v = v →
            (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
              ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) →
            P v = v ∧ ∀ i, r j^(2/3 : ℝ) ≤ r (Z.window.d+i) →
              ∀ {D : ℝ}, 0 ≤ D →
              let S := Z.window.datedShell completedSectors (Y.U D) i
              P (S (Y.mask j i v)) = S (Y.mask j i v) := by
  filter_upwards [broad_grid_dated Y hδ ha] with j dated
  intro P hWave l d t hl hd hSlack I hI hExclude n v hv hEnergy hGrid
  let E : Spectrum completedHilbert := (base c).F.energy
  let M := 6 * c.hbar * l / c.mass
  have hMass := mass_pos c
  have hQuantum := c.quantum
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have ht : t ≤ 3*t/2 := (le_add_of_nonneg_right (mul_nonneg (by norm_num) hM)).trans hSlack
  have hFix (u : completedHilbert.E) (hE : E.P (newtonColourBand d 4) u = u)
      (hG : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m u k ≠ 0 →
        ∀ V ∈ I, (∑ i, intervalTest c l V (k i)) ≤ 3*t/2) : P u = u := by
    apply completedSectors.ext
    intro m
    have hBand := energy_wave (x := base c)
      (show MeasurableSet (newtonColourBand d 4) from measurableSet_Icc) m u
    change ∀ᵐ k ∂volume, completedSectors.wave m (E.P (newtonColourBand d 4) u) k =
      if (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 then completedSectors.wave m u k else 0 at hBand
    rw [hE] at hBand
    filter_upwards [hBand, hG m, hWave m u] with k hk hGrid hP
    by_cases hZero : completedSectors.wave m u k = 0
    · rw [hP, hZero, smul_zero]
    · have hIn : (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 := by
        by_contra hOutside
        exact hZero (hk.trans (ite_eq_right hOutside))
      have hOutside := hExclude m k hIn (hGrid hZero)
      simpa only [newtonColourExclusion, hOutside, false_and, ite_false, Complex.ofReal_one, one_smul] using hP
  have hC₁ : 0 < Z.window.C₁ := (mul_pos (by norm_num) hQuantum).trans_le Z.window.energy
  have hdPos : 0 < d := (show 0 < 2 * Z.window.C₁ * 1000 by positivity).trans_le hd
  have hEnergyWide : E.P (newtonColourBand d 4) v = v :=
    (congrArg (E.P (newtonColourBand d 4)) hEnergy.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hdPos (by norm_num : (3 : ℝ) ≤ 4)) v).trans hEnergy)
  refine ⟨hFix v hEnergyWide (fun m => (hGrid m).mono fun _ hk hne V hV =>
    (hk hne V hV).trans ht), ?_⟩
  intro i hi D hD S
  let u := Y.mask j i v
  have hEnergyIn : E.P (newtonColourBand d 3) u = u :=
    (DFunLike.congr_fun ((Y.masks j i).energy
      (show MeasurableSet (newtonColourBand d 3) from measurableSet_Icc)).eq.symm v).trans
      (congrArg (Y.mask j i) hEnergy)
  have hEnergyOut : E.P (newtonColourBand d 4) (S u) = S u :=
    datedShell_energy_band Z.window hd (Y.U D) i hEnergyIn
  apply hFix (S u) hEnergyOut
  intro m
  filter_upwards [dated hl I hI n v hv hGrid i hi hD m] with k hk hne V hV
  exact (hk hne V hV).trans hSlack

end QG.Scalar.Dynamics.Radiation
