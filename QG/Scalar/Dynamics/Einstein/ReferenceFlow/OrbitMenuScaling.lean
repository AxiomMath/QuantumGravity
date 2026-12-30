import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyReading
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialConeSymbol
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialOrderedScale
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialActivation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair

/-! Small-ball covariance of a full signed row between laboratory scales. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (dilatedEnergy xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Dynamics.Radiation
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem orbit_menu_label (c : Constants) (p : E) :
    ∃ f : Amp, ∃ hf : X 2 (toEnergy c f), trialStrongPoint hf = p := by
  obtain ⟨y, hy, hCoords⟩ := freeSpace_realize p.property
  have hEq := toEnergy_toAmp c y
  have hf : X 2 (toEnergy c (toAmp c y)) := X_ae hy hEq.symm
  exact ⟨toAmp c y, hf, Subtype.ext ((SmallBranch.coordinates_congr hf hy hEq).trans hCoords)⟩

private theorem orbit_menu_dilation {L N r : ℝ} (hL : 0 < L) (hN : 0 < N) (hr : 0 < r)
    (p : E) :
    newtonPhaseDilation (div_pos hN hr) (newtonPhaseDilation (div_pos hL hN) p) =
      newtonPhaseDilation (div_pos hL hr) p := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize p.property
  rw [← (Subtype.ext he : trialStrongPoint hy = p), newtonPhaseDilation_apply,
    newtonPhaseDilation_apply, newtonPhaseDilation_apply]
  apply Subtype.ext
  change coordinates 2 (dilatedEnergy (N / r) (dilatedEnergy (L / N) y)) =
    coordinates 2 (dilatedEnergy (L / r) y)
  congr 1
  have hRatio : L / N * (N / r) = L / r := by field_simp
  funext k j
  simp only [dilatedEnergy, smul_smul, hRatio]
  rw [← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, mul_comm (N / r) (L / N), hRatio]

/-- One radius works for every dyad and pair of positive laboratory scales.
On the two small balls, the full signed reading has the same shell values
and scales by the inverse laboratory ratio. -/
theorem orbit_menu_scaling (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ∀ {x : Realized c} {M : UpperMesh} (d : Design c M)
      {m : ℕ} {A : CellRegion.Data x d.windows a m}
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages A (fun j => b j) ℓ C₀)
      {L N : ℝ} (hL : 0 < L) (hN : 0 < N) {i : ℕ} (hi : m ≤ i) {f g : E → ℝ},
      OrbitRowReading d P hL hi f → OrbitRowReading d P hN hi g →
      ∀ z : E, ‖z‖ < ρ → ‖newtonPhaseDilation (div_pos hL hN) z‖ < ρ →
        f =ᶠ[𝓝 z] (fun p => (L / N)⁻¹ * g (newtonPhaseDilation (div_pos hL hN) p)) := by
  let R := Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2))
  let B := Real.sqrt (Fintype.card Component)
  have hR : 0 < R := by
    have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    dsimp only [R]
    positivity
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨R / B, div_pos hR hB, ?_⟩
  intro x M d m A b ℓ C₀ P L N hL hN i hi f g hf hg z hz hDz
  let D := newtonPhaseDilation (div_pos hL hN)
  have hBall : ∀ᶠ p : E in 𝓝 z, ‖p‖ < R / B := continuous_norm.continuousAt.eventually_lt
    continuousAt_const hz
  have hDBall : ∀ᶠ p in 𝓝 z, ‖D p‖ < R / B :=
    (continuous_norm.comp D.continuous).continuousAt.eventually_lt continuousAt_const hDz
  filter_upwards [hBall, hDBall] with p hp hDp
  obtain ⟨u, hu, heu⟩ := orbit_menu_label c p
  obtain ⟨v, hv, hev⟩ := orbit_menu_label c (D p)
  have hY {w : Amp} (hw : X 2 (toEnergy c w)) {q : E} (he : trialStrongPoint hw = q)
      (hq : ‖q‖ < R / B) : xNorm 2 (toEnergy c w) ≤ R := by
    refine (xNorm_le_coordinates hw).trans ?_
    change B * ‖trialStrongPoint hw‖ ≤ R
    rw [he, mul_comm]
    exact (le_div_iff₀ hB).mp hq.le
  have hr : 0 < scale i := by unfold scale; positivity
  have hPhysicalShell : newtonPhaseDilation (div_pos hN hr) (D p) =
      newtonPhaseDilation (div_pos hL hr) p := orbit_menu_dilation hL hN hr p
  have hShell : newtonPhaseDilation (div_pos hN hr) (trialStrongPoint hv) =
      newtonPhaseDilation (div_pos hL hr) (trialStrongPoint hu) := by
    simpa only [hev, heu] using hPhysicalShell
  have hMass : N / scale i * normAmp (toEnergy c v)^2 =
      L / scale i * normAmp (toEnergy c u)^2 := by
    rw [← weakNorm_physical hv, ← weakNorm_physical hu, hev, heu]
    dsimp only [D]
    rw [newtonPhaseDilation_weakNorm, mul_pow, Real.sq_sqrt (div_pos hL hN).le]
    have hRatio : N / scale i * (L / N) = L / scale i := by field_simp
    rw [← mul_assoc, hRatio]
  have hFactor : scale i / L = (L / N)⁻¹ * (scale i / N) := by field_simp
  have hfu := hf hu
  have hgv := hg hv
  dsimp only at hfu hgv
  rw [heu] at hfu
  rw [hev] at hgv
  change f p = (L / N)⁻¹ * g (D p)
  rw [hfu, hgv]
  simp only [newtonGramTerm, newtonGramValue, hMass, mul_pow]
  by_cases hZero : movingOrderedWaitTaylorMassProfile c a
      (L / scale i * normAmp (toEnergy c u)^2) = 0
  · simp only [hZero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  have hActU := broad_trial_activation d A.profiles ha hL i hu (hY hu heu hp) hZero
  have hActV := broad_trial_activation d A.profiles ha hN i hv (hY hv hev hDp)
    (by rwa [hMass])
  dsimp only at hActU hActV
  rw [← broad_trial_soft_dilation c A.profiles _ hL hr hu] at hActU
  rw [← broad_trial_soft_dilation c A.profiles _ hN hr hv, hShell] at hActV
  have hAct := hActV.trans hActU.symm
  have hOrder (q : ℝ) :
      newtonOrderedCenter c A.profiles (d.windows.stage (scale i)) q (scale i)
        (trialOrderedHeight (b (d.windows.stage (scale i)))) v N =
      newtonOrderedCenter c A.profiles (d.windows.stage (scale i)) q (scale i)
        (trialOrderedHeight (b (d.windows.stage (scale i)))) u L := by
    rw [← broad_trial_ordered_scale c A.profiles _ q _ hN hr hv, hShell,
      broad_trial_ordered_scale c A.profiles _ q _ hL hr hu]
  simp only [hAct, newtonGramSoftValue, hOrder, hPhysicalShell, hFactor, mul_assoc]

end QG.Scalar.Dynamics.Einstein
