import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPlateau
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! On each fixed energy window the two charge profiles eventually drop out. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert} {W : Windows} {Ec δ a : ℝ}
    {B : ℕ → ℕ → Op completedHilbert}

private theorem tail_value (c : Constants) (W : Windows) (Ec L : ℝ)
    (hδ : 0 < δ) (ha : 0 < a) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ s : ℝ in atTop, ∀ j : ℝ, 3 ≤ j → j ≤ 1 + Real.log (1+s) →
      ∀ n (k : Shell n), (freeTotal c.hbar k).1 ≤ D →
        (newtonColourGlobal c W Ec δ a L s j).value n k =
          (newtonColourExclusion c W Ec L).value n k := by
  have hm := mass_pos c
  let E := D / c.mass
  have hE : 0 ≤ E := div_nonneg hD hm.le
  filter_upwards [newtonColourCut_plateau hδ ha hE, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop E] with s hCut hs hLarge j hj hMax n k hk
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hTotal : energy c k ≤ E := div_le_div_of_nonneg_right hk hm.le
  have hSmall : energy c k ≤ s ^ 2 := hTotal.trans
    (hLarge.trans (le_self_pow₀ hs (by decide : (2 : ℕ) ≠ 0)))
  have hq := newtonColourCharge_bound c L (show 0 ≤ 1/s by positivity) n k
  have hy := newtonColourCharge_bound c L (show 0 ≤ j^32/s by positivity) n k
  have h := hCut j hj hMax _ _ hq.1
    (hq.2.trans (mul_le_mul_of_nonneg_left hTotal (by positivity)))
    (hy.2.trans (mul_le_mul_of_nonneg_left hTotal (by positivity)))
  simp only [newtonColourGlobal, ite_eq_left hSmall, h, mul_one]

/-- After the two energy cuts the full physical mask equals the carrier
exclusion for all late shells, uniformly in the particle count. -/
theorem NewtonColourProfiles.tail (hProfile : NewtonColourProfiles w W Ec δ a B)
    (hδ : 0 < δ) (ha : 0 < a) (j : ℕ) {D : ℝ} (hD : 0 ≤ D) (P : Op completedHilbert)
    (hP : ∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume,
      completedSectors.wave n (P v) k = ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) •
        completedSectors.wave n v k) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    ∀ᶠ i in atTop, B j i * Q = P * Q := by
  intro Q
  have hGrow : Tendsto (fun i : ℕ => r (w.d + i)) atTop atTop := by
    simpa only [Function.comp_def, Nat.add_comm] using
      radialDyad_tendsto.comp (tendsto_add_atTop_nat w.d)
  filter_upwards [hGrow.eventually (tail_value c W Ec (r j) hδ ha hD)] with i hi
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [hProfile j i n (Q v), hP n (Q v),
    energy_wave (x := base c) (measurableSet_Iic (a := D)) n v] with k hB hEx hE
  change completedSectors.wave n (B j i (Q v)) k = completedSectors.wave n (P (Q v)) k
  change completedSectors.wave n (Q v) k =
    if (freeTotal c.hbar k).1 ≤ D then completedSectors.wave n v k else 0 at hE
  rw [hB,hEx]
  by_cases hk : (freeTotal c.hbar k).1 ≤ D
  · rw [hi (w.J i) (w.stage i).1 (w.stage i).2 n k hk]
  · rw [hE, ite_eq_right hk, smul_zero, smul_zero]

/-- Each projected shell already contains both energy cuts. -/
theorem NewtonColourWindows.project (hU : NewtonColourWindows C R ρ w U)
    {D : ℝ} (hD : 0 ≤ D) (i : ℕ) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    let S := w.datedShell completedSectors (U D) i
    Q * S * Q = S := by
  intro Q S
  let s := (2 : ℝ) ^ (w.d+i)
  rw [mul_assoc]
  exact wickVertexDyadic_projectedWindowCompatibility C c R ρ s
    (wickVertexDyadicStageLength (w.J i)) (w.I i) completedSectors
    (w.cap i) (w.F i) (w.C₁ / s) (w.C₂ / s ^ 2) le_rfl (U D i) (U D i)
    (hU D hD i) (hU D hD i)

end QG.Scalar.Fields
