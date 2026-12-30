import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFar
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadNear
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierTail

/-! Far dated shells agree with their carrier-masked operators on the broad energy window. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

theorem broad_far_shell (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      ∀ {D : ℝ}, 0 ≤ D → ∀ i, l^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      let S := Z.window.datedShell completedSectors (Y.U D) i
      ∀ v, boundedEnergy (base c) (l^(201/200 : ℝ)) v →
        (Y.mask j i * S * Y.mask j i) v = (P * S * P) v := by
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 201/200)).eventually_ge_atTop
    (2 * Z.window.C₁)
  filter_upwards [broad_far_profile_wave Y hδ ha, eventually_ge_atTop (1 : ℝ), hGrowth]
    with l hProfile hl hGrowth
  intro j P hP hWave D _ i hs S v hv
  let E := l^(201/200 : ℝ)
  have hMaskEq (u : completedHilbert.E) (hu : boundedEnergy (base c) (2*E) u) :
      Y.mask j i u = P u := by
    apply completedSectors.ext
    intro n
    filter_upwards [hProfile hu hs n, hWave n u] with k hMask hCarrier
    exact hMask.trans hCarrier.symm
  have hInput : Y.mask j i v = P v :=
    hMaskEq v (boundedEnergy_mono (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hl) _)
      (by norm_num)) hv)
  have hPCap : boundedEnergy (base c) E (P v) :=
    (DFunLike.congr_fun (hP.energy (measurableSet_Iic (a := E))).eq.symm v).trans (congrArg P hv)
  have hShellCap := broad_dated_energy Z.window (Y.U D) i hPCap
  let s := (2 : ℝ)^(Z.window.d+i)
  have hs₁ : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hC₁ : 0 ≤ Z.window.C₁ := (mul_nonneg (by norm_num) c.quantum.le).trans Z.window.energy
  have hWidth : 2*(Z.window.C₁/s) ≤ E := calc
    _ = (2*Z.window.C₁)/s := by ring
    _ ≤ 2*Z.window.C₁ := div_le_self (by positivity) hs₁
    _ ≤ _ := hGrowth
  have hOutCap : boundedEnergy (base c) (2*E) (S (P v)) :=
    boundedEnergy_mono (show E + 2*(Z.window.C₁/s) ≤ 2*E by linarith) hShellCap
  change Y.mask j i (S (Y.mask j i v)) = P (S (P v))
  rw [hInput, hMaskEq (S (P v)) hOutCap]

theorem broad_far_shell_op (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      ∀ {D : ℝ}, 0 ≤ D → D ≤ l^(201/200 : ℝ) → ∀ i, l^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      let S := Z.window.datedShell completedSectors (Y.U D) i
      Y.mask j i * S * Y.mask j i = P * S * P := by
  filter_upwards [broad_far_shell Y hδ ha] with l hFar
  intro j P hP hWave D hD hDMax i hs S
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q : Op completedHilbert := E.P (Iic D)
  have hS : Q * S * Q = S := Y.windows.project hD i
  have hQQ : Q * Q = Q := by
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hRight : S * Q = S := by
    calc
      _ = (Q * S * Q) * Q := by rw [hS]
      _ = (Q * S) * (Q * Q) := mul_assoc _ _ _
      _ = S := by rw [hQQ, hS]
  have hStable (B : Op completedHilbert) (hB : Commute B Q) : (B * S * B) * Q = B * S * B := by
    rw [mul_assoc _ B Q, hB.eq, ← mul_assoc _ Q B, mul_assoc B S Q, hRight]
  have hAct : (Y.mask j i * S * Y.mask j i) * Q = (P * S * P) * Q := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : boundedEnergy (base c) D (Q v) := by
      change (Q * Q) v = Q v
      rw [hQQ]
    exact hFar j P hP hWave hD i hs (Q v) (boundedEnergy_mono hDMax hv)
  simpa only [hStable (Y.mask j i) ((Y.masks j i).energy measurableSet_Iic),
    hStable P (hP.energy measurableSet_Iic)] using hAct

end QG.Scalar.Dynamics.Radiation
