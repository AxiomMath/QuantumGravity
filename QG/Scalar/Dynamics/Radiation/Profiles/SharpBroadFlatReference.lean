import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFlatMask
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadUncut

/-! Rapid comparison of an unmasked near shell with its reference on the displaced column. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The dated and reference shells agree on the masked input. For a small
incident centre their difference on the full input has rapid decay. -/
theorem BroadInputs.flatReference
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {L R D : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hsmall : Tendsto (fun n => responseCoherentSquareCenter (toAmp c (y n)) * Real.sqrt (1 + (W₀.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0)) (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ i, (L n)^(98/100 : ℝ) ≤ r (Z.window.d+i) →
      r (Z.window.d+i) ≤ (L n)^(102/100 : ℝ) →
      (r (j n))^(2/3 : ℝ) ≤ r (Z.window.d+i) →
      ∀ (hD : 0 ≤ 2*(L n)^(201/200 : ℝ)),
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
        ‖Z.window.datedShell completedSectors (Y.U (2*(L n)^(201/200 : ℝ))) i u -
          broadReference cube Z.window hD i u‖ ≤ (L n)^(-p) * D n := by
  have hFlat := BroadInputs.flatMask Y hδ ha hL hy hI hsmall h (p := p+102) (by linarith)
  filter_upwards [hL.eventually_ge_atTop (2 : ℝ), h.1, hFlat,
    hj.eventually (broad_mask_uncut Y hδ ha), hL.eventually (broad_dated_wide Y),
    hL.eventually (broad_reference_wide cube Z.window)]
    with n hl₂ hInput hFlat hUncut hDated hReference
  intro i hLo hHi hKeep hD u
  let l := L n
  let S := Z.window.datedShell completedSectors (Y.U (2*l^(201/200 : ℝ))) i
  let T := broadReference cube Z.window hD i
  let M := Y.mask (j n) i
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl₂
  have hl₀ := zero_lt_one.trans_le hl₁
  have hD₀ : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  have hWide : r (Z.window.d+i) ≤ l^32 := hHi.trans (by
    rw [← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num))
  have hS : ‖S‖ ≤ l^100 := hDated hD le_rfl i hWide
  have hT : ‖T‖ ≤ l^100 := hReference hD le_rfl i hWide
  have hNear : ‖u - M u‖ ≤ l^(-(p+102)) * D n := by
    rw [norm_sub_rev]
    exact hFlat (j n) i hLo hHi
  have hSame : S (M u) = T (M u) := DFunLike.congr_fun (hUncut i hKeep hD) u
  have hDiff : S u - T u = S (u - M u) - T (u - M u) := by
    rw [map_sub S, map_sub T, hSame]
    abel
  have hPower : l^100 * l^(-(p+102)) = l^(-(p+2)) := by
    rw [← Real.rpow_natCast l 100, ← Real.rpow_add hl₀]
    congr 1
    push_cast
    ring
  change ‖S u - T u‖ ≤ l^(-p) * D n
  rw [hDiff]
  calc
    _ ≤ ‖S (u - M u)‖ + ‖T (u - M u)‖ := norm_sub_le _ _
    _ ≤ l^100 * ‖u - M u‖ + l^100 * ‖u - M u‖ :=
      add_le_add (S.le_of_opNorm_le hS _) (T.le_of_opNorm_le hT _)
    _ ≤ l^100 * (l^(-(p+102)) * D n) + l^100 * (l^(-(p+102)) * D n) :=
      add_le_add (mul_le_mul_of_nonneg_left hNear (by positivity))
        (mul_le_mul_of_nonneg_left hNear (by positivity))
    _ = 2 * (l^(-(p+2)) * D n) := by rw [← mul_assoc, hPower, two_mul]
    _ ≤ 2 * (l^(-(p+1)) * D n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl₁ (by linarith)) hD₀) (by norm_num)
    _ ≤ _ := broad_tail_absorb hl₀ hl₂ hD₀

end QG.Scalar.Dynamics.Radiation
