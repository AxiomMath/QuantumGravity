import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierSum
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierTail
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle

/-! The global replacement has a number-independent price at each middle dyad. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert} {W : Windows} {Ec δ a : ℝ}
    {B : ℕ → ℕ → Op completedHilbert}

/-- The tail sum differs from the unmasked one by two carrier cuts.
Their complement has bounded count after compression, so mixed-count
symmetry pays for both sides with the same fixed finite count. -/
theorem NewtonColourWindows.global_change (hU : NewtonColourWindows C R ρ w U)
    (hProfile : NewtonColourProfiles w W Ec δ a B) (hB : ∀ j i, NewtonColourMask c (B j i))
    (hδ : 0 < δ) (ha : 0 < a) (j : ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    {A G : ℕ → Op completedHilbert}
    (hA : NewtonColourAt w U (fun _ => 1) keep A)
    (hG : NewtonColourAt w U (B j) keep G) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
    ∃ L ≥ (0 : ℝ), ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖(Q * G n * Q - Q * A n * Q) v‖ ≤ L * ‖v‖ := by
  intro Q
  let D := c.mass * (16 * r j)
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  let S := w.datedShell completedSectors (U D)
  let T (i : ℕ) := B j i * S i * B j i
  let k := ⌊(16 * r j)^3⌋₊
  obtain ⟨P,hP,hWave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W Ec (r j)) (newtonColourExclusion_isometry c W Ec (r j))
  have hEq : ∀ᶠ i in atTop, T i = P * S i * P := by
    filter_upwards [hProfile.tail hδ ha j hD P hWave] with i hi
    have hL : B j i * Q = P * Q := hi
    have hR : Q * B j i = Q * P :=
      ((hB j i).energy measurableSet_Iic).eq.symm.trans (hL.trans (hP.energy measurableSet_Iic).eq)
    have hS : Q * S i * Q = S i := hU.project hD i
    dsimp only [T]
    rw [← hS, ← mul_assoc, ← mul_assoc, hL, mul_assoc _ Q (B j i), hR]
    simp only [mul_assoc]
  obtain ⟨F,hF⟩ := newton_colour_carrier_sum c P hP S T
    (fun n => Q * A n * Q) (fun n => Q * G n * Q) keep
    (hA.identity_sum hD) (hG.window D hD) hEq
  have hPrice := newton_colour_carrier_price c D P hP k A hA.symmetric hA.step
    (newtonColourExclusion_count c W Ec (r j) P hWave)
  refine ⟨4 * ((k : ℝ)+1) + ‖F‖,by positivity,?_⟩
  intro n v hv
  let Z : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hZv : Z v = v := hv
  have he : Q * G n * Q - Q * A n * Q =
      (P * (Q * A n * Q) * P - Q * A n * Q) + F * Z := by
    rw [hF n, add_sub_right_comm]
  rw [he, add_apply, mul_apply_eq_comp F, hZv, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hPrice n v hv) (F.le_opNorm v))

end QG.Scalar.Fields
