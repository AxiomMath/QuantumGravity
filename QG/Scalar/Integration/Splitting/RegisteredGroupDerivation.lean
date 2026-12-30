import QG.Scalar.Integration.Splitting.RegisteredGroupClip
import QG.Scalar.Integration.Splitting.RegisteredGroupTangent
import QG.Scalar.Integration.Splitting.RegisteredSplittingProfile
import QG.Scalar.Scattering.Transport.FieldPhysicalColour

/-! The physical shell, including all four averages, obeys the join
rule on a large enough energy window for a finite product. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private fieldWindowFlight_shell from QG.Scalar.Scattering.DatedPackets.FieldWindowFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}

/-- The clipping ceiling includes both the input and the dual test.
The oriented action itself uses only one energy transfer. -/
theorem groupShell_product
    (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    (i : ℕ) (out : Bool) {g r : ℕ} (hg : 2 ≤ g) {d E L : ℝ} (hd : 0 ≤ d)
    (he : d ≤ E) (hn : (g : ℝ) * d ≤ E) (hl : E + (E + 2 * w.C₁) ≤ L)
    (v : Fin g → completedHilbert.E) (hv : ∀ j, v j ∈ orderedLow completedSectors r)
    (hz : ∀ j, orderedCount completedSectors 0 (v j) = 0)
    (hE : ∀ j, boundedEnergy (base c) d (v j)) :
    (fun t => w.datedShell completedSectors (U L) i
      (fieldGroup (x := base c) completedSectors r v t)) ∈
      fieldClose out (groupFamilies (base c)) := by
  let s := (2 : ℝ) ^ (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let A := w.datedShell completedSectors (U L) i
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hL : 0 ≤ L := by linarith
  have hs : 0 < s := pow_pos (by norm_num) _
  have hℓ : 1 ≤ ℓ := (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num))
    (w.stage i).1 (w.stage i).2).1
  have hJoin : FieldJoinRule (base c) completedSectors L A :=
    FieldJoinRule.projectedShell (x := base c) (S := completedSectors) rfl
      (fieldJoinRule_window (x := base c) completedSectors rfl C (ramp c)
        (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hs hℓ hL (w.I i) (w.meets i) (w.cap i) (w.F i)
        (w.bounded i) (w.cutoff i) (U L i) (hU L hL i))
      (w.C₁ / s) (w.C₂ / s ^ 2)
  have hCount := fieldWindowCount_shell C c (ramp c) (profile c) s ℓ (w.I i)
    completedSectors (w.cap i) (w.F i) L (w.C₁ / s) (w.C₂ / s ^ 2) (U L i) (hU L hL i)
  have hFlight := fieldWindowFlight_shell (x := base c) completedSectors rfl C (ramp c)
    (profile c) s ℓ (w.I i) (w.cap i) (w.F i) L (w.C₁ / s) (w.C₂ / s ^ 2)
    (U L i) (hU L hL i)
  have hDeriv : FieldDerivation (x := base c) completedSectors g d A :=
    hJoin.derivation (n := g) (E := E) (L := E + 2 * w.C₁) rfl (by linarith) hl
      (fun u hu => groupShell_step w (U L) i (v := u) (d := E) hu)
      hCount.1 hCount.2.2 hFlight hd he hn
  exact fieldGroup_derivation_fieldClose (x := base c) (A := A) (v := v) completedSectors
    rfl hg hv hz hE hDeriv hCount.1 hCount.2.1 out

end QG.Scalar.Integration.RegisteredSplitting
