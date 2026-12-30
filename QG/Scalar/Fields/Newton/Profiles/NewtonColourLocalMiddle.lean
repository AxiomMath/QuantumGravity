import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily
import QG.Scalar.Fields.Newton.Profiles.NewtonColourMiddleSum
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLateDiagonal
import QG.Scalar.Integration.LocalTests.RegisteredRawColours

/-! Exact bounded middle difference of the local field and its common colour. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert}

/-- The hidden and unmasked local fields have the same literal
count-cut summands, with different lower shell tests. -/
theorem NewtonColourAt.identity_sum {keep : ℕ → Prop} [DecidablePred keep]
    {A : ℕ → Op completedHilbert} (h : NewtonColourAt w U (fun _ => 1) keep A)
    {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    HasSum (fun i => if keep i then w.datedShell completedSectors (U D) i * P else 0)
      (Q * A n * Q) := by
  simpa only [NewtonColourWindowSum, one_mul, mul_one] using h.window D hD n

/-- The twelve visible tests see every sufficiently late retained shell
in exactly the same way. The surviving finite difference works at all
input counts, for the unmodified selected splitting windows. -/
theorem NewtonColourWindows.local_middle (hU : NewtonColourWindows C R ρ w U)
    (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (hFirst : visible + 7 ≤ j)
    (hSelect : ∀ v : completedHilbert.E,
      let z := middle c visible stage j v
      ∑ t ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible t stage z = z)
    (b : Bool) (K A : ℕ → ℕ → Op completedHilbert)
    (hK : ∀ t ≥ visible, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b t)
      (fun n => K n t))
    (hA : NewtonColourAt w U (fun _ => 1) (newtonRawKeep w.d b j) (fun n => A n j)) :
    ∃ X : Op completedHilbert, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      middleRow c visible stage K A j n v = X v := by
  let D := c.mass * (16 * r j)
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  let S := w.datedShell completedSectors (U D)
  refine newton_colour_middle_sum c visible stage j S K A (newtonHiddenKeep w.d b)
    (newtonRawKeep w.d b j) (hA.identity_sum hD) ?_ ?_
  · intro t ht
    have := (Finset.mem_Icc.mp ht).1
    exact (hK t (by omega)).identity_sum hD
  · have hGrow : Tendsto (fun i : ℕ => r (w.d + i)) atTop atTop := by
      simpa only [Function.comp_def, Nat.add_comm] using
        radialDyad_tendsto.comp (tendsto_add_atTop_nat w.d)
    filter_upwards [hU.late_diagonal visible stage j hFirst hSelect hD,
      hGrow.eventually_gt_atTop (r (j+4) ^ 16),
      hGrow.eventually_ge_atTop (r j ^ (2/3 : ℝ))] with i hDiag hHidden hRaw
    refine ⟨?_, hDiag⟩
    intro t ht
    have h : r t ^ 16 < r (w.d+i) :=
      lt_of_le_of_lt (pow_le_pow_left₀ (radialDyad_pos t).le
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp ht).2) 16) hHidden
    exact ⟨fun h' => ⟨h'.1,hRaw⟩, fun h' => ⟨h'.1,h⟩⟩

end QG.Scalar.Fields
