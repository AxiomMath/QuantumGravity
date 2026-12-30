import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPairTurns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquare

/-! Exact fixation of the installed pair on small-square columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein Recognition Witness Canonical
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Both colour maps fix the column below the common and subtraction square floors. -/
theorem broad_pair_floor {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    (hFirst : 1 ≤ S.design.windows.stage (r first)) :
    ∀ᶠ l : ℝ in atTop, ∀ v : completedHilbert.E, boundedEnergy (base c) (c.mass*l^3) v →
      QG.Scalar.Integration.SquareCap (base c) (Real.sqrt (1/(1+(S.design.windows.stage (l^5) : ℝ)))) v →
      (Q.U₀.map.symm.trans Q.Ug.map) v = v := by
  let W := S.design.windows
  have hB : 0 < c.mass * r visible / 2 := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with l hl v hv hSquare
  have hSupport := outerSquare_supported W hv hSquare
  have hCommon (j : ℕ) (_ : visible ≤ j) (n : ℕ) (k : Shell n) (hk : OuterSquareShell c W l n k) :
      ¬ outerVisibleCarrier c visible j (fun j => W.stage (r j)) k :=
    outerSquare_common_miss W hl visible j hk
  have hSub (j : ℕ) (hj : first ≤ j) (n : ℕ) (k : Shell n) (hk : OuterSquareShell c W l n k)
      (hWindow : r j/4 ≤ Body.energy c k) :
      ¬ outerSubtractionEligible c visible (r j) ((W.stage (r j) : ℝ)^(-(3/4) : ℝ)) k := by
    have hStage := hFirst.trans (W.increasing (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj))
    exact fun h => (outerSquare_small_miss W hl hStage hk hWindow).not_gt h.2.1
  have hLocal := (outerSquare_ordered_fixed Q.localRows.ordered hB hSupport hCommon hSub).2
  have hGlobal := (outerSquare_ordered_fixed Q.globalRows.ordered hB hSupport hCommon hSub).1
  exact (congrArg (fun z : completedHilbert.E => Q.Ug.map z) hLocal).trans hGlobal

end QG.Scalar.Dynamics.Radiation
