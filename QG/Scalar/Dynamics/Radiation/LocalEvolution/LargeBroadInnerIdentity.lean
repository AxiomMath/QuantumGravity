import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalUnique

/-! The unmasked zero-ray flow is the registered inner colour flow. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The raw unmasked zero-ray rows and the registered local rows determine
the same Stone flow on each colour. -/
theorem broad_inner_flow {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ}
    {W₀ : Windows} {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) (G : BroadRawGroup Y false b 0) :
    (F b).flow = G.flow := by
  refine broad_local_unique (F b) G.stone ?_
  intro n v hv
  have hStep := G.step n v hv
  have hLimit : Tendsto (fun k => Y.A false b k 0 v) atTop (𝓝 (Y.A false b n 0 v)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk => ?_)
    exact graphUnique hStep (G.step k v (finiteCount_mono hk hv))
  have hEq := graphUnique (broad_inner_zero Y hF b v _ hLimit) ((F b).step n v hv).1
  exact hEq ▸ hStep

end QG.Scalar.Dynamics.Radiation
