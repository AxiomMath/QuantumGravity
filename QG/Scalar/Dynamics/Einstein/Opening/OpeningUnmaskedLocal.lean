import QG.Scalar.Dynamics.Einstein.Opening.OpeningUnmaskedRow
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero

/-! The zero-dyad unmasked sum on the graph of the registered local generator. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private opening_unmasked_number_cut from QG.Scalar.Dynamics.Einstein.Opening.OpeningUnmaskedRow
open private broad_raw_count_input from QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawStone

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The registered local generator on the actual displaced joint column is
approximated by the retained zero-dyad unmasked sum. -/
theorem opening_local_graph {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) {L : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v) {k : ℕ} (hk : 10 ≤ k) :
    ∀ᶠ n in atTop, ∀ b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b 0 i ∧ r (Z.window.d+i) ≤ (L n^k)^32) ∧
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ x : completedHilbert.E, Graph (F b).generator.operator u x ∧
        ‖x - broadNewtonSum Y (2*(L n)^(201/200 : ℝ)) 0 false I u‖ ≤ (L n^k)⁻¹ := by
  filter_upwards [opening_unmasked_row Y hL hy hv hk, broad_joint_frame_count c hL hv hy]
    with n row count
  intro b
  obtain ⟨I, hI, estimate⟩ := row 0 b
  refine ⟨I, hI, ?_⟩
  intro u
  obtain ⟨z, hz, _⟩ := count
  let G := broadRawGroup Y false b 0
  obtain ⟨x, hx, hTail⟩ := opening_unmasked_number_cut G hz
  have hLimit : Tendsto (fun m => Y.A false b m 0 u) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hInv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hRate : Tendsto (fun m : ℕ => 8 * (m : ℝ)⁻¹ * ‖z‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hInv.const_mul (8 : ℝ)).mul_const ‖z‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRate
    filter_upwards [eventually_ge_atTop 3] with m hm
    rw [norm_sub_rev, ← broad_raw_count_input (Y.unmasked b 0) m u]
    exact hTail m hm
  exact ⟨x, broad_inner_zero Y hF b u x hLimit, estimate G x hx⟩

end QG.Scalar.Dynamics.Einstein
