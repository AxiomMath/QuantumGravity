import QG.Scalar.Integration.SlowRows.RegisteredSlowCreationSlice
import QG.Scalar.Integration.SlowRows.RegisteredSlowShellPlane
import QG.Scalar.Integration.SlowRows.RegisteredSlowSignedKernel

/-! The literal corrected creation operator of `sp:I:qu:occupied`. The cap applies after
the insertion to both ends of the annular row. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich
open private slow_cube_scale_pos slow_cube_width_pos from QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The same cosine coefficients resolve the laboratory creation plane
and multiply the translated, occupied three-creator integrals. The
sharp rows determine the generator on all finite-count inputs. -/
def SlowCreation {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (k : ℕ) (K : Op completedHilbert) : Prop :=
  let E := wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)
  let P (m : ℕ) := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P {(m : ℝ)}
  ∃ I : Finset (WickVertexShellCell N),
    (∀ v ∈ I, ∃ x ∈ v.region, x ∈ E) ∧
    (∀ᵐ p ∂(volume : Measure Space3), p ∈ E → ∃! v, v ∈ I ∧ p ∈ v.region) ∧
    (∀ᵐ p : Space3 × Space3 ∂volume, ∀ a,
      slowPlaneSymbol C c cut k I (planeTriple p) a = cubicLabCreation c cut k (planeTriple p) a) ∧
    ∃ T : ℕ → Op completedHilbert, K = slowSigned (slowRaise k 3 T) ∧
      ∀ M, P (M+3) * T M * P M = T M ∧ ∀ d u v,
        let F := slowShellTerm C c cut (I := I) k M u (particleCut completedSectors d v)
        (∀ t, Summable fun n => ‖F t n‖) ∧
        ⟪u, T M (particleCut completedSectors d v)⟫_ℂ = ∑ t, ∑' n, F t n

/-- Uniform in the shell, input count and spectator state. The signed
projection acts on the sum of the raising row and its whole adjoint. -/
theorem slow_creation_kernel {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {k : ℕ}, cut.first ≤ k → 2 ≤ r k →
      ∃ K : Op completedHilbert, SlowCreation C c cut k K ∧
        SlowKernel c (slowCubeLo c) (slowCubeHi c) A 7 k K := by
  obtain ⟨D, hD, decay⟩ := slow_shell_decay C c cut
  obtain ⟨B, hB, price⟩ := slow_cube_scaled_price N 3 hD
  refine ⟨2 * B, by positivity, ?_⟩
  intro k hStart hk
  obtain ⟨I, hI, hCover⟩ :=
    wickVertexShellCover C.positive (slow_cube_scale_pos k) (slow_cube_width_pos k)
  obtain ⟨hF, hZ, hMass⟩ := decay hk I hI
  have hPlane := slow_shell_plane C c cut hStart hCover hF
  choose T hT using slow_creation_slice C c cut hk hI hZ
  refine ⟨slowSigned (slowRaise k 3 T),
    ⟨I, hI, hCover, hPlane, T, rfl, fun m => ⟨(hT m).2.1, (hT m).2.2.2⟩⟩,
    slow_signed_kernel c (slowCubeLo c) (slowCubeHi c) k 7 T hB
      (fun m => (hT m).1) (fun m => (hT m).2.1) ?_⟩
  intro m
  have hPrice : 0 ≤ 3 * slowCubePrice N k m :=
    mul_nonneg (by norm_num) (slowCubePrice_nonneg N k m)
  exact (hT m).2.2.1.trans ((mul_le_mul_of_nonneg_right hMass hPrice).trans (price k m))

end QG.Scalar.Integration.RegisteredSplitting
