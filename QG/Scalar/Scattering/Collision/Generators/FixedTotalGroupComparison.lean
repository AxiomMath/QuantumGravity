import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit

/-! Perturbations of the strong full-fibre limit through its actual finite
occupation compressions. -/

noncomputable section
open Filter NormedSpace Set
open scoped Topology NNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert}

/-- Signed-time perturbation estimate for a possibly unbounded base group. -/
theorem norm_perturbedFibreOrbit_sub_le (G : BoundedInteraction.Group H) {B : Op H}
    (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    ‖G.orbit B t v - G.U t v‖ ≤ |t| * ‖B‖ * ‖v‖ := by
  rw [G.orbit_duhamel, add_sub_cancel_left]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := ‖B‖ * ‖v‖)
    (f := fun s => G.U (t-s) (Complex.I • B (G.orbit B s v))) (fun s _ => by
      rw [(G.U (t-s)).norm_map, norm_smul, Complex.norm_I, one_mul, ← G.orbit_norm hB s v]
      exact B.le_opNorm _)
  simpa only [sub_zero, mul_assoc, mul_comm (‖B‖ * ‖v‖)] using h

/-- A common finite-count perturbation bound passes to the strong limits
of both unitary groups, without truncating the middle Hilbert space. -/
theorem norm_fullFibreGroup_sub_le_of_compressions {ι : Type*} {l : Filter ι} [NeBot l]
    (A B : ι → Op H) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (G G' : BoundedInteraction.Group H) {C : ℝ} (hC : ∀ᶠ j in l, ‖B j‖ ≤ C) (t : ℝ) (v : H.E)
    (hA_lim : Tendsto (fun j => exp (t • (Complex.I • A j)) v) l (𝓝 (G.U t v)))
    (hB_lim : Tendsto (fun j => exp (t • (Complex.I • (A j + B j))) v) l (𝓝 (G'.U t v))) :
    ‖G'.U t v - G.U t v‖ ≤ |t| * C * ‖v‖ := by
  apply le_of_tendsto (hB_lim.sub hA_lim).norm
  filter_upwards [hC] with j hj
  let G₀ := BoundedInteraction.Group.exponentialGroup (A j) (hA j)
  have hb := norm_perturbedFibreOrbit_sub_le G₀ (hB j) t v
  rw [BoundedInteraction.Group.orbit_exponentialGroup (A j) (B j) (hA j) (hB j)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (abs_nonneg _)) (norm_nonneg _))

/-- Cutoffs of the diagonal and one-step blocks plus a bounded higher-block
contribution converge strongly to the full fibre group. -/
theorem fullFibreCompression_exp_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (A B : ι → Op H) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (G : BoundedInteraction.Group H) (B₀ : Op H) (hB₀ : IsSelfAdjoint B₀)
    {C : ℝ≥0} (hbound : ∀ j, ‖B j‖₊ ≤ C)
    (ha : ∀ t v, Tendsto (fun j => exp (t • (Complex.I • A j)) v) l (𝓝 (G.U t v)))
    (hb : ∀ v, Tendsto (fun j => B j v) l (𝓝 (B₀ v))) (t : ℝ) (v : H.E) :
    Tendsto (fun j => exp (t • (Complex.I • (A j + B j))) v) l
      (𝓝 ((G.perturb B₀ hB₀).U t v)) := by
  let GN (j : ι) := BoundedInteraction.Group.exponentialGroup (A j) (hA j)
  have hGN (s : ℝ) (w : H.E) : Tendsto (fun j => (GN j).U s w) l (𝓝 (G.U s w)) := ha s w
  have hlim := BoundedInteraction.Group.orbit_tendsto GN G B B₀ (C := C) hbound hGN hb t v
  exact hlim.congr (fun j => BoundedInteraction.Group.orbit_exponentialGroup (A j) (B j) (hA j) (hB j) t v)

end QG.Scalar.Scattering
