import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Completion

/-! The separable Hilbert completion determined by limiting pairings of field families. -/

noncomputable section

open Filter UniformSpace
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- The family space equipped locally with the seminorm from the limiting pairings. -/
private def FieldCompletionCore {H : Hilbert} (P : Submodule ℂ (ℝ → H.E)) := ↥P
deriving AddCommGroup, Module ℂ

/-- Complete a space of field families using their limiting inner products.
The eventual norm approximation by a countable set gives separability. -/
theorem exists_fieldCompletion {H : Hilbert}
    (P : Submodule ℂ (ℝ → H.E)) {l : Filter ℝ} [l.NeBot]
    (hlim : ∀ u v : P, ∃ z : ℂ,
      Tendsto (fun t => ⟪u.val t, v.val t⟫_ℂ) l (𝓝 z))
    (hsep : ∃ S : Set P, S.Countable ∧ ∀ u : P, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ S, ∀ᶠ t in l, ‖u.val t - v.val t‖ ≤ ε) :
    ∃ G : Hilbert, ∃ D : P →ₗ[ℂ] G.E,
      DenseRange D ∧ ∀ u : P, Tendsto (fun t => ‖u.val t‖) l (𝓝 ‖D u‖) := by
  classical
  choose pairing hpairing using hlim
  let core : PreInnerProductSpace.Core ℂ (FieldCompletionCore P) :=
    { inner := pairing
      conj_inner_symm := fun u v => by
        exact tendsto_nhds_unique_of_forall
          (Complex.continuous_conj.continuousAt.tendsto.comp (hpairing v u)) (hpairing u v)
          (fun t => inner_conj_symm (𝕜 := ℂ) ((u : P).val t) ((v : P).val t))
      re_inner_nonneg := fun u => by
        exact ge_of_tendsto'
          (Complex.continuous_re.continuousAt.tendsto.comp (hpairing u u))
          (fun _ => inner_self_nonneg (𝕜 := ℂ))
      add_left := fun u v w => by
        exact tendsto_nhds_unique_of_forall
          (hpairing (u + v) w) ((hpairing u w).add (hpairing v w))
          (fun t => inner_add_left ((u : P).val t) ((v : P).val t) ((w : P).val t))
      smul_left := fun u v c => by
        exact tendsto_nhds_unique_of_forall
          (hpairing (c • u) v) ((hpairing u v).const_mul (conj c))
          (fun t => inner_smul_left ((u : P).val t) ((v : P).val t) c) }
  let : SeminormedAddCommGroup (FieldCompletionCore P) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (FieldCompletionCore P) := InnerProductSpace.ofCore core
  have hnorm (u : FieldCompletionCore P) :
      Tendsto (fun t => ‖(u : P).val t‖) l (𝓝 ‖u‖) := by
    change Tendsto (fun t => ‖(u : P).val t‖) l (𝓝 (Real.sqrt (Complex.re (pairing u u))))
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ) (E := H.E)]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (Complex.continuous_re.continuousAt.tendsto.comp (hpairing u u))
  obtain ⟨S, hcount, happrox⟩ := hsep
  let : TopologicalSpace.SeparableSpace (FieldCompletionCore P) := by
    refine ⟨⟨(S : Set (FieldCompletionCore P)), hcount, ?_⟩⟩
    intro u
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v, hv, hbound⟩ := happrox u (ε / 2) (half_pos hε)
    let v' : FieldCompletionCore P := v
    refine ⟨v', hv, ?_⟩
    rw [dist_eq_norm]
    exact (le_of_tendsto (hnorm (u - v')) hbound).trans_lt (half_lt_self hε)
  let toCore (u : P) : FieldCompletionCore P := u
  let G : Hilbert := ⟨Completion (FieldCompletionCore P)⟩
  let D : P →ₗ[ℂ] G.E :=
    { toFun := fun u => (toCore u : Completion (FieldCompletionCore P))
      map_add' := fun u v => Completion.coe_add (toCore u) (toCore v)
      map_smul' := fun c u => Completion.coe_smul c (toCore u) }
  refine ⟨G, D, ?_, fun u => ?_⟩
  · exact Completion.denseRange_coe (α := FieldCompletionCore P)
  · change Tendsto (fun t => ‖u.val t‖) l
      (𝓝 ‖(toCore u : Completion (FieldCompletionCore P))‖)
    rw [Completion.norm_coe]
    exact hnorm (toCore u)

end QG.Scalar.Scattering
