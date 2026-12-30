import QG.Scalar.Scattering.SoftLimits.Packets.HardTest
import QG.Scalar.Scattering.Collision.Angular.Domination

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Each fixed-spin tree entry is continuous on the regular shell pairs. -/
theorem treeEntry_continuousOn {r s : ℕ} (c : Constants) (i : Spins r) (j : Spins s) :
    ContinuousOn (fun z : Shell r × Shell s => treeEntry c z.1 z.2 i j)
      (treeRegular r s) :=
  fun z hz => (smooth_treeEntry c i j z hz.1.1 hz.2.1.1 hz.2.2).continuousAt.continuousWithinAt

/-- Dominated shell marginals give integrability of the ordered contraction
of supported square-integrable packets on a hard pair. -/
theorem hard_contraction_integrable {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (c : Constants) {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v)
    (hp : ∀ᵐ z ∂μ, z.1 ∉ P → u z.1 = 0) (hq : ∀ᵐ z ∂μ, z.2 ∉ Q → v z.2 = 0)
    {C D : ℝ}
    (hL : (μ.restrict (P ×ˢ Q)).map Prod.fst ≤ ENNReal.ofReal C • volume)
    (hR : (μ.restrict (P ×ˢ Q)).map Prod.snd ≤ ENNReal.ofReal D • volume) :
    Integrable (contraction (treeEntry c) u v) μ := by
  have hP := h.1
  have hQ := h.2.1
  let S := P ×ˢ Q
  let ρ := μ.restrict S
  let K := S ∩ mismatch ⁻¹' {0}
  have hS : IsCompact S := hP.prod hQ
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hK : IsCompact K := hS.inter_right (isClosed_singleton.preimage continuous_mismatch)
  have hKU : K ⊆ treeRegular r s := hard_subset_treeRegular h
  have haeK : ∀ᵐ z ∂ρ, z ∈ K := by
    filter_upwards [ae_restrict_mem (μ := μ) hSm, ae_restrict_of_ae (s := S) hμ.1] with z hz hcons
    exact ⟨hz, sub_eq_zero.mpr hcons.2.2⟩
  have hρ : ρ.restrict K = ρ := Measure.restrict_eq_self_of_ae_mem haeK
  have hInt : Integrable (contraction (treeEntry c) u v) ρ := by
    unfold contraction
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    let m := fun z : Shell r × Shell s => treeEntry c z.1 z.2 i j
    have hmc : ContinuousOn m K := (treeEntry_continuousOn c i j).mono hKU
    have hmm : AEStronglyMeasurable m ρ := hρ ▸ hmc.aestronglyMeasurable hK.isClosed.measurableSet
    obtain ⟨B, hB⟩ := hK.bddAbove_image hmc.norm
    have hbound : ∀ᵐ z ∂ρ, ‖m z‖ ≤ B := haeK.mono fun z hz => hB ⟨z, hz, rfl⟩
    have hU : MemLp (fun z : Shell r × Shell s => u z.1 i) 2 ρ :=
      projection_memLp ρ volume measurable_fst hL (hu.1.1 i)
    have hV : MemLp (fun z : Shell r × Shell s => v z.2 j) 2 ρ :=
      projection_memLp ρ volume measurable_snd hR (hv.1.1 j)
    have huv : Integrable (fun z => conj (v z.2 j) * u z.1 i) ρ :=
      hV.star.integrable_mul hU
    refine (huv.bdd_mul hmm hbound).congr (Eventually.of_forall fun z => ?_)
    change m z * (conj (v z.2 j) * u z.1 i) = conj (v z.2 j) * m z * u z.1 i
    ac_rfl
  refine ((integrable_indicator_iff hSm).mpr hInt).congr ?_
  filter_upwards [hp, hq] with z hzp hzq
  by_cases hz : z ∈ S
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    by_cases hzP : z.1 ∈ P
    · have hzQ : z.2 ∉ Q := fun hq => hz ⟨hzP, hq⟩
      simp [contraction, hzq hzQ]
    · simp [contraction, hzp hzP]

end QG.Scalar.Scattering
