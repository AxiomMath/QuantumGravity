import QG.Scalar.Scattering.Transport.FieldRadialAnalytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Nonvanishing of the homogeneous energy combinations in tree phases. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private fieldRadial_analytic_norm from QG.Scalar.Scattering.Transport.FieldRadialAnalytic

/-- A nontrivial weighted sum of the norms of surjective momentum
maps is nonzero almost everywhere on the Cartesian shell. -/
theorem fastTree_energy_ae {ι : Type} [Fintype ι] {n : ℕ}
    (Q : ι → Shell n →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i)) (w : ι → ℝ)
    (h : ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0) :
    ∀ᵐ k ∂volume, (∑ i, w i * ‖Q i k‖) ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := h
  let F (k : Shell n) := ∑ i, w i * ‖Q i k‖
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Q i).continuous_of_finiteDimensional.norm
  have hScale (a : ℝ) (k : Shell n) : F (a • k) = |a| * F k := by
    simp only [F, map_smul, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hNonzero (k : Shell n) : ∃ t : ℝ, F (k + t • v) ≠ 0 := by
    have hPath : Continuous (fun δ : ℝ => F (v + δ • k)) :=
      hF.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hValue : F (v + (0 : ℝ) • k) ≠ 0 := by simpa only [zero_smul, add_zero] using hv
    have hNear : ∀ᶠ δ : ℝ in 𝓝[>] 0, F (v+δ • k) ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds (hPath.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hValue))
    have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδNZ⟩ := (hPos.and hNear).exists
    have hRescale : δ⁻¹ • (v + δ • k) = k + δ⁻¹ • v := by
      rw [smul_add, inv_smul_smul₀ hδ.ne', add_comm]
    refine ⟨δ⁻¹, ?_⟩
    rw [← hRescale, hScale]
    exact mul_ne_zero (abs_ne_zero.mpr (inv_ne_zero hδ.ne')) hδNZ
  have hOff (i : ι) : ∀ᵐ k : Shell n ∂volume,
      Q i k ∉ Submodule.span ℝ ({Q i v} : Set Space3) := by
    let L := Submodule.span ℝ ({Q i v} : Set Space3)
    have hL : L ≠ ⊤ := by
      have hdim : Module.finrank ℝ L ≤ 1 := by
        simpa [L] using finrank_span_le_card (R := ℝ) ({Q i v} : Set Space3)
      intro he
      rw [he, finrank_top, finrank_euclideanSpace_fin] at hdim
      omega
    let K := L.comap (Q i)
    have hK : K ≠ ⊤ := by
      intro he
      apply hL
      refine Submodule.eq_top_iff'.mpr fun y => ?_
      obtain ⟨k, rfl⟩ := hs i y
      exact show k ∈ K from he.symm ▸ Submodule.mem_top
    rw [ae_iff]
    simp only [not_not]
    change volume (K : Set (Shell n)) = 0
    exact Measure.addHaar_submodule volume K hK
  have hae : ae (volume : Measure ℝ) ≤ codiscrete ℝ := by
    simpa only [Measure.restrict_univ, Filter.codiscrete] using
      (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
  have hLine : ∀ᵐ k : Shell n ∂volume, ∀ᵐ t : ℝ ∂volume, F (k + t • v) ≠ 0 := by
    filter_upwards [ae_all_iff.mpr hOff] with k hk
    have hAnalytic : AnalyticOnNhd ℝ (fun t : ℝ => F (k + t • v)) univ := by
      intro t _
      change AnalyticAt ℝ (fun s : ℝ => ∑ i, w i * ‖Q i (k + s • v)‖) t
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hNe : Q i k + t • Q i v ≠ 0 := by
        intro hz
        apply hk i
        have he : Q i k = (-t) • Q i v := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hz
        rw [he]
        exact (Submodule.span ℝ ({Q i v} : Set Space3)).smul_mem _
          (Submodule.subset_span (mem_singleton _))
      have hAffine : AnalyticAt ℝ (fun s : ℝ => Q i k + s • Q i v) t :=
        analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
      simp only [map_add, map_smul]
      exact analyticAt_const.fun_mul (fieldRadial_analytic_norm hAffine hNe)
    obtain ⟨t, ht⟩ := hNonzero k
    exact hae (hAnalytic.preimage_zero_mem_codiscrete ht)
  have hMeas : MeasurableSet {z : Shell n × ℝ | F (z.1 + z.2 • v) ≠ 0} :=
    (measurableSet_eq_fun (hF.measurable.comp (by fun_prop)) measurable_const).compl
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm hMeas).mp hLine).exists
  have hShift := measurePreserving_add_right (volume : Measure (Shell n)) (-(t • v))
  filter_upwards [hShift.quasiMeasurePreserving.ae ht] with k hk
  change F ((k + -(t • v)) + t • v) ≠ 0 at hk
  simpa only [add_assoc, neg_add_cancel, add_zero] using hk

end QG.Scalar.Scattering
