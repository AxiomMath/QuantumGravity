import QG.Scalar.Scattering.Clustering.FastConversionAdjoint
import QG.Scalar.Scattering.Clustering.FastConversionKernel
import QG.Scalar.Scattering.Clustering.FastConversionSeries

/-! Volume II · Conversion vertex. Strong and adjoint limits on the full pair conversion,
with any fixed number of spectators and arbitrary fast dates. -/

noncomputable section
open Filter ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass

private theorem conversion_adjoint_series {c : Constants} (x : Realized c) (X : ℕ → ℝ → Op x.H) (Y : ℕ → Op x.H)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k a, ‖X k a‖ ≤ C * ActiveBands.dyad k)
    (hY : ∀ k, ‖Y k‖ ≤ C * ActiveBands.dyad k)
    (hK : ∀ k, Tendsto (X k) (𝓝[>] 0) (𝓝 (X k 0))) (out : Bool) (σ : ℂ)
    (hlim : ∀ k u, Tendsto (fun t => delayFreeConjugate x (X k 0).adjoint t u)
      (times out) (𝓝 (conj σ • (Y k).adjoint u))) {a t : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (ht : Tendsto t atTop (times out)) :
    ∀ u, Tendsto (fun n => delayFreeConjugate x (∑' k, X k (a n)).adjoint (t n) u) atTop
      (𝓝 (conj σ • (∑' k, Y k).adjoint u)) := by
  let A : Op x.H →L⋆[ℂ] Op x.H := ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hs {R : ℕ → Op x.H} (hR : Summable R) :
      (∑' k, (R k).adjoint) = (∑' k, R k).adjoint :=
    (A.hasSum hR.hasSum).tsum_eq
  have hba (k : ℕ) (r : ℝ) : ‖(X k r).adjoint‖ ≤ C * ActiveBands.dyad k :=
    (ContinuousLinearMap.adjoint.norm_map (X k r)).trans_le (hb k r)
  have hYa (k : ℕ) : ‖(Y k).adjoint‖ ≤ C * ActiveBands.dyad k :=
    (ContinuousLinearMap.adjoint.norm_map (Y k)).trans_le (hY k)
  have hKa (k : ℕ) : Tendsto (fun r => (X k r).adjoint) (𝓝[>] 0) (𝓝 (X k 0).adjoint) :=
    (A.continuous.tendsto (X k 0)).comp (hK k)
  intro u
  have h := fastConversion_series x (fun k r => (X k r).adjoint) (fun k => (Y k).adjoint)
    hC hba hYa hKa out (conj σ) hlim ha ht u
  have hx (n : ℕ) : (∑' k, (X k (a n)).adjoint) = (∑' k, X k (a n)).adjoint :=
    hs (fastConversion_series_bound (fun k => hb k (a n))).1
  simpa only [hx, hs (fastConversion_series_bound hY).1] using h

variable {c : Constants} {x : Realized c}

/-- The divided scalar-pair to tensor-pair bands converge after summation in
both strong topologies. The energy cutoff here is on the scaled pair mass.
The two ends use exactly the same limiting entry, with opposite half signs. -/
theorem fastConversion_strong (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (D : ℝ) (n : ℕ) :
    ∃ (X : ℝ → Op x.H) (Y : Op x.H) (C : ℝ), (∀ a, ‖X a‖ ≤ C) ∧
      (∀ a u v, HasSum (fun k => RadialForms.lifted x
          (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
            (fastConversionKernel d A c D k a)) n u v) ⟪v, X a u⟫_ℂ) ∧
      (∀ u v, HasSum (fun k => RadialForms.lifted x
          (RadialForms.entry p (fastConversionKernel d A c D k 0)) n u v) ⟪v, Y u⟫_ℂ) ∧
      ∀ out : Bool, ∀ {a t : ℕ → ℝ}, Tendsto a atTop (𝓝[>] 0) →
        Tendsto t atTop (times out) →
        let σ := if out then -Complex.I / 2 else Complex.I / 2
        (∀ u, Tendsto (fun j => delayFreeConjugate x (X (a j)) (t j) u) atTop
          (𝓝 (σ • Y u))) ∧
        (∀ v, Tendsto (fun j => delayFreeConjugate x (X (a j)).adjoint (t j) v) atTop
          (𝓝 (conj σ • Y.adjoint v))) := by
  obtain ⟨B,hB,hb,hδ⟩ := fastConversion_kernel_estimates d A c D
  obtain ⟨C,hC,hop⟩ := fastConversion_operators p ϑ n
  let K := fastConversionKernel d A c D
  have hpos (k : ℕ) : 0 ≤ B * ActiveBands.dyad k :=
    mul_nonneg hB (pow_nonneg (by norm_num) _)
  choose X Y hX hY hlim hnx hny hdiff using fun (k : ℕ) (a : ℝ) =>
    hop _ (ActiveBands.width_bounds d (2*k+1)) (K k a)
      (fastConversion_measurable d A c D k a) _ (hpos k) (hb a k)
  let Z (k : ℕ) := Y k 0
  have HX (k : ℕ) (a : ℝ) : ‖X k a‖ ≤ C * B * ActiveBands.dyad k := by
    rw [mul_assoc]
    exact hnx k a
  have HZ (k : ℕ) : ‖Z k‖ ≤ C * B * ActiveBands.dyad k := by
    rw [mul_assoc]
    exact hny k 0
  have hconv (k : ℕ) : Tendsto (X k) (𝓝[>] 0) (𝓝 (X k 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he := div_pos hε (show 0 < C+1 by positivity)
    filter_upwards [hδ k _ he] with a ha
    rw [dist_eq_norm]
    exact (hdiff k a (K k 0) (fastConversion_measurable d A c D k 0)
      _ he.le ha (X k 0) (hX k 0)).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one C) he).trans_eq
          (mul_div_cancel₀ ε (by positivity)))
  have sx (a : ℝ) := fastConversion_series_bound (fun k => HX k a)
  have sz := fastConversion_series_bound HZ
  refine ⟨(fun a => ∑' k, X k a), ∑' k, Z k, 2*(C*B), fun a => (sx a).2, ?_, ?_, ?_⟩
  · intro a u v
    let entry := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
    exact (entry.hasSum (sx a).1.hasSum).congr_fun fun k => (hX k a u v).symm
  · intro u v
    let entry := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
    exact (entry.hasSum sz.1.hasSum).congr_fun fun k => (hY k 0 u v).symm
  · intro out a t ha ht σ
    refine ⟨fastConversion_series x X Z (mul_nonneg hC hB) HX HZ hconv out σ
      (fun k => hlim k 0 out) ha ht, ?_⟩
    apply conversion_adjoint_series x X Z (mul_nonneg hC hB) HX HZ hconv out σ _ ha ht
    intro k
    exact fastConversion_adjoint_limit p ϑ n _ (ActiveBands.width_bounds d (2*k+1)) (K k 0)
      (fastConversion_measurable d A c D k 0) (hpos k) (hb 0 k)
      (X k 0) (Z k) (hX k 0) (hY k 0) out

end QG.Scalar.Scattering
