import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentRows
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentTest

/-! Uniformity over the entire ordered test ball in each principal value. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.RadialForms

variable {c : Constants} {x : Realized c} {Q : Set (Shell 2)}
  {u v : Sector 2} {K : KernelRS 2 2}

private theorem softMoment_dual_sum (p : Packets x) (ϑ : Cutoff)
    (hi : readable p K u v) (Y : Spins 2 → SoftMomentL2)
    (hy : ∀ j, ∀ᵐ z ∂softMomentMeasure,
      Y j z = softMomentDensity ϑ z * v (softMomentPair ϑ z) j)
    (R : Spins 2 → Spins 2 → SoftMomentL2)
    (hR : ∀ i j, ∀ᵐ z ∂softMomentMeasure,
      let P := momentumAt ϑ z.1.1 z.2
      let g := fun θ => K (boostedRestPair P θ) (softMomentPair ϑ z) i j *
        (softMomentDensity ϑ z * u (boostedRestPair P θ) i)
      Integrable g phaseTwo ∧ R i j z = ∫ θ, g θ ∂phaseTwo) :
    entry p K u v = ∑ i, ∑ j, ⟪Y j,R i j⟫_ℂ := by
  have he (i j) : Integrable (fun z => ⟪Y j z,R i j z⟫_ℂ) softMomentMeasure :=
    L2.integrable_inner (𝕜 := ℂ) (Y j) (R i j)
  rw [softMoment_entry p ϑ hi]
  simp only [L2.inner_def]
  simp_rw [← integral_finsetSum _ (fun j _ => he _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hy,ae_all_iff.mpr fun i => ae_all_iff.mpr (hR i)] with z hz hr
  let P := momentumAt ϑ z.1.1 z.2
  let g (i j : Spins 2) (θ : Angle) :=
    K (boostedRestPair P θ) (softMomentPair ϑ z) i j *
      (softMomentDensity ϑ z * u (boostedRestPair P θ) i)
  have hint (i j) : Integrable (fun θ => conj (Y j z) * g i j θ) phaseTwo :=
    (hr i j).1.const_mul _
  simp only [← hz,mul_assoc]
  change (∫ θ, ∑ i, ∑ j, conj (Y j z) * g i j θ ∂phaseTwo) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,← (hr i j).2,RCLike.inner_apply]
  exact mul_comm _ _

theorem softMoment_dual (p : Packets x) (d : Canonical.ActiveBands.Data) (l : ℕ)
    (hQ : IsCompact Q) (hf : ∀ q ∈ Q, total q ∈ futureCone) (ϑ : Cutoff)
    {u : ℕ → Sector 2} {F : ℕ → Spins 2 → SoftMomentL2}
    (hF : ∀ n, SoftMomentRep ϑ (u n) (F n)) (hdec : ∀ b, SoftMomentDecay (fun n => F n b)) :
    let K := softMomentKernel d c l Q
    ∃ D : ℕ → ℝ, Tendsto D atTop (𝓝 0) ∧ ∀ n, 0 ≤ D n ∧ ∀ v,
      Ordered (cartesian c v) → readable p K (u n) v →
      ‖entry p K (u n) v‖ ≤ D n * normSector (cartesian c v) := by
  intro K
  choose R hR hread using softMoment_rows (c := c) d l hQ hf ϑ hF hdec
  refine ⟨fun n => ∑ i, ∑ j, ‖R i j n‖,?_,fun n => ⟨by positivity,?_⟩⟩
  · simpa only [norm_zero,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => (hR i j).norm
  intro v hv hi
  choose Y hb hy using softMoment_test c ϑ hv
  rw [softMoment_dual_sum p ϑ hi Y hy (fun i j => R i j n) (fun i j => hread i j n),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)).trans_eq (mul_comm _ _))

end QG.Scalar.Scattering
