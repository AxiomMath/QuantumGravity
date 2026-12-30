import QG.Scalar.Scattering.LateTime.Angles.LateAngularWeight
import QG.Scalar.Scattering.Products.FieldBlockTransport

/-! A moving shape chart with an outgoing phase label. The relative
frequency estimate is needed only where a kernel entry contributes.
The chart budget does not depend on the angular aperture. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {m l n : ℕ} {δ ε e J α : ℝ}
    {π : SignedPhasePartition (2+m+n)} {σ : SignedPhasePartition (2+l+n)}
    {K : KernelRS (2+m) (2+l)}

def LateAngularMatch (c : Constants) (K : KernelRS (2+m) (2+l))
    (π : SignedPhasePartition (2+m+n)) (σ : SignedPhasePartition (2+l+n))
    (ε α : ℝ) (p : Shell (2+l) → Shell (2+m)) (q : Shell (2+l)) : Prop :=
  ∀ z : Shell n × Shell (2+l), c.hbar • z.2 = q → ‖z.1‖ ≤ 1 →
    LateGroupRegular ε (lateGroupLabel (lateAngularInput c p z)) →
    ∀ i j, K (p q) q i j ≠ 0 →
      ∀ᶠ y in 𝓝 z, total (p (c.hbar • y.2)) = total (c.hbar • y.2) →
        |lateAngularChange c π σ p z - lateAngularChange c π σ p y| ≤ α*‖z-y‖

def LateAngularChart (c : Constants) (K : KernelRS (2+m) (2+l))
    (π : SignedPhasePartition (2+m+n)) (σ : SignedPhasePartition (2+l+n))
    (ε α δ e J : ℝ) : Prop :=
  ∀ q : Shell (2+l), LateLabRegion δ e q →
    ∃ V ∈ 𝓝 q, ∃ p : Shell (2+m) → Shell (2+l) → Shell (2+m),
      (∀ z, Measurable (fun u => p u z)) ∧
      (∀ z ∈ V, LateLabRegion δ e z → LateLabMeasure (fun u => p u z) (total z)) ∧
      ∃ g : Shell (2+m) → ℝ, Integrable g (occupationRestMeasure m) ∧
        (∫ u, g u ∂occupationRestMeasure m) ≤ J ∧
        ∀ᵐ u ∂occupationRestMeasure m, 0 ≤ g u ∧
          ∀ z ∈ V, LateLabRegion δ e z → LateLabTrack K δ J (g u) (p u) z ∧
            LateAngularMatch c K π σ ε α (p u) z

private theorem late_angular_frequency {r : ℕ} {π : SignedPhasePartition r}
    (c : Constants) (hp : FieldMany π) (k : Shell r) :
    signedPhaseEnergy c π k = c.hbar * lateGroupFrequency π k := by
  obtain ⟨_,hg,_⟩ := hp
  rw [signedPhaseEnergy,lateGroupFrequency,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hg.2.1 a ha,← Finset.smul_sum,norm_smul,Real.norm_of_nonneg c.quantum.le]
  simp only [lateGroupVector,Bool.false_eq_true,↓reduceIte,one_mul]

/-- One active group or only active singletons. Both transport through
the conserving row with identically zero additional frequency. -/
theorem LateLabChart.transport (h : LateLabChart K δ e J) (hπ : FieldMany π)
    (hσ : FieldMany σ)
    (he : ∀ (u : Shell (2+m)) (v : Shell (2+l)) (w : Shell n), total u = total v →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
        signedPhaseEnergy c σ (Fin.append (c.hbar⁻¹ • v) w)) :
    LateAngularChart c K π σ ε 0 δ e J := by
  intro q hq
  obtain ⟨V,hV,p,hp,hm,g,hg,hJ,htrack⟩ := h q hq
  refine ⟨V,hV,p,hp,hm,g,hg,hJ,?_⟩
  filter_upwards [htrack] with u hu
  refine ⟨hu.1,fun v hv hr => ⟨hu.2 v hv hr,?_⟩⟩
  have hz (z : Shell n × Shell (2+l))
      (ht : total (p u (c.hbar • z.2)) = total (c.hbar • z.2)) :
      lateAngularChange c π σ (p u) z = 0 := by
    have h₀ := he _ _ z.1 ht
    rw [inv_smul_smul₀ c.quantum.ne',late_angular_frequency c hπ,
      late_angular_frequency c hσ] at h₀
    exact sub_eq_zero.mpr (mul_left_cancel₀ c.quantum.ne' h₀)
  intro z hq' _ _ i j _
  filter_upwards with y hy
  rw [hz z (by rw [hq']; exact (hu.2 v hv hr).1),hz y hy,sub_zero,abs_zero,zero_mul]

end QG.Scalar.Scattering
