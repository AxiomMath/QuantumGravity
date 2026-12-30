import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCauchyWords

/-! Conservation on the original signed slab from its sharp Newton entrance. -/

noncomputable section
open Matrix Set QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge QG.Canonical.Lab

/-- The ADM four-vector is constant on the original signed closed slab.
The entrance is the physical first jet and its ordered derivatives,
with the usual asymptotic weight on each coordinate order. -/
theorem exists_carrierEndCharge_of_sharp_entrance (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ 5 (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ 5 F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ} {P : Four}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ x j (L : List Index), L.length ≤ 4 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      EndCharge c F τ P → ∀ t ∈ Icc a b, EndCharge c F t P := by
  obtain ⟨ε₀,hε₀,hSharp⟩ := exists_carrierExterior_sharp_jets c a b
  obtain ⟨ε₁,hε₁,hTransport⟩ := exists_carrierEndCharge_of_wave c
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ P hB hC hτ hRaw hInitial hCharge
  obtain ⟨A,hA,hJets⟩ := hSharp hI hClosed hg hφ hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le (min_le_left ..)) hB hC hτ hRaw hInitial
  let O := I ×ˢ (univ : Set Space3)
  have hO : IsOpen O := hI.prod isOpen_univ
  let e : Tensor ≃L[ℝ] (Index → Index → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hMetric (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) : ContDiffAt ℝ 2 F.1 (t,x) := by
    apply e.comp_contDiffAt_iff.mp
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact ((hg i j).contDiffAt (hO.mem_nhds ⟨hClosed ht,mem_univ x⟩)).of_le (by norm_num)
  have hW (x : Space3) : 0 ≤ endRateWeight x := by unfold endRateWeight; positivity
  have hW₁ (x : Space3) : endRateWeight x ≤ 1 := by
    unfold endRateWeight
    exact inv_le_one_of_one_le₀ (by simp)
  apply hTransport hτ hA (fun t ht x => (hSmall (t,x) (hClosed ht)).trans_le (min_le_right ..)) hMetric
    (fun t ht x => ((hφ.contDiffAt (hO.mem_nhds ⟨hClosed ht,mem_univ x⟩)).of_le (by norm_num)))
    (fun t ht x => hEq _ (hClosed ht)) _ _ _ _ hCharge
  · intro t ht j k x
    have h₀ := hJets t ht x j [k] (by simp)
    have h₂ : endRateWeight x ^ 2 ≤ endRateWeight x := by
      rw [pow_two]
      exact mul_le_of_le_one_right (hW x) (hW₁ x)
    exact h₀.trans (mul_le_mul_of_nonneg_left h₂ hA)
  · intro t ht j i x
    exact hJets t ht x j [i.succ] (by simp)
  · intro t ht j i k x
    exact hJets t ht x j [i.succ,k] (by simp)
  · intro j x
    exact hJets τ hτ x j [0] (by simp)

/-- The original Cauchy values and their first time derivatives suffice
for the signed ADM charge transport, with the sharp spatial weights. -/
theorem exists_carrierEndCharge_of_sharp_cauchy (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ 5 (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ 5 F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ} {P : Four}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ x j (L : List Index), L.length ≤ 4 → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      EndCharge c F τ P → ∀ t ∈ Icc a b, EndCharge c F t P := by
  obtain ⟨ε₀,hε₀,hEntrance⟩ := exists_carrierExterior_sharp_entrance_of_cauchy c 4
  obtain ⟨ε₁,hε₁,hConserved⟩ := exists_carrierEndCharge_of_sharp_entrance c a b
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ P hB hC hτ hRaw hCauchy hCharge
  obtain ⟨D,hD,hWords⟩ := hEntrance C hC
  have hInitial := hWords hI (hClosed hτ) (fun i j => (hg i j).of_le (by norm_num))
    (hφ.of_le (by norm_num)) hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le (min_le_left ..)) hCauchy
  exact hConserved hI hClosed hg hφ hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le (min_le_right ..)) hB hD hτ hRaw hInitial hCharge

end QG.Scalar.Geometry.AuxiliaryPrice
