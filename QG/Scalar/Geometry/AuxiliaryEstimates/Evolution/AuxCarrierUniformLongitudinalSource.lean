import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialLongitudinalSource

/-! Small source products for the undifferentiated and normalized lifted
longitudinal columns, allowing a coarse loss in the separate factors. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices
open private abs_sum_le_card_mul from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialLongitudinalSource

set_option maxRecDepth 3500
set_option maxHeartbeats 2500000

theorem exists_abs_reducedLongitudinalSource_le_of_coarse_rates (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (z : ReducedComponent → ℝ) (j : ReducedComponent) (w : ReducedRate → ℝ)
      (m : Axis → Index → ℝ) {μ L : ℝ},
    0 ≤ μ → 1 ≤ L → μ ≤ 1 → ‖z‖ < δ → ‖z‖ ≤ L * μ ^ 2 →
    (∀ k, |w k| ≤ L * μ) →
    (∀ a b, a ≠ 2 → |m a b| ≤ L * μ) →
    (∀ a, a ≠ 2 → |m a a.succ| ≤ L * μ ^ 2) →
    |reducedLongitudinalSource c z j w m| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_meanCoefficient_prices c
  let U := Finset.univ.erase (2 : Axis)
  let C := (U.card : ℝ) + (U.card : ℝ) * ((Fintype.card Index : ℝ) * K) +
    (U.card : ℝ) * K + (Fintype.card ReducedRate : ℝ) * ((Fintype.card ReducedRate : ℝ) * K)
  refine ⟨δ,C,hδ,by dsimp only [C]; positivity,?_⟩
  intro z j w m μ L hμ hL hμ₁ hZ hZb hW hM hFlat
  let X := L ^ 2 * μ ^ 2
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLX : L * μ ^ 2 ≤ X := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg μ)
  have hA a b : |reducedPrincipalPerturbation z a b| ≤ K * (L * μ ^ 2) := by
    have h := (hCoeff z hZ (.inl (a,b))).2.2.2.2
    simp only [meanCoefficient,reducedPrincipalPerturbation,sub_self,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hZb hK)
  have hB i k : |reducedQuadratic c z j i k| ≤ K := (hCoeff z hZ (.inr (j,i,k))).2.1
  have hAX a b a' b' (ha' : a' ≠ 2) :
      |reducedPrincipalPerturbation z a b * m a' b'| ≤ K * X := by
    rw [abs_mul]
    calc
      _ ≤ K * (L * μ ^ 2) * (L * μ) :=
        mul_le_mul (hA a b) (hM a' b' ha') (abs_nonneg _) (by positivity)
      _ = (K * X) * μ := by dsimp only [X]; ring
      _ ≤ _ := mul_le_of_le_one_right (by dsimp only [X]; positivity) hμ₁
  have hBX i k : |reducedQuadratic c z j i k * (w i * w k)| ≤ K * X := by
    simp only [abs_mul]
    refine (mul_le_mul (hB i k) (mul_le_mul (hW i) (hW k) (abs_nonneg _) (by positivity))
      (by positivity) hK).trans_eq ?_
    dsimp only [X]
    ring
  have h₁ : |∑ a ∈ U, m a a.succ| ≤ (U.card : ℝ) * X :=
    abs_sum_le_card_mul U _ _ fun a ha => (hFlat a (Finset.mem_erase.mp ha).1).trans hLX
  have h₂ : |∑ a ∈ U, ∑ b, reducedPrincipalPerturbation z a b * m a b| ≤
      (U.card : ℝ) * ((Fintype.card Index : ℝ) * (K * X)) :=
    abs_sum_le_card_mul U _ _ fun a ha => abs_sum_le_card_mul Finset.univ _ _ fun b _ =>
      hAX a b a b (Finset.mem_erase.mp ha).1
  have h₃ : |∑ a ∈ U, reducedPrincipalPerturbation z 2 a.succ * m a ((2 : Axis).succ)| ≤
      (U.card : ℝ) * (K * X) :=
    abs_sum_le_card_mul U _ _ fun a ha => hAX 2 a.succ a ((2 : Axis).succ) (Finset.mem_erase.mp ha).1
  have h₄ : |∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k)| ≤
      (Fintype.card ReducedRate : ℝ) * ((Fintype.card ReducedRate : ℝ) * (K * X)) :=
    abs_sum_le_card_mul Finset.univ _ _ fun i _ => abs_sum_le_card_mul Finset.univ _ _ fun k _ => hBX i k
  rw [reducedLongitudinalSource_eq_transverseFlat_add]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)).trans_eq ?_
  dsimp only [C,X]
  ring

/-- One derivative in the same coarse rate scale can be priced by
reusing the transverse source estimate with weak size `L * μ`. -/
theorem exists_abs_deriv_reducedLongitudinalSource_le_of_coarse_rates (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (j : ReducedComponent) (r : ℝ) (z : ℝ → ReducedComponent → ℝ)
      (w : ℝ → ReducedRate → ℝ) (m : ℝ → Axis → Index → ℝ) (zd : ReducedComponent → ℝ)
      (wd : ReducedRate → ℝ) (md : Axis → Index → ℝ) {μ L : ℝ},
    0 ≤ μ → 1 ≤ L → L * μ ≤ 1 → ‖z r‖ < δ →
    ‖z r‖ ≤ L * μ ^ 2 → ‖zd‖ ≤ L * μ ^ 2 →
    HasDerivAt z zd r →
    (∀ k, HasDerivAt (fun y => w y k) (wd k) r) →
    (∀ a b, HasDerivAt (fun y => m y a b) (md a b) r) →
    (∀ k, |w r k| ≤ L * μ) → (∀ k, |wd k| ≤ L * μ) →
    (∀ a b, a ≠ 2 → |m r a b| ≤ L * μ) →
    (∀ a b, a ≠ 2 → |md a b| ≤ L * μ) →
    (∀ a, a ≠ 2 → |md a a.succ| ≤ L * μ ^ 2) →
    ∃ d, HasDerivAt (fun y => reducedLongitudinalSource c (z y) j (w y) (m y)) d r ∧
      |d| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ,_,hδ,_,hSource⟩ := exists_abs_deriv_reducedLongitudinalSource_le c
  obtain ⟨C,hC,hSource⟩ := hSource 1 zero_le_one
  refine ⟨δ,C,hδ,hC,?_⟩
  intro j r z w m zd wd md μ L hμ hL hLμ hSmall hZ hZd hz hw hm hW hWd hM hMd hFlat
  have hP : L * μ ^ 2 ≤ 1 * (L * μ) ^ 2 := by
    rw [one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg μ)
  obtain ⟨d,hd,hD⟩ := hSource j r z w m zd wd md (μ := L * μ) (L := 1)
    (by positivity) hLμ le_rfl hSmall (hZ.trans hP) (hZd.trans hP) hz hw hm
    (by simpa only [one_mul] using hW) (by simpa only [one_mul] using hWd)
    (by simpa only [one_mul] using hM) (by simpa only [one_mul] using hMd)
    (fun a ha => (hFlat a ha).trans hP)
  exact ⟨d,hd,by simpa only [one_pow,one_mul,mul_pow] using hD⟩

/-- The factor (Q) in the unnormalized derivative column cancels the
(1/Q) from the exact configuration compatibility in the commutator. -/
theorem abs_normalizedLongitudinal_inhomogeneity_le {μ L Q A D J K R E β g a b v₁ v₂ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hQ : 0 < Q) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hScale : L ^ 2 * μ ≤ 1) (hR : |R| ≤ A * (L ^ 2 * μ ^ 2)) (hE : |E| ≤ D * μ)
    (hβ : |β| ≤ J * (L * μ)) (hg : |g| ≤ L * μ)
    (ha : |a| ≤ K * (L * μ / Q)) (hb : |b| ≤ K * (L * μ / Q))
    (hv₁ : |v₁| ≤ L * Q * μ) (hv₂ : |v₂| ≤ L * Q * μ) :
    |a * v₁ + b * v₂ + R + E + β * g| ≤ (A + D + J + 2 * K) * μ := by
  have hP : L ^ 2 * μ ^ 2 ≤ μ := by
    calc
      _ = (L ^ 2 * μ) * μ := by ring
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hScale hμ
      _ = _ := one_mul _
  have hTerm (a v : ℝ) (ha : |a| ≤ K * (L * μ / Q)) (hv : |v| ≤ L * Q * μ) :
      |a * v| ≤ K * μ := by
    rw [abs_mul]
    calc
      _ ≤ K * (L * μ / Q) * (L * Q * μ) :=
        mul_le_mul ha hv (abs_nonneg _) (by positivity)
      _ = K * (L ^ 2 * μ ^ 2) := by field_simp [hQ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hK
  have hRow : |β * g| ≤ J * μ := by
    rw [abs_mul]
    calc
      _ ≤ J * (L * μ) * (L * μ) := mul_le_mul hβ hg (abs_nonneg _) (by positivity)
      _ = J * (L ^ 2 * μ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hJ
  have h₁ := (abs_add_le (a * v₁) (b * v₂)).trans (add_le_add (hTerm a v₁ ha hv₁) (hTerm b v₂ hb hv₂))
  have h₂ := (abs_add_le (a * v₁ + b * v₂) R).trans (add_le_add h₁ (hR.trans
    (mul_le_mul_of_nonneg_left hP hA)))
  have h₃ := (abs_add_le (a * v₁ + b * v₂ + R) E).trans (add_le_add h₂ hE)
  exact ((abs_add_le (a * v₁ + b * v₂ + R + E) (β * g)).trans (add_le_add h₃ hRow)).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
