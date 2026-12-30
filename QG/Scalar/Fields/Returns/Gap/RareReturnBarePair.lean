import QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

/-! Coherent pairings of the normalized tensor–scalar sector. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private PairAmplitude tensorScalarSector tensorScalarValue pairMomenta pairMomenta_preserving
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

private def orderedPairTest (g : Amp) (K : PairAmplitude) (p : Space3 × Space3) : ℂ :=
  ∑ i, ∑ j, conj (g p.1 (tt i j)) * conj (g p.2 sc) * K p i j

private theorem exponential_pair_test (f : Amp) (K : PairAmplitude) (k : Shell 2) :
    (∑ s, conj (exponentialSector f 2 k s) * tensorScalarSector K k s) =
      orderedPairTest f K (pairMomenta k) / 2 + orderedPairTest f K (pairMomenta k).swap / 2 := by
  have he : (∑ s, conj (exponentialSector f 2 k s) * tensorScalarSector K k s) =
      ∑ p : Component × Component, conj (f (k 0) p.1 * f (k 1) p.2 / (Real.sqrt 2 : ℂ)) *
        tensorScalarValue K (k 0, k 1) p.1 p.2 := by
    apply Fintype.sum_equiv (MeasurableEquiv.piFinTwo (fun _ => Component)).toEquiv
    intro s
    simp [tensorScalarSector, exponentialSector, Fin.prod_univ_two]
  rw [he, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorScalarValue,
    Fintype.sum_unique, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    pairMomenta, MeasurableEquiv.piFinTwo_apply, Prod.swap_prod_mk, orderedPairTest,
    Finset.sum_div]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_div₀, map_mul, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    simp only [tt, sc, show (default : Unit) = () by rfl]
    push_cast
    ring

/-- Pairing a coherent vector with a pure normalized tensor–scalar sector
reduces to the single ordered Lebesgue integral. -/
theorem rareReturn_pair_coherent {H : Hilbert} (S : Sectors H) {g : Amp} (hg : Amplitude g)
    {v : H.E} (K : PairAmplitude) (h₂ : S.wave 2 v =ᵐ[volume] tensorScalarSector K)
    (h₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    ⟪S.expVec g, v⟫_ℂ = ∫ p, orderedPairTest g K p := by
  have hsum := S.inner (S.expVec g) v
  have hother (n : ℕ) (hn : n ≠ 2) : sectorInner (S.wave n (S.expVec g)) (S.wave n v) = 0 := by
    rw [sectorInner_congr EventuallyEq.rfl (h₀ n hn)]
    simp [sectorInner]
  rw [hsum.unique (hasSum_single _ hother), sectorInner_congr (S.exponential hg 2) h₂, sectorInner]
  simp_rw [exponential_pair_test]
  let F := orderedPairTest g K
  have hI (i j : Axis) : Integrable (fun k : Shell 2 => conj (exponentialSector g 2 k ![tt i j, sc]) *
      tensorScalarSector K k ![tt i j, sc]) := by
    refine (((S.valid 2 (S.expVec g)).1 ![tt i j, sc]).star.integrable_mul
      ((S.valid 2 v).1 ![tt i j, sc])).congr ?_
    filter_upwards [S.exponential hg 2, h₂] with k h₁ h₂
    change conj (S.wave 2 (S.expVec g) k ![tt i j, sc]) * S.wave 2 v k ![tt i j, sc] = _
    rw [h₁, h₂]
  have hF : Integrable F := by
    rw [← pairMomenta_preserving.integrable_comp_emb pairMomenta.measurableEmbedding]
    have hs := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hI i j).const_mul 2
    refine hs.congr (ae_of_all _ fun k => ?_)
    simp only [F, orderedPairTest, Function.comp_apply, pairMomenta, MeasurableEquiv.piFinTwo_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [exponentialSector, Fin.prod_univ_two, tensorScalarSector, tensorScalarValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_mul, Complex.conj_ofReal,
      show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, tt, sc, div_mul_div_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hz : (2 : ℂ) ≠ 0 := by norm_num
    push_cast
    field_simp
  have hSwap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  change (∫ k, F (pairMomenta k) / 2 + F (pairMomenta k).swap / 2) = ∫ p, F p
  rw [pairMomenta_preserving.integral_comp' (fun p => F p / 2 + F p.swap / 2)]
  have hFSwap : Integrable (fun p : Space3 × Space3 => F p.swap) :=
    hSwap.integrable_comp_of_integrable hF
  rw [integral_add (hF.div_const 2) (hFSwap.div_const 2), integral_div, integral_div,
    plane_integral_comp hSwap hF.aestronglyMeasurable]
  ring

end QG.Scalar.Fields
