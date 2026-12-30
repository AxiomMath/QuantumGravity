import QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

/-! The physical longitudinal momentum variation of the actual radial
stationary solve has one further spatial derivative at order-six free cost. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_sum from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option backward.isDefEq.respectTransparency false

/-- Every positive ordered derivative of the actual selected longitudinal
potential through order eight belongs to spatial Lebesgue L², uniformly
on compact date sets at order-six free energy cost. -/
theorem continuation_selected_longitudinal_orderEight
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) ∧
        ∀ k (l : List Axis), 0 < l.length → l.length ≤ 8 →
          let f := spatialDerivative ((nativeAuxiliaryIncrement v).1.2 k) l
          MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C * xNorm 6 w := by
  obtain ⟨B, hB, hSrc⟩ := continuation_selected_momentum_source_price A hK
  obtain ⟨G, hG, hGrad⟩ := continuation_selected_tangent_gradient_jets A hK
  let C := G + 3 * B
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hGC : G ≤ C := by dsimp [C]; linarith
  refine ⟨C, hB.trans hBC, fun t ht w hw => ?_⟩
  let N := xNorm 6 w
  have hN : 0 ≤ N := xNorm_nonneg _ _
  obtain ⟨v, hv, hJet, hs⟩ := hSrc t ht w hw
  let Y := (nativeAuxiliaryIncrement v).1.2
  have hv₀ (h : N = 0) : v = 0 := by
    rw [show xNorm 6 w = 0 from h, mul_zero] at hv
    exact norm_le_zero_iff.mp hv
  have hVal (q : AuxiliarySlot) (x : Space3) := hJet q [] (by simp) x
  have hY (k : Axis) (m : ℕ) : ContDiff ℝ m (Y k) :=
    continuation_selected_tangent_smooth A t w hw v hVal (false, some k) m
  have hlow (k : Axis) (l : List Axis) (hl : 0 < l.length) (hl' : l.length ≤ 7) :
      MemLp (spatialDerivative (Y k) l) 2 volume ∧
        lpNorm (spatialDerivative (Y k) l) 2 volume ≤ G * N :=
    hGrad t ht w hw v hv₀ hVal (false, some k) l hl hl'
  refine ⟨v, hv.trans (mul_le_mul_of_nonneg_right hBC hN), hJet, fun k l hl hl' => ?_⟩
  by_cases h7 : l.length ≤ 7
  · exact ⟨(hlow k l hl h7).1, (hlow k l hl h7).2.trans (mul_le_mul_of_nonneg_right hGC hN)⟩
  rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
  · simp at hl
  · simp at h7
  have hlen : l.length = 6 := by simp only [List.length_cons] at h7 hl'; omega
  have h := radial_vector_top_word_price 6 Y hY (fun h => by omega)
    (fun a l hl hl' => (hlow a l hl hl').1)
    (fun a l hl => ((hs a).bound l hl.le).1) i j k l hlen
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∑ a : Axis, B * N := Finset.sum_le_sum (fun a _ => ((hs a).bound l hlen.le).2)
    _ = (3 * B) * N := by simp [Axis]; ring
    _ ≤ C * N := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hN

private theorem radial_longitudinal_momentum_word {Y : Vector3} {C : ℝ}
    (hY : ∀ k (m : ℕ), ContDiff ℝ m (Y k))
    (h : ∀ k (a : List Axis), 0 < a.length → a.length ≤ 8 →
      MemLp (spatialDerivative (Y k) a) 2 volume ∧ lpNorm (spatialDerivative (Y k) a) 2 volume ≤ C)
    (i j : Axis) (l : List Axis) (hl : l.length ≤ 7) :
    MemLp (spatialDerivative (longitudinal Y i j) l) 2 volume ∧
      lpNorm (spatialDerivative (longitudinal Y i j) l) 2 volume ≤ 4 * C := by
  let D (k a : Axis) := partialD (Y k) a
  let d : Function3 := ∑ a : Axis, D a a
  let c := -(2 / 3 : ℝ) * kr i j
  have hD (k a : Axis) (n : ℕ) : ContDiff ℝ n (D k a) :=
    partialD_smooth (hY k (n+1)) a
  have hd (n : ℕ) : ContDiff ℝ n d := by
    change ContDiff ℝ n (∑ a : Axis, D a a)
    rw [show (∑ a : Axis, D a a) = (fun x => ∑ a : Axis, D a a x) by
      funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum (fun a _ => hD a a n)
  have hcd (n : ℕ) : ContDiff ℝ n (c • d) := (hd n).const_smul c
  have he : longitudinal Y i j = D j i + D i j + c • d := by
    funext x
    simp only [longitudinal, D, d, c, divergence, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hg (k a : Axis) :
      MemLp (spatialDerivative (D k a) l) 2 volume ∧
        lpNorm (spatialDerivative (D k a) l) 2 volume ≤ C := by
    have hl' : (l ++ [a]).length ≤ 8 := by simp; omega
    simpa only [D, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      h k (l ++ [a]) (by simp) hl'
  have hadd (n : ℕ) : ContDiff ℝ n (D j i + D i j) := (hD j i n).add (hD i j n)
  rw [he, radial_word_add hadd hcd l, radial_word_add (hD j i) (hD i j) l, radial_word_scale]
  have hdm : MemLp (spatialDerivative d l) 2 volume := by
    rw [show d = ∑ a : Axis, D a a from rfl, radial_word_sum Finset.univ (fun a _ => hD a a)]
    exact memLp_finsetSum' Finset.univ (fun a _ => (hg a a).1)
  have hdn : lpNorm (spatialDerivative d l) 2 volume ≤ 3 * C := by
    rw [show d = ∑ a : Axis, D a a from rfl, radial_word_sum Finset.univ (fun a _ => hD a a)]
    refine (lpNorm_sum_le (fun a _ => (hg a a).1) (by norm_num)).trans ?_
    simpa [Axis] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hg a a).2)
  have hc : ‖c‖ ≤ 2 / 3 := by
    by_cases heq : i = j <;> norm_num [c, kr, heq, Real.norm_eq_abs]
  refine ⟨((hg j i).1.add (hg i j).1).add (hdm.const_smul c), ?_⟩
  calc
    _ ≤ lpNorm (spatialDerivative (D j i) l + spatialDerivative (D i j) l) 2 volume +
        lpNorm (c • spatialDerivative d l) 2 volume :=
      lpNorm_add_le (g := c • spatialDerivative d l) ((hg j i).1.add (hg i j).1) (by norm_num)
    _ ≤ (lpNorm (spatialDerivative (D j i) l) 2 volume +
        lpNorm (spatialDerivative (D i j) l) 2 volume) + ‖c‖ * lpNorm (spatialDerivative d l) 2 volume := by
      rw [lpNorm_const_smul, coe_nnnorm]
      exact add_le_add_left (lpNorm_add_le (g := spatialDerivative (D i j) l) (hg j i).1 (by norm_num)) _
    _ ≤ (C + C) + (2 / 3) * (3 * C) :=
      add_le_add (add_le_add (hg j i).2 (hg i j).2) (mul_le_mul hc hdn lpNorm_nonneg (by norm_num))
    _ = 4 * C := by ring

/-- The longitudinal summand in the native momentum variation has
inhomogeneous H⁷ coordinate estimates on the actual selected ray. -/
theorem continuation_selected_longitudinal_momentum_orderSeven
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) ∧
        ∀ i j (l : List Axis), l.length ≤ 7 →
          let f := spatialDerivative (longitudinal (nativeAuxiliaryIncrement v).1.2 i j) l
          MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C * xNorm 6 w := by
  obtain ⟨G, hG, hPrice⟩ := continuation_selected_longitudinal_orderEight A hK
  refine ⟨4 * G, by positivity, fun t ht w hw => ?_⟩
  obtain ⟨v, hv, hJet, h⟩ := hPrice t ht w hw
  have hVal (q : AuxiliarySlot) (x : Space3) := hJet q [] (by simp) x
  have hY (k : Axis) (m : ℕ) : ContDiff ℝ m ((nativeAuxiliaryIncrement v).1.2 k) :=
    continuation_selected_tangent_smooth A t w hw v hVal (false, some k) m
  have hN := xNorm_nonneg 6 w
  refine ⟨v, hv.trans (mul_le_mul_of_nonneg_right (by linarith) hN), hJet, fun i j l hl => ?_⟩
  simpa only [mul_assoc] using
    radial_longitudinal_momentum_word hY h i j l hl

end QG.Scalar.Geometry.Dirichlet
