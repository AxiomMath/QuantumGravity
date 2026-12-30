import QG.Scalar.Scattering.Trees.Vertices.FiveStationaryReduction

/-! At a conserved total, varying just one internal metric coefficient
pairs it with the full current on the complementary labels. In particular
the contact term is included before estimating any small denominator. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel WardJet WardFrame
open private symm_canonical_metric from QG.Scalar.Scattering.Trees.Vertices.FiveStationaryReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem singleMetric_product (A : Finset ι) (f g : WardJet ι)
    (hg : ∀ B, B ≠ A → g B = 0) :
    (f*g) Finset.univ = f (Finset.univ \ A) * g A := by
  rw [mul_comm, WardJet.mul_apply]
  unfold jetMul
  rw [Finset.sum_eq_single A]
  · exact mul_comm _ _
  · exact fun B _ h => by rw [hg B h, zero_mul]
  · simp

set_option maxHeartbeats 1100000 in
theorem treeDensity_metric_variation (c : Constants) (k : ι → Four)
    (hzero : ∑ a, k a = 0) (U : Finset ι → Mode) (A : Finset ι) (hA : A.Nonempty)
    (H : CTensor) (hU₀ : U ∅ = 0) (hU : ∀ B i j, (U B).1 i j = (U B).1 j i)
    (hs : ∀ i j, H i j = H j i) :
    treeDensityAtTop c k (Function.update U A (U A + (H, 0))) - treeDensityAtTop c k U =
      ∑ i, ∑ j, (wardEuler c k U (Finset.univ \ A)).1 i j * H i j := by
  let U' := Function.update U A (U A + (H, 0))
  let D := momentumFrame k
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let t : ℂ := (2 : ℂ)⁻¹
  let G := jetMetric v U
  let G' := jetMetric v U'
  let g := matrixOfCoefficients G
  let g' := matrixOfCoefficients G'
  let h := matrixOfCoefficients (inverseMetricJet G)
  let h' := matrixOfCoefficients (inverseMetricJet G')
  let φ : WardJet ι := fun B => (U B).2
  let V : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G)
  let V' : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G')
  let E := D.metricEuler (constant α) (constant t) V g h φ
  obtain ⟨l,hl⟩ := hA.exists_mem
  let P := omitLabel l
  have hoff (B : Finset ι) (hB : B ≠ A) : U' B = U B := Function.update_of_ne hB _ U
  have hU'₀ : U' ∅ = 0 := (hoff _ (Ne.symm hA.ne_empty)).trans hU₀
  have hφ : (fun B => (U' B).2) = φ := by
    funext B
    by_cases he : B = A
    · subst B
      simp [U', φ]
    · rw [hoff B he]
  have hU's (B : Finset ι) (i j : Index) : (U' B).1 i j = (U' B).1 j i := by
    by_cases he : B = A
    · subst B
      simp only [U', Function.update_self, Prod.fst_add, Matrix.add_apply, hU A i j, hs i j]
    · rw [hoff B he]
      exact hU B i j
  obtain ⟨hg, gh, hV⟩ := canonical_data_inverse_volume v U hU₀
  obtain ⟨hg', gh', hV'⟩ := canonical_data_inverse_volume v U' hU'₀
  have hδg (i j : Index) (B : Finset ι) (hB : B ≠ A) : (g' - g) i j B = 0 := by
    rw [Matrix.sub_apply, WardJet.sub_apply]
    change jetMetric v U' B i j - jetMetric v U B i j = 0
    rw [jetMetric, jetMetric, hoff B hB, sub_self]
  have hpg : P.mapMatrix g' = P.mapMatrix g :=
    (tensorSupportedAt_iff l g' g).mpr fun i j B hb => hδg i j B (fun he => hb (he.symm ▸ hl))
  have hph : P.mapMatrix h' = P.mapMatrix h := by
    have hre : P.mapMatrix g * P.mapMatrix h = 1 := by rw [← map_mul, gh, map_one]
    have hle : P.mapMatrix h' * P.mapMatrix g = 1 := by rw [← hpg, ← map_mul, hg', map_one]
    exact left_inv_eq_right_inv hle hre
  have hpV : P V' = P V := by
    apply sqrt_unique_of_origin
    · change omitLabel l V' ∅ = 1
      rw [omitLabel_apply, ite_eq_right (Finset.notMem_empty l)]
      exact volumeFactorJetWithHalf_empty _ _
    · change omitLabel l V ∅ = 1
      rw [omitLabel_apply, ite_eq_right (Finset.notMem_empty l)]
      exact volumeFactorJetWithHalf_empty _ _
    rw [← map_mul, ← map_mul, hV, hV', map_neg, map_neg, P.map_det, P.map_det, hpg]
  have hvar := density_variation k l α t (φ := φ) (φ' := φ) (half_add_half ι)
    (symm_canonical_metric v U hU) (symm_canonical_metric v U' hU's)
    (inverse_is_symmetric (symm_canonical_metric v U hU) gh)
    hg gh hg' gh' (volume_isUnit_of_inverse gh hV) hV hV' hpg hph rfl hpV
  have htop (i : Index) : derivativeMultiplier k Finset.univ i = 0 := by
    simp [derivativeMultiplier, hzero, minkowski]
  have hm (i j : Index) : (E i j * (g' - g) i j) Finset.univ =
      (wardEuler c k U (Finset.univ \ A)).1 i j * H i j := by
    have hδ : (g' - g) i j A = v * H i j := by
      rw [Matrix.sub_apply, WardJet.sub_apply]
      change jetMetric v U' A i j - jetMetric v U A i j = _
      simp only [U', Function.update_self, jetMetric, Prod.fst_add, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have he := congrArg (fun m : Mode => m.1 i j) (eval_canonical_euler k v α U (Finset.univ \ A))
    change (constant (ι := ι) v * E i j) (Finset.univ \ A) =
      (wardEuler c k U (Finset.univ \ A)).1 i j at he
    rw [constant_mul_apply] at he
    rw [singleMetric_product _ _ _ (hδg i j), hδ, ← he]
    ring
  have hd := eval_canonical_density k v α U' Finset.univ
  dsimp only at hd
  rw [hφ] at hd
  have he := congrArg (fun f : WardJet ι => f Finset.univ) hvar
  simp only [sub_self, zero_mul, add_zero, WardJet.sub_apply, WardJet.add_apply, WardJet.sum_apply,
    momentumFrame_diff, QG.Scalar.Scattering.jetD, htop, Finset.sum_const_zero] at he
  refine (congrArg₂ (· - ·) hd.symm
    (eval_canonical_density k v α U Finset.univ).symm).trans (he.trans ?_)
  change WardFrame.contract E (g' - g) Finset.univ = _
  simp only [contract_entries, WardJet.sum_apply, hm]

end QG.Scalar.Scattering
