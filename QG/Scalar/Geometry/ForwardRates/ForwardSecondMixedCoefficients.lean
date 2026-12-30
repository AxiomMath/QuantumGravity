import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedDensity
import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates

/-! Separate the free value and rate slots of the mixed load and
price the stationary coefficients that multiply them. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private LoadCoordinates canonicalLoadPolynomial canonicalLoadPolynomial_smooth from QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedDensity
open private ratePowerExponent homogeneous_fderiv homogeneous_spatialJetMemLp from
  QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private def loadRateDegree : AuxiliaryJet → ℕ
  | .inl _ => 2
  | .inr _ => 1

private theorem loadRateDegree_pos (i : AuxiliaryJet) : 0 < loadRateDegree i := by
  cases i <;> norm_num [loadRateDegree]

private theorem loadRateDegree_le (i : AuxiliaryJet) : loadRateDegree i ≤ 2 := by
  cases i <;> norm_num [loadRateDegree]

private theorem canonicalLoadPolynomial_scale
    (K : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ)
    (i : AuxiliaryJet) (v : ValueCoordinates) (d : RateIndex → ℝ) (q : ℝ) :
    canonicalLoadPolynomial K V i (v,q • d) = q ^ loadRateDegree i * canonicalLoadPolynomial K V i (v,d) := by
  cases i <;> simp only [loadRateDegree, canonicalLoadPolynomial, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> ring

private def rateEntries : RateCoordinates →L[ℝ] (RateIndex → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    { toFun := fun d => (DensityRates.ofCoords d).entry i
      map_add' := fun d e => by
        rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl
      map_smul' := fun q d => by
        rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl
      cont := by
        rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
        all_goals
          dsimp only [DensityRates.ofCoords,DensityRates.entry]
          fun_prop }

private theorem rateEntries_read (D : DensityRates) : rateEntries D.coords = D.entry := by
  cases D
  rfl

private theorem load_polynomial_partial_smooth
    {F : LoadCoordinates → ℝ} (hF : ∀ n : ℕ, ContDiff ℝ n F) (p : LoadCoordinates) (n : ℕ) :
    ContDiff ℝ n (fun z : ValueCoordinates × RateCoordinates => fderiv ℝ F (z.1,rateEntries z.2) p) := by
  have hD : ContDiff ℝ n (fderiv ℝ F) := (hF (n+1)).fderiv_right (by norm_cast)
  exact (hD.comp (contDiff_fst.prodMk (rateEntries.contDiff.comp contDiff_snd))).clm_apply contDiff_const

private theorem load_polynomial_partial_rate_scale
    {F : LoadCoordinates → ℝ} {m : ℕ} (hm : 0 < m) (hF : ∀ n : ℕ, ContDiff ℝ n F)
    (hq : ∀ v d (q : ℝ), F (v,q • d) = q ^ m * F (v,d))
    (v : ValueCoordinates) (d e : RateIndex → ℝ) (q : ℝ) :
    fderiv ℝ F (v,q • d) (0,e) = q ^ (m-1) * fderiv ℝ F (v,d) (0,e) := by
  have hD : ContDiff ℝ 1 F := by simpa using hF 1
  have hF' := hD.differentiable_one
  have hFc : Continuous (fderiv ℝ F) := by
    have hh : ContDiff ℝ 0 (fderiv ℝ F) := (hF 1).fderiv_right (by norm_num)
    exact hh.continuous
  have hq' : (fun q : ℝ => fderiv ℝ F (v,q • d) (0,e)) =
      (fun q => q ^ (m-1) * fderiv ℝ F (v,d) (0,e)) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    · exact (hFc.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).clm_apply continuous_const
    · fun_prop
    · intro q hq₀
      have hq₀' : q ≠ 0 := hq₀
      have he := homogeneous_fderiv (U := (univ : Set ValueCoordinates)) isOpen_univ
        (fun v _ d => hF' (v,d)) (fun v _ => hq v) v trivial 0 d e q
      rw [show ((0 : ValueCoordinates),q • e) = q • ((0 : ValueCoordinates),e) by simp, map_smul] at he
      have hexp : m = (m-1) + 1 := by omega
      conv at he => rhs; rw [hexp, pow_succ]
      change q * _ = _ at he
      exact mul_left_cancel₀ hq₀' (he.trans (by ring))
  exact congrFun hq' q

private theorem load_polynomial_partial_value_scale
    {F : LoadCoordinates → ℝ} {m : ℕ} (hF : ∀ n : ℕ, ContDiff ℝ n F)
    (hq : ∀ v d (q : ℝ), F (v,q • d) = q ^ m * F (v,d))
    (v u : ValueCoordinates) (d : RateIndex → ℝ) (q : ℝ) :
    fderiv ℝ F (v,q • d) (u,0) = q ^ m * fderiv ℝ F (v,d) (u,0) := by
  have hD : ContDiff ℝ 1 F := by simpa using hF 1
  simpa only [smul_zero] using homogeneous_fderiv (U := (univ : Set ValueCoordinates)) isOpen_univ
    (fun v _ d => hD.differentiable_one (v,d)) (fun v _ => hq v) v trivial u d 0 q

private theorem continuation_mixed_coefficient_word_price
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {F : LoadCoordinates → ℝ} (hF : ∀ n : ℕ, ContDiff ℝ n F)
    {m : ℕ} (hm : m ≤ 2) (b : LoadCoordinates)
    (hq : ∀ v d (q : ℝ), fderiv ℝ F (v,q • d) b = q ^ m * fderiv ℝ F (v,d) b)
    (l : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      let G := fun x => fderiv ℝ F ((baseDensityValues units (A.y t) (A.a t) x).coords,
        (baseDensityRates units (A.y t) (A.a t) x).entry) b
      SpatialJetMemLp (ratePowerExponent m) G ∧
        lpNorm (spatialDerivative G l) (ratePowerExponent m) volume ≤ C := by
  let U := (univ : Set ValueCoordinates)
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let S := Metric.closedBall (0 : ValueCoordinates) R
  let v (t : K) (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let d (t : K) (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
  let H (p : ValueCoordinates × RateCoordinates) := fderiv ℝ F (p.1,rateEntries p.2) b
  have hH (v : ValueCoordinates) (_ : v ∈ U) (d : RateCoordinates) (n : ℕ) :
      ContDiffAt ℝ n H (v,d) := (load_polynomial_partial_smooth hF b n).contDiffAt
  have hHq (v : ValueCoordinates) (_ : v ∈ U) (d : RateCoordinates) (q : ℝ) :
      H (v,q • d) = q ^ m * H (v,d) := by
    simp only [H, map_smul, hq]
  have hvS (t : K) (x : Space3) : v t x ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using (hR t t.2 x).1
  have hvB (w : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t, ∀ x, ‖spatialDifferentialWord (v t) w x‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := continuation_centre_value_spatialWord_bound_on_compact A hK w
    exact ⟨C,hC,fun t => h t t.2⟩
  have hdB (w : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t, lpNorm (spatialDifferentialWord (d t) w) 3 volume ≤ C := by
    obtain ⟨C,hC,h⟩ := continuation_centre_rate_spatialWord_bound_on_compact A hK w
    exact ⟨C,hC,fun t => h t t.2⟩
  have hv (t : K) := continuation_centre_value_spatialJetMemLp A t
  have hd (t : K) := continuation_centre_rate_spatialJetMemLp A t
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSU : S ⊆ U := subset_univ _
  obtain ⟨C,hC,h⟩ := homogeneous_spatialWord_lpNorm_bound hm isOpen_univ hS hSU
    hH hHq v d hv hd hvS hvB hdB l
  refine ⟨C,hC,fun t ht => ?_⟩
  have hLp := homogeneous_spatialJetMemLp hm isOpen_univ hS hSU hH hHq
    (hv ⟨t,ht⟩) (hd ⟨t,ht⟩) (hvS ⟨t,ht⟩)
  exact ⟨by simpa only [H,v,d,rateEntries_read] using hLp,
    by simpa only [H,v,d,rateEntries_read,spatialDifferentialWord_real] using h ⟨t,ht⟩⟩

end QG.Scalar.Geometry.Dirichlet
