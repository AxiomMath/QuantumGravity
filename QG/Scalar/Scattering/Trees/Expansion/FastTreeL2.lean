import QG.Scalar.Scattering.Trees.Expansion.FastTreeChart
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

/-! Square integrability of the ordered split and join at fixed cutoff. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Fields

/-- Splitting one slot preserves componentwise square integrability on ordered shells. -/
theorem FastTreeRegular.split {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+1)} (hu : FastTreeL2 u) : FastTreeL2 (fastTreeSplit K u) := by
  intro i
  unfold fastTreeSplit
  refine memLp_finsetSum Finset.univ fun d _ => ?_
  let U : Shell (m+1) → ℂ := fun k => u k (Fin.cons d (Fin.tail (Fin.tail i)))
  have hU : MemLp U 2 volume := hu _
  obtain ⟨M, hM, hbound⟩ := hK.bound (i 0) (i 1) d
  have hprod : MemLp (fun q : Shell (m+1) × Space3 => ‖U q.1‖ * M q.2) 2
      ((volume : Measure (Shell (m+1))).prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hU.norm.aestronglyMeasurable.comp_fst.mul hM.aestronglyMeasurable.comp_snd)).mpr
    change Integrable (fun q : Shell (m+1) × Space3 => ‖‖U q.1‖ * M q.2‖ ^ 2)
      ((volume : Measure (Shell (m+1))).prod volume)
    simp only [norm_mul, norm_norm, mul_pow]
    exact (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      (hM.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hmajorant := hprod.comp_measurePreserving (by
    rw [← Measure.volume_eq_prod]
    exact fastTreeChart_preserving m)
  have hkernel := ((hK.measurable (i 0) (i 1) d).comp_quasiMeasurePreserving
    (fastTreePair_quasi m)).aestronglyMeasurable
  have hinput := hU.aestronglyMeasurable.comp_quasiMeasurePreserving
    (fastTreeIncident_quasi m)
  refine hmajorant.mono' (hkernel.mul hinput) ?_
  filter_upwards [(fastTreePair_quasi m).ae hbound] with k hk
  change ‖K (i 0) (i 1) d (k 0,k 1) * U (fastTreeIncident k)‖ ≤
    ‖U (fastTreeIncident k)‖ * M (k 0)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)

private theorem fastTreeJoin_summand {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+2)} (hu : FastTreeL2 u) (i : Spins (m+1)) (x y : Component) :
    MemLp (fun k : Shell (m+1) => ∫ p : Space3,
      conj (K x y (i 0) (p,k 0 - p)) *
        u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) 2 volume ∧
    (∀ᵐ k : Shell (m+1) ∂volume, Integrable (fun p : Space3 =>
      conj (K x y (i 0) (p,k 0 - p)) *
        u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i))))) := by
  let μ : Measure (Shell (m+1)) := volume
  let ν : Measure Space3 := volume
  let P (q : Shell (m+1) × Space3) := (q.2,q.1 0 - q.2)
  let U (q : Shell (m+1) × Space3) :=
    u (fastTreeDaughters q.1 q.2) (Fin.cons x (Fin.cons y (Fin.tail i)))
  let J (q : Shell (m+1) × Space3) := conj (K x y (i 0) (P q))
  have hchart : MeasurePreserving (fastTreeChart m).symm (μ.prod ν) volume := by
    simpa only [μ, ν, ← Measure.volume_eq_prod] using
      (fastTreeChart_preserving m).symm (fastTreeChart m)
  have hpair : Measure.QuasiMeasurePreserving P (μ.prod ν) volume := by
    have h := (fastTreePair_quasi m).comp hchart.quasiMeasurePreserving
    convert h using 1
    funext q
    rw [Function.comp_apply, fastTreeChart_symm]
    simp only [P, fastTreeDaughters, Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ]
  have hU : MemLp U 2 (μ.prod ν) := by
    have h := (hu (Fin.cons x (Fin.cons y (Fin.tail i)))).comp_measurePreserving hchart
    simpa only [U, Function.comp_def, fastTreeChart_symm] using h
  have hJ : AEStronglyMeasurable J (μ.prod ν) :=
    ((hK.measurable x y (i 0)).comp_quasiMeasurePreserving hpair).aestronglyMeasurable.star
  obtain ⟨M, hM, hbound⟩ := hK.bound x y (i 0)
  have hb : ∀ᵐ k ∂μ, ∀ᵐ p ∂ν, ‖J (k,p)‖ ≤ M p := by
    have hbprod : ∀ᵐ q ∂μ.prod ν, ‖J q‖ ≤ M q.2 :=
      (hpair.ae hbound).mono fun q hq => by simpa only [J, Complex.norm_conj, P] using hq
    exact Measure.ae_ae_of_ae_prod hbprod
  let C := Real.sqrt (∫ p : Space3, ‖M p‖ ^ 2 ∂ν)
  have hrow : ∀ᵐ k ∂μ, MemLp (fun p => J (k,p)) 2 ν ∧
      (∫ p, ‖J (k,p)‖ ^ 2 ∂ν) ≤ C ^ 2 := by
    filter_upwards [hJ.prodMk_left, hb] with k hmeas hk
    have hmem := hM.mono' hmeas hk
    refine ⟨hmem, ?_⟩
    dsimp only [C]
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    apply integral_mono_ae (hmem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (hM.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    exact hk.mono fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hp.trans (le_abs_self _)) _
  have hUrows : ∀ᵐ k ∂μ, MemLp (fun p => U (k,p)) 2 ν := by
    filter_upwards [hU.aestronglyMeasurable.prodMk_left,
      (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with k hmeas hk
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hk
  refine ⟨(regularPairFibre_contract hJ hU (Real.sqrt_nonneg _) hrow).1, ?_⟩
  filter_upwards [hrow, hUrows] with k hk hurow
  exact hk.1.integrable_mul hurow

/-- Each ordered join summand is integrable on almost every daughter fibre. -/
theorem FastTreeRegular.join_integrable {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+2)} (hu : FastTreeL2 u) (i : Spins (m+1)) (x y : Component) :
    ∀ᵐ k : Shell (m+1) ∂volume, Integrable (fun p : Space3 =>
      conj (K x y (i 0) (p,k 0 - p)) *
        u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) :=
  (fastTreeJoin_summand hK hu i x y).2

/-- Joining two ordered slots preserves componentwise square integrability. -/
theorem FastTreeRegular.join {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+2)} (hu : FastTreeL2 u) : FastTreeL2 (fastTreeJoin K u) := by
  intro i
  unfold fastTreeJoin
  exact memLp_finsetSum Finset.univ fun x _ =>
    memLp_finsetSum Finset.univ fun y _ => (fastTreeJoin_summand hK hu i x y).1

end QG.Scalar.Scattering
