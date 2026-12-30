import QG.Scalar.Geometry.Spacetime.NormalGaussVariation

/-! The Jacobi equation for the angular derivatives of the original affine rays. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply unit_expansion)
open private connectionAlong_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

private def connectionDerivative (g : Metric4) (p d v w : Four) (a : Index) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fun x => connection g x a i j) p d * at4 v i * at4 w j

private theorem connectionDerivative_eq (g : Metric4) (p d v w : Four) (a : Index) :
    connectionDerivative g p d v w a =
      ∑ i, ∑ j, ∑ k, d4 (fun x => connection g x a i j) k p *
        at4 d k * at4 v i * at4 w j := by
  simp only [connectionDerivative]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← unit_expansion d, map_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_smul, smul_eq_mul, d4]
  ring

private theorem hasDerivAt_connection_entry {g : Metric4} {u v w : ℝ → Four}
    {du dv dw : Four} {t : ℝ} (hu : HasDerivAt u du t)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t)
    (hg : ∀ a i j, DifferentiableAt ℝ (fun x => connection g x a i j) (u t)) (a : Index) :
    HasDerivAt (fun s => at4 (connectionAlong g (u s) (v s) (w s)) a)
      (connectionDerivative g (u t) du (v t) (w t) a +
        at4 (connectionAlong g (u t) dv (w t)) a +
        at4 (connectionAlong g (u t) (v t) dw) a) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((hg a i j).hasFDerivAt.comp_hasDerivAt t hu).mul
        ((coordinate i).hasFDerivAt.comp_hasDerivAt t hv)).mul
        ((coordinate j).hasFDerivAt.comp_hasDerivAt t hw)))
  simp only [Function.comp_apply, Pi.mul_apply, coordinate_apply] at h
  simp_rw [connectionAlong_entries]
  refine h.congr_deriv ?_
  simp only [connectionDerivative,add_mul,Finset.sum_add_distrib]

private theorem coordinate_add (v w : Four) (a : Index) :
    at4 (v+w) a = at4 v a + at4 w a := by simp only [← coordinate_apply, map_add]

private theorem coordinate_neg (v : Four) (a : Index) : at4 (-v) a = -at4 v a := by
  simp only [← coordinate_apply, map_neg]

private theorem connectionAlong_add_right (g : Metric4) (p v x y : Four) (a : Index) :
    at4 (connectionAlong g p v (x+y)) a =
      at4 (connectionAlong g p v x) a + at4 (connectionAlong g p v y) a := by
  simp only [connectionAlong_entries, coordinate_add, mul_add, Finset.sum_add_distrib]

private theorem connectionAlong_neg_right (g : Metric4) (p v w : Four) (a : Index) :
    at4 (connectionAlong g p v (-w)) a = -at4 (connectionAlong g p v w) a := by
  simp only [connectionAlong_entries, coordinate_neg, mul_neg, Finset.sum_neg_distrib]

/-- The curvature with slots ordered as (R(k,j)k). -/
def affineTidalEntry (g : Metric4) (p k j : Four) (a : Index) : ℝ :=
  ∑ b, ∑ i, ∑ l, riemann g p a b i l * at4 k b * at4 k i * at4 j l

set_option maxHeartbeats 1400000 in
private theorem affineTidalEntry_eq (g : Metric4) (p k j : Four) (a : Index) :
    affineTidalEntry g p k j a =
      connectionDerivative g p k j k a - connectionDerivative g p j k k a +
        at4 (connectionAlong g p k (connectionAlong g p j k)) a -
        at4 (connectionAlong g p j (connectionAlong g p k k)) a := by
  simp only [affineTidalEntry, riemann, connectionDerivative_eq, connectionAlong_entries,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  set_option maxRecDepth 8000 in
  simp only [Fin.sum_univ_four]
  ring


/-- Angular differentiation of the affinely parametrized geodesic equation gives the
covariant Jacobi equation with the original curvature. -/
theorem affineJacobi_variation {g : Metric4} {I J : Set ℝ} {X V : ℝ × ℝ → Four}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hX : ContDiffOn ℝ 2 X (I ×ˢ J)) (hV : ContDiffOn ℝ 2 V (I ×ˢ J))
    (hVel : ∀ s ∈ I, ∀ t ∈ J, HasDerivAt (fun r => X (s,r)) (V (s,t)) t)
    (hAcc : ∀ s ∈ I, ∀ t ∈ J, HasDerivAt (fun r => V (s,r))
      (-connectionAlong g (X (s,t)) (V (s,t)) (V (s,t))) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ J)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun x => connection g x a i j) (X (s,t)))
    (a : Index) :
    let j := fun r => fderiv ℝ X (s,r) (1,0)
    let k := fun r => V (s,r)
    let b := fun r => fderiv ℝ V (s,r) (1,0) + connectionAlong g (X (s,r)) (j r) (k r)
    HasDerivAt (fun r => at4 (b r) a)
      (affineTidalEntry g (X (s,t)) (k t) (j t) a -
        at4 (connectionAlong g (X (s,t)) (k t) (b t)) a) t := by
  intro j k b
  let A (z : ℝ × ℝ) := -connectionAlong g (X z) (V z) (V z)
  let p := X (s,t)
  let L := fderiv ℝ V (s,t) (1,0)
  let k₀ := k t
  let j₀ := j t
  have hj : HasDerivAt j L t :=
    QG.Scalar.Geometry.hasDerivAt_positionVariation hI hJ hX hVel hs ht
  have hK : HasDerivAt k (-connectionAlong g p k₀ k₀) t := hAcc s hs t ht
  have hL := QG.Scalar.Geometry.hasDerivAt_positionVariation (V := A) hI hJ hV hAcc hs ht
  have hAng : HasDerivAt (fun q : ℝ => (q,t)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hPoint : (s,t) ∈ I ×ˢ J := ⟨hs,ht⟩
  have hOpen := hI.prod hJ
  have hDX := (hX.contDiffAt (hOpen.mem_nhds hPoint)).differentiableAt (by norm_num)
  have hDV := (hV.contDiffAt (hOpen.mem_nhds hPoint)).differentiableAt (by norm_num)
  have hAeq : A =ᶠ[𝓝 (s,t)] fun z => fderiv ℝ V z (0,1) := by
    filter_upwards [hOpen.mem_nhds hPoint] with z hz
    have hAt := (hV.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by norm_num)
    have hTime : HasDerivAt (fun r : ℝ => (z.1,r)) (0,1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hAcc z.1 hz.1 z.2 hz.2).unique (hAt.hasFDerivAt.comp_hasDerivAt z.2 hTime)
  have hAD : DifferentiableAt ℝ A (s,t) := by
    have h := (hV.contDiffAt (hOpen.mem_nhds hPoint)).fderiv_right (m := 1) (by norm_num)
    exact ((h.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hAeq
  have hAngNeg := (hasDerivAt_connection_entry (hDX.hasFDerivAt.comp_hasDerivAt s hAng)
    (hDV.hasFDerivAt.comp_hasDerivAt s hAng) (hDV.hasFDerivAt.comp_hasDerivAt s hAng) hΓ a).neg
  have hAngA := ((coordinate a).hasFDerivAt.comp_hasDerivAt s
    (hAD.hasFDerivAt.comp_hasDerivAt s hAng))
  simp only [Function.comp_def, coordinate_apply] at hAngA
  have hValue : at4 (fderiv ℝ A (s,t) (1,0)) a =
      -(connectionDerivative g p j₀ k₀ k₀ a +
        at4 (connectionAlong g p L k₀) a + at4 (connectionAlong g p k₀ L) a) := by
    change HasDerivAt (fun q => at4 (A (q,t)) a) _ s at hAngA
    exact hAngA.unique (by
      change HasDerivAt (fun q => -(at4 (connectionAlong g (X (q,t)) (V (q,t)) (V (q,t))) a)) _ s at hAngNeg
      simpa only [A, coordinate_neg, Function.comp_def, p, j₀, k₀, L, j, k] using hAngNeg)
  have hTerm := hasDerivAt_connection_entry (hVel s hs t ht) hj hK hΓ a
  have hCoord := (coordinate a).hasFDerivAt.comp_hasDerivAt t hL
  simp only [Function.comp_def, coordinate_apply, hValue] at hCoord
  change HasDerivAt (fun r => at4 (fderiv ℝ V (s,r) (1,0)) a) _ t at hCoord
  have hEq : (fun r => at4 (b r) a) =ᶠ[𝓝 t] fun r =>
      at4 (fderiv ℝ V (s,r) (1,0)) a +
        at4 (connectionAlong g (X (s,r)) (j r) (k r)) a :=
    Filter.Eventually.of_forall fun r => coordinate_add _ _ _
  have hTotal := (hCoord.add hTerm).congr_of_eventuallyEq hEq
  refine hTotal.congr_deriv ?_
  rw [affineTidalEntry_eq, show b t = L + connectionAlong g p j₀ k₀ from rfl,
      connectionAlong_add_right,connectionAlong_neg_right]
  ring

end QG.Scalar.Laboratory
