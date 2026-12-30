import QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal
import QG.Scalar.Integration.Charts.ProperGaugeScalarMomentum

/-! Scalar momentum on a coordinate-deformed Einstein–scalar slice. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge QG.Scalar.Integration
open QG.Geometry (divergence)
open QG.Geometry.Hamiltonian (scalarFlow)
open QG.Scalar.Geometry.ADM (scalarCurrent scalarCurrent_divergence scalarCurrent_differentiableAt d4_space)
open private affineGaugeChart_joint from QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter

set_option maxHeartbeats 800000

/-- The geometric scalar momentum of the affine point change has the
canonical generator rate on the fixed slice. -/
theorem hasDerivAt_affineGauge_scalarPi {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t : ℝ} {r : Space3} (hr : (t,r) ∈ S)
    (c : Constants) (hEin : fieldEq c B.1 B.2 (t,r) = 0) :
    HasDerivAt (fun a => scalarPi (pullMetric (affineGaugeMap X a) B.1,
      B.2 ∘ affineGaugeMap X a) (t,r))
      ((sliceGenerator c (sliceData c B t) (gaugeSmearingAt B X t)).2.2.2 r) 0 := by
  let p : Four := (t,r)
  let F (a : ℝ) := affineGaugeMap X a
  let K (a : ℝ) : Development := (pullMetric (F a) B.1, B.2 ∘ F a)
  let A (a : ℝ) := jacobian (F a) p
  let D := jacobian X p
  let J := scalarCurrent B.1 B.2
  let C (a : ℝ) (i : Index) := J i (F a p)
  let V (i : Index) := fderiv ℝ (J i) p (X p)
  let W (i : Axis) (y : Space3) := (X (t,y)).1 * J i.succ (t,y) - (X (t,y)).2 i * J 0 (t,y)
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hr
  have hX₀ := (hX.contDiffAt hNear).differentiableAt (by simp)
  have hAeq (a : ℝ) : A a = 1 + a • D := by
    apply Matrix.ext
    intro i j
    exact jacobian_affineGaugeMap hX₀ a i j
  have hA₀ : A 0 = 1 := by rw [hAeq, zero_smul, add_zero]
  have hA : HasDerivAt (fun a => A a) D 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (1 : Tensor)
    simp only [id_eq, one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall hAeq)
  have hg₁ : DifferentiableAt ℝ B.1 p :=
    (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr
      (fun i j => (hB.metric i j 1).contDiffAt hNear)).differentiableAt_one
  have hSg := hB.signature p hr
  have hφ := (hB.scalar 2).contDiffAt hNear
  have hJ (i : Index) : DifferentiableAt ℝ (J i) p :=
    scalarCurrent_differentiableAt hg₁ hSg.2.2 hφ i
  have hC (i : Index) : HasDerivAt (fun a => C a i) (V i) 0 :=
    (hJ i).hasFDerivAt.comp_hasDerivAt_of_eq 0 (affineGaugeMap_hasDerivAt X p)
      (affineGaugeMap_zero X p).symm
  have hdet := ProperGauge.determinant_replacement_rate hA hA₀ hC
  have hC₀ (i : Index) : C 0 i = J i p := by simp only [C,F,affineGaugeMap_zero]
  have hPart (a : Index) (i : Axis) :
      D a i.succ = partialD (fun y => at4 (X (t,y)) a) i r := by
    have hCoord := (coordinate a).hasFDerivAt.comp p hX₀.hasFDerivAt
    have he := (d4_coord hX₀ a i.succ).symm.trans (d4_space hCoord.differentiableAt i)
    simpa only [Function.comp_def, coordinate_apply] using he
  have hRate : D.trace * C 0 0 + (V 0 - (D *ᵥ C 0) 0) =
      V 0 + J 0 p * (∑ i : Axis, partialD (fun y => (X (t,y)).2 i) i r) -
        ∑ i : Axis, J i.succ p * partialD (fun y => (X (t,y)).1) i r := by
    have hTr : D.trace = D 0 0 + ∑ i : Axis, D i.succ i.succ := Fin.sum_univ_succ _
    have hMv : (D *ᵥ C 0) 0 = D 0 0 * C 0 0 + ∑ i : Axis, D 0 i.succ * C 0 i.succ :=
      Fin.sum_univ_succ _
    rw [hTr,hMv]
    simp only [hC₀,hPart,at4,Fin.cases_zero,Fin.cases_succ]
    have hSum : (∑ i : Axis, partialD (fun y => (X (t,y)).1) i r * J i.succ p) =
        ∑ i : Axis, J i.succ p * partialD (fun y => (X (t,y)).1) i r :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hSum]
    ring
  rw [hRate] at hdet
  have hPosJ : ∀ᶠ a : ℝ in 𝓝 0, 0 < (A a).det :=
    (continuous_id.matrix_det.continuousAt.comp hA.continuousAt).eventually
      (Ioi_mem_nhds (show 0 < (A 0).det by rw [hA₀, Matrix.det_one]; exact one_pos))
  have hImg : ∀ᶠ a : ℝ in 𝓝 0, F a p ∈ S := by
    have h := (affineGaugeMap_hasDerivAt X p).continuousAt
    have hp : F 0 p ∈ S := by simpa only [F,affineGaugeMap_zero] using hr
    exact h.eventually (hS.mem_nhds hp)
  have hDiff (a : ℝ) : DifferentiableAt ℝ (F a) p :=
    differentiableAt_id.add (hX₀.const_smul a)
  have hg₀ : (K 0).1 p = B.1 p := by
    change (A 0)ᵀ * B.1 (F 0 p) * A 0 = B.1 p
    rw [hA₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [F,affineGaugeMap_zero]
  obtain ⟨hg,_,_⟩ := affineGaugeChart_joint hS hB hX (z := (0,p)) hr
    (by simpa only [affineGaugeMap_zero] using hr)
  have hCont (i j : Axis) : ContinuousAt (fun a => spatialBlock ((K a).1 p) i j) 0 :=
    (hg 1 i.succ j.succ).continuousAt.comp' (f := fun a : ℝ => (a,p))
      (show ContinuousAt (fun a : ℝ => (a,p)) 0 from
        (continuous_id.prodMk continuous_const).continuousAt)
  have hSym (a : ℝ) (ha : F a p ∈ S) : ((K a).1 p).IsSymm := by
    change ((A a)ᵀ * B.1 (F a p) * A a)ᵀ = (A a)ᵀ * B.1 (F a p) * A a
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (hB.signature _ ha).1.eq, Matrix.mul_assoc]
  have hPos : ∀ᶠ a : ℝ in 𝓝 0, (spatialBlock ((K a).1 p)).PosDef :=
    posDef_of_eventually_symmetric hCont
      (hImg.mono fun a ha => (hSym a ha).submatrix Fin.succ) (hg₀.symm ▸ hSg.2.1)
  have hGerm : (fun a => scalarPi (K a) p) =ᶠ[𝓝 0]
      fun a => -((A a).updateCol 0 (C a)).det := by
    filter_upwards [hPosJ,hImg,hPos] with a hja ha hpa
    have hTarget := hB.signature _ ha
    have hNeg : ((K a).1 p).det < 0 := by
      change ((A a)ᵀ * B.1 (F a p) * A a).det < 0
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hja hTarget.2.2) hja
    have hGrad : (fun k => d4 (K a).2 k p) = (A a)ᵀ *ᵥ (fun k => d4 B.2 k (F a p)) := by
      have hφ' := ((hB.scalar 1).contDiffAt (hS.mem_nhds ha)).differentiableAt_one
      funext k
      change d4 (B.2 ∘ F a) k p = _
      rw [d4_chain hφ' (hDiff a)]
      rfl
    have he := ProperGauge.scalarCurrent_time_eq_det (k := (K a).1) hja hTarget.2.2 rfl hGrad
    rw [(scalarCurrent_split_at (K a) p (hSym a ha) hpa hNeg).1] at he
    exact neg_eq_iff_eq_neg.mp he
  have hBox : box B.1 B.2 p = 0 := congrArg Prod.snd hEin
  have hDiv : ∑ i, d4 (J i) i p = 0 := by
    simpa only [J,hBox,mul_zero] using
      scalarCurrent_divergence hg₁ hSg.2.2 (hNear.mono fun q hq => (hB.signature q hq).1) hφ
  have hXr : DifferentiableAt ℝ (fun y : Space3 => X (t,y)) r :=
    hX₀.comp r ((hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)).differentiableAt
  have hResult := (hdet.neg.congr_of_eventuallyEq hGerm).congr_deriv
    (negative_timeCurrent_variation_eq_divergence hJ hXr hDiv)
  let L := sliceData c B t
  let m := gaugeSmearingAt B X t
  have hFlow (i : Axis) : W i =ᶠ[𝓝 r]
      scalarFlow ((sliceFields c L).metric c slicePotentials) (sliceFields c L) m.u m.Y i := by
    have hNear' : ∀ᶠ y in 𝓝 r, (t,y) ∈ S :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hNear
    filter_upwards [hNear'] with y hy
    have hS' := hB.signature (t,y) hy
    have hSplit := scalarCurrent_split_at B (t,y) hS'.1 hS'.2.1 hS'.2.2
    have hΦ := ((hB.scalar 1).contDiffAt (hS.mem_nhds hy)).differentiableAt_one
    have hΦD (j : Axis) := d4_space hΦ j
    simp only [W,J,hSplit.1,hSplit.2,scalarFlow,sliceFields_metric,m,gaugeSmearingAt]
    change _ = _ * (∑ j, QG.Geometry.densInv L.1 y i j * partialD L.2.2.1 j y) + _ * L.2.2.2 y
    have hΦeq : L.2.2.1 = fun y => B.2 (t,y) := rfl
    simp only [hΦeq, ← hΦD]
    change _ = _ * (∑ j, QG.Geometry.densInv (fun y => spatialBlock (B.1 (t,y))) y i j *
      d4 B.2 j.succ (t,y)) + _ * scalarPi B (t,y)
    ring
  have hDivEq : divergence W r =
      (sliceGenerator c L m).2.2.2 r := by
    change divergence W r =
      divergence (scalarFlow ((sliceFields c L).metric c slicePotentials)
        (sliceFields c L) m.u m.Y) r
    unfold divergence
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun A : Space3 →L[ℝ] ℝ => A (axis i)) (hFlow i).fderiv_eq
  exact hResult.congr_deriv hDivEq

end QG.Scalar.Fields
