import QG.Scalar.Fields.Peierls.WaitAffineRegularity
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import QG.Scalar.Fields.Slices.ADMWaitSupport

/-! The Euler derivative on the difference of the two causal directions. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private parameterCoordinate_smooth d4_eq_parameterCoordinate parameter_det_smooth
  parameter_inv_smooth parameter_connection_smooth parameter_ricci_smooth
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private metricSmooth_of_entries from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance

set_option maxHeartbeats 1200000

private abbrev Param := (ℝ × ℝ) × Four

private theorem eulerSmooth {U : Set Param} (hU : IsOpen U) {G : Param → Tensor}
    {Φ : Param → ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hD : ∀ z ∈ U, (G z).det ≠ 0) (c : Constants)
    {z : Param} (hz : z ∈ U) : DifferentiableAt ℝ
      (fun z : Param => fieldEq c (fun q => G (z.1,q)) (fun q => Φ (z.1,q)) z.2) z := by
  let R (z : Param) := ricci (fun q => G (z.1,q)) z.2
  let D (i : Index) (z : Param) := d4 (fun q => Φ (z.1,q)) i z.2
  let B (z : Param) := (G z)⁻¹
  have hR (i j : Index) : ContDiffOn ℝ ∞ (fun z => R z i j) U :=
    parameter_ricci_smooth hU hG hD i j
  have hB (i j : Index) : ContDiffOn ℝ ∞ (fun z => B z i j) U :=
    parameter_inv_smooth hG hD i j
  have hDer {f : Param → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Index) :
      ContDiffOn ℝ ∞ (fun z : Param => d4 (fun q => f (z.1,q)) i z.2) U :=
    (parameterCoordinate_smooth hU hf i).congr fun _ hz => d4_eq_parameterCoordinate hU hf hz i
  have h₁ (i : Index) : ContDiffOn ℝ ∞ (D i) U := hDer hΦ i
  have h₂ : ContDiffOn ℝ ∞
      (fun z : Param => box (fun q => G (z.1,q)) (fun q => Φ (z.1,q)) z.2) U := by
    unfold box
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hB i j).mul ((hDer (h₁ j) i).sub (ContDiffOn.sum fun k _ =>
        (parameter_connection_smooth hU hG hD k i j).mul (h₁ k)))
  let T (z : Param) := Matrix.of fun i j => D i z * D j z
  have hT (i j : Index) : ContDiffOn ℝ ∞ (fun z => T z i j) U := (h₁ i).mul (h₁ j)
  have hTrace {M : Param → Tensor}
      (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) :
      ContDiffOn ℝ ∞ (fun z => contract (B z) (M z)) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hB i j).mul (hM i j)
  have hAdj {M : Param → Tensor}
      (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) (i j : Index) :
      ContDiffOn ℝ ∞ (fun z => traceAdjust (G z) (M z) i j) U :=
    (hM i j).sub (((hTrace hM).div_const 2).mul (hG i j))
  let L (z : Param) := (-c.gamma⁻¹) • traceAdjust (G z) (R z) +
    (2 : ℝ)⁻¹ • traceAdjust (G z) (T z)
  have hL (i j : Index) : ContDiffOn ℝ ∞ (fun z => L z i j) U :=
    (contDiffOn_const.mul (hAdj hR i j)).add (contDiffOn_const.mul (hAdj hT i j))
  have hM (i j : Index) : ContDiffOn ℝ ∞ (fun z => (B z * L z * B z) i j) U := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hB i l).mul (hL l k)).mul (hB k j)
  let E : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hMat : ContDiffOn ℝ ∞ (fun z => B z * L z * B z) U := by
    exact E.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hM i))
  exact (((hMat.prodMk h₂).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- On the open set of invertible background metrics the affine Euler
derivative is additive in the two achieved field directions. -/
theorem hasDerivAt_fieldEq_sub {c : Constants} {S : Set Four} (hS : IsOpen S)
    {g : Metric4} {φ : Function4} {U V : Source}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => U.1 q i j) S) (hU : ContDiffOn ℝ ∞ U.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => V.1 q i j) S) (hV : ContDiffOn ℝ ∞ V.2 S)
    {p : Four} (hp : p ∈ S) (hdet : (g p).det ≠ 0) {A B : Tensor × ℝ}
    (hA : HasDerivAt (fun s : ℝ => fieldEq c (g + s • U.1) (φ + s • U.2) p) A 0)
    (hB : HasDerivAt (fun s : ℝ => fieldEq c (g + s • V.1) (φ + s • V.2) p) B 0) :
    HasDerivAt (fun s : ℝ => fieldEq c (g + s • (U - V).1) (φ + s • (U - V).2) p) (A-B) 0 := by
  let O : Set Param := Prod.snd ⁻¹' S
  have hO : IsOpen O := hS.preimage continuous_snd
  have hMaps : MapsTo Prod.snd O S := fun _ h => h
  let M (z : Param) := g z.2 + z.1.1 • U.1 z.2 + z.1.2 • V.1 z.2
  let F (z : Param) := φ z.2 + z.1.1 * U.2 z.2 + z.1.2 * V.2 z.2
  have hM (i j : Index) : ContDiffOn ℝ ∞ (fun z => M z i j) O :=
    (((hg i j).comp contDiff_snd.contDiffOn hMaps).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn hMaps))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul ((hv i j).comp contDiff_snd.contDiffOn hMaps))
  have hF : ContDiffOn ℝ ∞ F O :=
    ((hφ.comp contDiff_snd.contDiffOn hMaps).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul (hU.comp contDiff_snd.contDiffOn hMaps))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul (hV.comp contDiff_snd.contDiffOn hMaps))
  let P := O ∩ (fun z => (M z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hP : IsOpen P := (parameter_det_smooth hM).continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hIn : (0,p) ∈ P := ⟨hp,by simpa [M] using hdet⟩
  let H (s : ℝ × ℝ) :=
    fieldEq c (fun q => M (s,q)) (fun q => F (s,q)) p
  let E (z : Param) := fieldEq c (fun q => M (z.1,q)) (fun q => F (z.1,q)) z.2
  let Z (s : ℝ × ℝ) : Param := (s,p)
  have hZ : DifferentiableAt ℝ Z 0 := differentiableAt_id.prodMk (differentiableAt_const p)
  have hEs : DifferentiableAt ℝ E (Z 0) :=
    eulerSmooth hP (fun i j => (hM i j).mono inter_subset_left) (hF.mono inter_subset_left)
      (fun _ hz => hz.2) c hIn
  have hHs : DifferentiableAt ℝ H 0 := hEs.comp (0 : ℝ × ℝ) hZ
  have hL := hHs.hasFDerivAt
  have hU₀ : HasDerivAt (fun s : ℝ => H (s,0)) A 0 := by
    have he : (fun s : ℝ => H (s,0)) = fun s => fieldEq c (g + s • U.1) (φ + s • U.2) p := by
      funext s
      simp only [H,M,F,zero_smul,zero_mul,add_zero,Pi.add_def,Pi.smul_def,smul_eq_mul]
    exact he.symm ▸ hA
  have hV₀ : HasDerivAt (fun s : ℝ => H (0,s)) B 0 := by
    have he : (fun s : ℝ => H (0,s)) = fun s => fieldEq c (g + s • V.1) (φ + s • V.2) p := by
      funext s
      simp only [H,M,F,zero_smul,zero_mul,add_zero,Pi.add_def,Pi.smul_def,smul_eq_mul]
    exact he.symm ▸ hB
  have hE₁ : HasDerivAt (fun s : ℝ => (s,0)) ((1,0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hE₂ : HasDerivAt (fun s : ℝ => (0,s)) ((0,1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
  have hA₀ : fderiv ℝ H 0 (1,0) = A :=
    (hL.comp_hasDerivAt_of_eq 0 hE₁ rfl).unique hU₀
  have hB₀ : fderiv ℝ H 0 (0,1) = B :=
    (hL.comp_hasDerivAt_of_eq 0 hE₂ rfl).unique hV₀
  have hDir : HasDerivAt (fun s : ℝ => (s,-s)) ((1,-1) : ℝ × ℝ) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_id' 0).neg
  have hRes := hL.comp_hasDerivAt_of_eq 0 hDir (Prod.ext rfl (by simp))
  change HasDerivAt (fun s : ℝ => H (s,-s)) (fderiv ℝ H 0 (1,-1)) 0 at hRes
  rw [show ((1,-1) : ℝ × ℝ) = (1,0) - (0,1) by simp, map_sub, hA₀, hB₀] at hRes
  apply hRes.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    change fieldEq c (fun q => g q + s • (U.1 q - V.1 q))
      (fun q => φ q + s * (U.2 q - V.2 q)) p =
      fieldEq c (fun q => g q + s • U.1 q + (-s) • V.1 q)
        (fun q => φ q + s * U.2 q + (-s) * V.2 q) p
    simp only [smul_sub,mul_sub]
    simp only [neg_smul,neg_mul,sub_eq_add_neg,add_assoc]

/-- Every smooth gauge correction of the causal Green difference solves
the homogeneous Euler equation on the same open signed wait. -/
theorem wait_causalDifference_movePoints_homogeneous {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    {X : Four → Four} (hX : ContDiffOn ℝ ∞ X (interior d i ×ˢ univ)) :
    let I := interior d i
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) X
    ∀ p : Four, p.1 ∈ I → HasDerivAt (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0 := by
  intro I g φ W p hp
  let S := I ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hM {f : Metric4} (hf : ContDiffOn ℝ ∞ f (Prod.fst ⁻¹' I)) (i j : Index) :
      ContDiffOn ℝ ∞ (fun q => f q i j) S := by
    have h := hf.mono (fun _ hq => hq.1 : S ⊆ Prod.fst ⁻¹' I)
    intro q hq
    exact (contDiffAt_metric_iff.mp (h.contDiffAt (hS.mem_nhds hq)) i j).contDiffWithinAt
  have hrM := hM (contDiffOn_infty.mpr fun n => (hr.1 n).1)
  have haM := hM (contDiffOn_infty.mpr fun n => (ha.1 n).1)
  have hrφ : ContDiffOn ℝ ∞ ret.2 S := contDiffOn_infty.mpr fun n =>
    (hr.1 n).2.mono fun _ hq => hq.1
  have haφ : ContDiffOn ℝ ∞ adv.2 S := contDiffOn_infty.mpr fun n =>
    (ha.1 n).2.mono fun _ hq => hq.1
  have hG := fun j k => waitWaveCoefficient_smooth e hd hi (.metric j k)
  have hφ := waitWaveCoefficient_smooth e hd hi .scalar
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  have hDiff := hasDerivAt_fieldEq_sub hS hG hφ hrM hrφ haM haφ
    (p := p) ⟨hp,mem_univ _⟩ (hreg p hp).2.ne (hr.2 p hp).2.1 (ha.2 p hp).2.1
  rw [sub_self] at hDiff
  exact openMetric_movePoints_Euler hS hG hφ
    (V := ret - adv) (fun j k => (hrM j k).sub (haM j k)) (hrφ.sub haφ) hX
    (fun q hq => (hreg q hq.1).1) (fun q hq => (hr.2 q hq.1).1.sub (ha.2 q hq.1).1)
    (fun q hq => isUnit_iff_ne_zero.mpr (hreg q hq.1).2.ne)
    (fun q hq => wait_fieldEq_interior e hd hi hq.1) ⟨hp,mem_univ _⟩ hDiff

end QG.Scalar.Fields
