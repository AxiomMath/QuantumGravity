import QG.Scalar.Fields.Peierls.WaitGaugeEulerTransport
import QG.Scalar.Fields.Peierls.WaitGaugeOffshell
import QG.Scalar.Fields.Peierls.WaitGaugePullbackTangent
import QG.Scalar.Fields.Peierls.WaitEulerParameterJets
import QG.Scalar.Fields.Peierls.WaitWaveCoefficients
import QG.Scalar.Fields.Slices.WaitSourceWard

/-! Linearized Einstein–scalar Euler covariance on the open signed wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

set_option maxHeartbeats 1000000

private abbrev Param := ℝ × Four

private theorem det_smooth {O : Set Param} {G : Param → Tensor}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) O) :
    ContDiffOn ℝ ∞ (fun z => (G z).det) O := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem metricSmooth_of_entries {S : Set Four} (hS : IsOpen S) {g : Metric4}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S) : ContDiffOn ℝ ∞ g S := by
  intro q hq
  exact (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr
    fun i j => (hg i j).contDiffAt (hS.mem_nhds hq)).contDiffWithinAt

private theorem d4_coordinate_of_smooth {S : Set Four} (hS : IsOpen S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) (i j : Index) : ContDiffOn ℝ ∞ (fun q => jacobian X q i j) S := by
  have hcoord : ContDiffOn ℝ ∞ (fun q => coordinate i (X q)) S := (coordinate i).contDiff.comp_contDiffOn hX
  exact (contDiffOn_d4_of_isOpen hS hcoord j).congr fun q hq =>
    (d4_coord ((hX.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)) i j).symm

private theorem lie_entry_smooth {S : Set Four} (hS : IsOpen S) {g : Metric4} {X : Four → Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S) (hX : ContDiffOn ℝ ∞ X S)
    (i j : Index) : ContDiffOn ℝ ∞ (fun q => Null.lie g X q i j) S := by
  have hcoord (k : Index) : ContDiffOn ℝ ∞ (fun q => at4 (X q) k) S :=
    ((coordinate k).contDiff.comp_contDiffOn hX).congr
      fun q _ => (coordinate_apply k (X q)).symm
  simp only [Null.lie, Matrix.of_apply]
  exact ContDiffOn.sum fun k _ =>
    (((hcoord k).mul (contDiffOn_d4_of_isOpen hS (hg i j) k)).add
      ((hg k j).mul (contDiffOn_d4_of_isOpen hS (hcoord k) i))).add
        ((hg i k).mul (contDiffOn_d4_of_isOpen hS (hcoord k) j))

/-- A smooth infinitesimal point change preserves the inhomogeneous Euler
linearization at an Einstein–scalar background, including its source sign. -/
theorem openMetric_movePoints_Euler {c : Constants} {S : Set Four} (hS : IsOpen S)
    {g : Metric4} {φ : Function4} {V : Source} {X : Four → Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hV : ∀ i j, ContDiffOn ℝ ∞ (fun q => V.1 q i j) S) (hψ : ContDiffOn ℝ ∞ V.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hs : ∀ q ∈ S, (g q).IsSymm)
    (hVs : ∀ q ∈ S, (V.1 q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hzero : ∀ q ∈ S, fieldEq c g φ q = 0) {p : Four} (hp : p ∈ S) {D : Tensor × ℝ}
    (h : HasDerivAt (fun s : ℝ => fieldEq c (g+s • V.1) (φ+s • V.2) p) D 0) :
    let R := Null.movePoints g φ V X
    HasDerivAt (fun s : ℝ => fieldEq c (g+s • R.1) (φ+s • R.2) p) D 0 := by
  intro R
  let S₀ : Set Param := Prod.snd ⁻¹' S
  have hS₀ : IsOpen S₀ := hS.preimage continuous_snd
  have h₀ : (0,p) ∈ S₀ := hp
  have hToS : MapsTo Prod.snd S₀ S := fun _ hz => hz
  let χ := affineGaugeMap X
  let M (z : Param) := affineMetric g V.1 z.1 z.2
  let Ψ (z : Param) := affineScalar φ V.2 z.1 z.2
  have hM (i j : Index) : ContDiffOn ℝ ∞ (fun z => M z i j) S₀ :=
    ((hg i j).comp contDiff_snd.contDiffOn hToS).add
      (contDiff_fst.contDiffOn.mul ((hV i j).comp contDiff_snd.contDiffOn hToS))
  have hΨ : ContDiffOn ℝ ∞ Ψ S₀ :=
    (hφ.comp contDiff_snd.contDiffOn hToS).add (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn hToS))
  let B := S₀ ∩ (fun z => (M z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hB : IsOpen B := (det_smooth hM).continuousOn.isOpen_inter_preimage hS₀ isOpen_ne
  have hInB : (0,p) ∈ B :=
    ⟨h₀, by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, M, affineMetric_zero] using (hu p hp).ne_zero⟩
  have hMB (i j : Index) : ContDiffOn ℝ ∞ (fun z => M z i j) B := (hM i j).mono inter_subset_left
  have hΨB : ContDiffOn ℝ ∞ Ψ B := hΨ.mono inter_subset_left
  obtain ⟨hEM,hES⟩ := SameParameterTangent.euler_entries (c := c) (A := M) (B := M) (F := Ψ) (G := Ψ) hB
    (fun i j => SameParameterTangent.refl hB (hMB i j)) (SameParameterTangent.refl hB hΨB)
    (fun _ hz => hz.2) (fun _ hz => hz.2)
  let Y (z : Param) : Param := (z.1,χ z.1 z.2)
  have hχ : ContDiffOn ℝ ∞ (fun z : Param => χ z.1 z.2) S₀ :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul (hX.comp contDiff_snd.contDiffOn hToS))
  have hY : ContDiffOn ℝ ∞ Y S₀ := contDiff_fst.contDiffOn.prodMk hχ
  let W := S₀ ∩ Y ⁻¹' B
  have hW : IsOpen W := hY.continuousOn.isOpen_inter_preimage hS₀ hB
  have hInW : (0,p) ∈ W := ⟨h₀, by simpa only [Set.mem_preimage,Y,χ,affineGaugeMap_zero] using hInB⟩
  have hToB : MapsTo Y W B := fun _ hz => hz.2
  let J (z : Param) := jacobian (χ z.1) z.2
  have hdX (q : Four) (hq : q ∈ S) : DifferentiableAt ℝ X q :=
    (hX.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hJ (i j : Index) : ContDiffOn ℝ ∞ (fun z => J z i j) S₀ := by
    have h := (contDiffOn_const (c := (1 : Tensor) i j)).add (contDiff_fst.contDiffOn.mul
      ((d4_coordinate_of_smooth hS hX i j).comp contDiff_snd.contDiffOn hToS))
    exact h.congr fun z hz => jacobian_affineGaugeMap (hdX z.2 hz) z.1 i j
  have hJ₀ (q : Four) (hq : q ∈ S) : J (0,q) = 1 := by
    ext i j
    simp only [J, χ, jacobian_affineGaugeMap (hdX q hq), zero_mul, add_zero]
  let P (z : Param) := pullMetric (χ z.1) (affineMetric g V.1 z.1) z.2
  let Q (z : Param) := Ψ (Y z)
  have hY' : ContDiffOn ℝ ∞ Y W := hY.mono inter_subset_left
  have hJW (i j : Index) := (hJ i j).mono (inter_subset_left : W ⊆ S₀)
  have hP (i j : Index) : ContDiffOn ℝ ∞ (fun z => P z i j) W := by
    simp only [P,pullMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ =>
      (hJW b i).mul ((hMB b a).comp hY' hToB)).mul (hJW a j)
  have hQ : ContDiffOn ℝ ∞ Q W := hΨB.comp hY' hToB
  have hRmetric (i j : Index) : ContDiffOn ℝ ∞ (fun q => R.1 q i j) S :=
    (hV i j).add (lie_entry_smooth hS hg hX i j)
  have hRscalar : ContDiffOn ℝ ∞ R.2 S := hψ.add
    ((hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX)
  let N (z : Param) := affineMetric g R.1 z.1 z.2
  let Ω (z : Param) := affineScalar φ R.2 z.1 z.2
  have hN (i j : Index) : ContDiffOn ℝ ∞ (fun z => N z i j) S₀ :=
    ((hg i j).comp contDiff_snd.contDiffOn hToS).add
      (contDiff_fst.contDiffOn.mul ((hRmetric i j).comp contDiff_snd.contDiffOn hToS))
  have hΩ : ContDiffOn ℝ ∞ Ω S₀ :=
    (hφ.comp contDiff_snd.contDiffOn hToS).add
      (contDiff_fst.contDiffOn.mul (hRscalar.comp contDiff_snd.contDiffOn hToS))
  have hP₀ (q : Four) (hq : q ∈ S) : P (0,q) = g q := by
    change (J (0,q))ᵀ * affineMetric g V.1 0 (χ 0 q) * J (0,q) = _
    rw [hJ₀ q hq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, affineMetric_zero]
    simp only [χ,affineGaugeMap_zero]
  let Z := W ∩ (fun z => (P z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hZ : IsOpen Z := (det_smooth hP).continuousOn.isOpen_inter_preimage hW isOpen_ne
  let O := Z ∩ (fun z => (N z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hZS₀ : Z ⊆ S₀ := fun _ hz => hz.1.1
  have hO : IsOpen O := ((det_smooth hN).mono hZS₀).continuousOn.isOpen_inter_preimage hZ isOpen_ne
  have hOS₀ : O ⊆ S₀ := fun _ hz => hz.1.1.1
  have hOW : O ⊆ W := fun _ hz => hz.1.1
  have hInO : (0,p) ∈ O :=
    ⟨⟨hInW, by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hP₀ p hp] using (hu p hp).ne_zero⟩,
      by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, N,affineMetric_zero] using (hu p hp).ne_zero⟩
  have hMG (i j : Index) : SameParameterTangent O (fun z => P z i j) (fun z => N z i j) := by
    refine ⟨(hP i j).mono hOW, (hN i j).mono hOS₀, ?_, ?_⟩
    · intro q hq
      simp only [hP₀ q (hOS₀ hq), N, affineMetric_zero]
    · intro q hq
      have hqS : q ∈ S := hOS₀ hq
      refine ⟨R.1 q i j, affineGaugePullMetric_hasDerivAt (φ := φ) (V := V)
        (fun a b => ((hg a b).contDiffAt (hS.mem_nhds hqS)).differentiableAt (by simp))
        (fun a b => ((hV a b).contDiffAt (hS.mem_nhds hqS)).differentiableAt (by simp))
        (hdX q hqS) i j, ?_⟩
      change HasDerivAt (fun t : ℝ => g q i j + t * R.1 q i j) (R.1 q i j) 0
      exact hasDerivAt_affine_value (g q i j) (R.1 q i j)
  have hSG : SameParameterTangent O Q Ω := by
    refine ⟨hQ.mono hOW, hΩ.mono hOS₀, ?_, ?_⟩
    · intro q hq
      simp only [Q,Y,χ,Ψ,Ω,affineGaugeMap_zero,affineScalar_zero]
    · intro q hq
      have hqS : q ∈ S := hOS₀ hq
      have hΩrate : HasDerivAt (fun t => Ω (t,q)) (R.2 q) 0 := by
        change HasDerivAt (fun t : ℝ => φ q + t * R.2 q) (R.2 q) 0
        exact hasDerivAt_affine_value (φ q) (R.2 q)
      exact ⟨R.2 q, affineGaugePullScalar_hasDerivAt (g := g) (V := V)
        ((hφ.contDiffAt (hS.mem_nhds hqS)).differentiableAt (by simp))
        ((hψ.contDiffAt (hS.mem_nhds hqS)).differentiableAt (by simp)), hΩrate⟩
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), (s,p) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (hW.mem_nhds hInW)
  have hpath : ContinuousAt (fun s : ℝ => (s,p)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hdetJ : ContinuousAt (fun s : ℝ => (J (s,p)).det) 0 :=
    ContinuousAt.comp' (f := fun s : ℝ => (s,p)) (g := fun z : Param => (J z).det)
      ((det_smooth hJ).continuousOn.continuousAt (hS₀.mem_nhds h₀)) hpath
  have hdetNear : ∀ᶠ s in 𝓝 (0 : ℝ), (J (s,p)).det ≠ 0 :=
    hdetJ.eventually_ne (by simp [hJ₀ p hp])
  have hPull := hasDerivAt_pulled_affine_Euler (c := c) (g := g) (φ := φ) (V := V) (X := X) (hdX p hp)
    (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hzero q hq) h
    (fun i j => (((hEM i j).left.contDiffAt (hB.mem_nhds hInB)).differentiableAt (by simp)))
    ((hES.left.contDiffAt (hB.mem_nhds hInB)).differentiableAt (by simp)) (by
      filter_upwards [hnear,hdetNear] with s hsW hj
      have hχs : ContDiffOn ℝ ∞ (χ s) S := contDiffOn_id.add ((contDiffOn_const (c := s)).smul hX)
      have hgs : ContDiffOn ℝ ∞ (affineMetric g V.1 s) S :=
        (metricSmooth_of_entries hS hg).add ((contDiffOn_const (c := s)).smul (metricSmooth_of_entries hS hV))
      have hφs : ContDiffOn ℝ ∞ (affineScalar φ V.2 s) S := hφ.add ((contDiffOn_const (c := s)).mul hψ)
      have hsyms (q : Four) (hq : q ∈ S) : (affineMetric g V.1 s q)ᵀ = affineMetric g V.1 s q := by
        simp only [affineMetric,Matrix.transpose_add,Matrix.transpose_smul,(hs q hq).eq,(hVs q hq).eq]
      have hMoved : Y (s,p) ∈ B := hsW.2
      exact fieldEq_tensor_pullback_on hS hS hp (show χ s p ∈ S from hMoved.1)
        (hχs.of_le (by simp)) (hgs.of_le (by simp)) (hφs.of_le (by simp)) hsyms
        (isUnit_iff_ne_zero.mpr hj) (isUnit_iff_ne_zero.mpr hMoved.2))
  exact hasDerivAt_Euler_of_gauge_parameter_agreement hO hMG hSG
    (fun _ hz => hz.1.2) (fun _ hz => hz.2) hInO hPull

/-- On an actual signed wait the coordinate restoration preserves the source
`-J` for the action perturbation `+F_J`. -/
theorem actualWait_movePoints_negative_Euler {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {V J : Source} {X : Four → Four} (hV : ∀ a b, ContDiffOn ℝ ∞ (fun p => V.1 p a b) (interior d i ×ˢ univ))
    (hψ : ContDiffOn ℝ ∞ V.2 (interior d i ×ˢ univ))
    (hX : ContDiffOn ℝ ∞ X (interior d i ×ˢ univ))
    (hVs : ∀ p : Four, p.1 ∈ interior d i → (V.1 p).IsSymm)
    {p : Four} (hp : p.1 ∈ interior d i)
    (h : HasDerivAt (fun s : ℝ => fieldEq c (Canonical.waitMetric e d i + s • V.1)
      (Canonical.waitScalar e d i + s • V.2) p) (-J.1 p,-J.2 p) 0) :
    let R := Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) V X
    HasDerivAt (fun s : ℝ => fieldEq c (Canonical.waitMetric e d i + s • R.1)
      (Canonical.waitScalar e d i + s • R.2) p) (-J.1 p,-J.2 p) 0 := by
  have hI : IsOpen (interior d i) := by
    change IsOpen (Set.uIoo 0 (waitTime d i))
    rw [Set.uIoo_eq_union]
    exact isOpen_Ioo.union isOpen_Ioo
  obtain ⟨_,_,hs⟩ := actualWait_metric_regularity (e := e) hd hi
  exact openMetric_movePoints_Euler (hI.prod isOpen_univ)
    (fun a b => waitWaveCoefficient_smooth e hd hi (.metric a b))
    (waitWaveCoefficient_smooth e hd hi .scalar) hV hψ hX (fun q hq => (hs q hq.1).1)
    (fun q hq => hVs q hq.1) (fun q hq => isUnit_iff_ne_zero.mpr (hs q hq.1).2.ne)
    (fun q hq => wait_fieldEq_interior e hd hi hq.1) ⟨hp,mem_univ _⟩ h

end QG.Scalar.Fields
