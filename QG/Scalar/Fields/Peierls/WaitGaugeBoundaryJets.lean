import QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal
import QG.Scalar.Fields.Peierls.WaitBoundaryPairParameter
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import QG.Scalar.Fields.Peierls.WaitMomentumParameterJets

/-! Transfer the geometric momentum rates from a coordinate change to its
affine Lie tangent. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge QG.Scalar.Geometry.ADM QG.Scalar.Integration
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private affineGaugeChart_joint from QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private admSecondForm_kslice admInverseTime from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private det from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

set_option maxHeartbeats 800000

theorem boundaryGeometricMomentum_eq_densitized (c : Constants) (g : Metric4) (p : Four)
    (hs : (g p).IsSymm) (hp : (spatialBlock (g p)).PosDef) (hd : (g p).det < 0) :
    boundaryGeometricMomentum c g p = densitized c g p := by
  have hn : 0 < lapseOf (g p) := by
    have h := div_neg_of_pos_of_neg hp.det_pos hd
    rw [← admInverseTime (g p)] at h
    exact Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr h))
  have hSq : 0 < blockLapseSq (g p) := by
    have h := blockLapseSq_assemble (spatialBlock (g p)) (lapseOf (g p)) (shiftOf (g p)) hp
    rw [admAssemble_of_signature hs hp hd] at h
    rw [h]
    exact sq_pos_of_pos hn
  have hK : Matrix.of (secondForm (fun q => spatialBlock (g q)) (fun q => blockLapse (g q))
      (fun i q => shiftOf (g q) i) p) = Kslice g p := by
    apply Matrix.ext
    intro i j
    change secondForm (fun q => spatialBlock (g q)) (fun q => blockLapse (g q))
      (fun i q => shiftOf (g q) i) p i j = _
    have he := admSecondForm_kslice g p (hs.submatrix Fin.succ) i j
    simpa only [secondForm, lapseOf_eq_blockLapse hs hp hSq] using he
  have hInv : (spatialBlock (g p))⁻¹ᵀ = (spatialBlock (g p))⁻¹ :=
    (hs.submatrix Fin.succ).inv.eq
  simp only [boundaryGeometricMomentum, hK, densitized, legendreMomentum,
    QG.Geometry.dot3_trace, hInv]

private theorem lie_isSymm {g : Metric4} {X : Four → Four} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) : (Null.lie g X p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have h (k : Index) : d4 (fun q => g q i j) k p = d4 (fun q => g q j i) k p := by
    have he : (fun q => g q i j) =ᶠ[𝓝 p] (fun q => g q j i) := hg.mono fun q hq => hq.apply j i
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) he.fderiv_eq
  simp only [Null.lie, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [h, hg.self_of_nhds.apply k j, hg.self_of_nhds.apply i k]
  ring

/-- The affine tensor and scalar Lie variations have the same momentum
derivative as the exact pullback of the underlying development. -/
theorem affineLie_momentum_parameter_rates (c : Constants) {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {p : Four} (hp : p ∈ S) :
    let L (q : Four) := Null.lie B.1 X q
    let ψ (q : Four) := fderiv ℝ B.2 q (X q)
    (∀ i j, deriv (fun a => boundaryGeometricMomentum c (affineMetric B.1 L a) p i j) 0 =
      deriv (fun a => densitized c (pullMetric (affineGaugeMap X a) B.1) p i j) 0) ∧
      deriv (fun a => scalarPi (affineMetric B.1 L a, affineScalar B.2 ψ a) p) 0 =
        deriv (fun a => scalarPi (pullMetric (affineGaugeMap X a) B.1, B.2 ∘ affineGaugeMap X a) p) 0 := by
  intro L ψ
  let A (a : ℝ × Four) := pullMetric (affineGaugeMap X a.1) B.1 a.2
  let F (a : ℝ × Four) := B.2 (affineGaugeMap X a.1 a.2)
  let K (a : ℝ × Four) := affineMetric B.1 L a.1 a.2
  let G (a : ℝ × Four) := affineScalar B.2 ψ a.1 a.2
  let U := (univ : Set ℝ) ×ˢ S
  have hU : IsOpen U := isOpen_univ.prod hS
  have hpoint : (0,p) ∈ U := ⟨mem_univ _,hp⟩
  have hAff : ContDiffOn ℝ ∞ (fun z : ℝ × Four => affineGaugeMap X z.1 z.2) U :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      (hX.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
  let V := U ∩ (fun z : ℝ × Four => affineGaugeMap X z.1 z.2) ⁻¹' S
  have hV : IsOpen V := hAff.continuousOn.isOpen_inter_preimage hU hS
  have hpV : (0,p) ∈ V := ⟨hpoint,by simpa only [mem_preimage,affineGaugeMap_zero] using hp⟩
  have hA (i j : Index) : ContDiffOn ℝ ∞ (fun z => A z i j) V := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_infty.mpr fun n => (affineGaugeChart_joint hS hB hX hz.1.2 hz.2).1 n i j
  have hF : ContDiffOn ℝ ∞ F V := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_infty.mpr fun n => (affineGaugeChart_joint hS hB hX hz.1.2 hz.2).2.1 n
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => B.1 q i j) S :=
    contDiffOn_infty.mpr fun n => hB.metric i j n
  have hφ : ContDiffOn ℝ ∞ B.2 S := contDiffOn_infty.mpr hB.scalar
  have hK (i j : Index) : ContDiffOn ℝ ∞ (fun z => K z i j) V :=
    ((hg i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.1.2)).add
      (contDiff_fst.contDiffOn.mul
        ((lie_entry_smooth hS hg hX i j).comp contDiff_snd.contDiffOn (fun _ hz => hz.1.2)))
  have hG : ContDiffOn ℝ ∞ G V :=
    (hφ.comp contDiff_snd.contDiffOn (fun _ hz => hz.1.2)).add (contDiff_fst.contDiffOn.mul
      (((hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX).comp contDiff_snd.contDiffOn
        (fun _ hz => hz.1.2)))
  have hDiffX (q : Four) (hq : q ∈ S) : DifferentiableAt ℝ X q :=
    (hX.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hA₀ (q : Four) (hq : q ∈ S) : A (0,q) = B.1 q := by
    have hJ : jacobian (affineGaugeMap X 0) q = 1 := Matrix.ext fun i j => by
      rw [jacobian_affineGaugeMap (hDiffX q hq),zero_mul,add_zero]
    simp only [A,pullMetric,hJ,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,affineGaugeMap_zero]
  have hK₀ (q : Four) : K (0,q) = B.1 q := congrFun (affineMetric_zero B.1 L) q
  have hKsym : ∀ᶠ z in 𝓝 ((0 : ℝ),p), (K z).IsSymm := by
    filter_upwards [hV.mem_nhds hpV] with z hz
    have hNe : ∀ᶠ q in 𝓝 z.2, q ∈ S := hS.mem_nhds hz.1.2
    have hBsym := hNe.mono fun q hq => (hB.signature q hq).1
    have hLsym : (L z.2).IsSymm := lie_isSymm hBsym
    change (B.1 z.2 + z.1 • L z.2)ᵀ = _
    rw [Matrix.transpose_add,Matrix.transpose_smul,hBsym.self_of_nhds.eq,hLsym.eq]
    rfl
  have hOn (Z : (ℝ × Four) → Tensor)
      (hZ : ∀ i j, ContDiffOn ℝ ∞ (fun z => Z z i j) V) (hZ₀ : Z (0,p) = B.1 p) :
      ∀ᶠ z in 𝓝 ((0 : ℝ),p), 0 < (spatialBlock (Z z)).det ∧ (Z z).det < 0 := by
    have hs := hB.signature p hp
    have hD (i j : Index) := SameParameterTangent.refl hV (hZ i j)
    exact (((det fun (i j : Axis) => hD i.succ j.succ).left.contDiffAt (hV.mem_nhds hpV)).continuousAt.eventually
      (Ioi_mem_nhds (show 0 < (spatialBlock (Z (0,p))).det by rw [hZ₀]; exact hs.2.1.det_pos))).and
      (((det hD).left.contDiffAt (hV.mem_nhds hpV)).continuousAt.eventually
        (Iio_mem_nhds (show (Z (0,p)).det < 0 by rw [hZ₀]; exact hs.2.2)))
  have hKpos := posDef_of_eventually_symmetric (fun i j =>
    ((hK i.succ j.succ).contDiffAt (hV.mem_nhds hpV)).continuousAt)
    (hKsym.mono fun _ h => h.submatrix Fin.succ)
    (hK₀ p |>.symm ▸ (hB.signature p hp).2.1)
  have hV₀ : ∀ᶠ z in 𝓝 ((0 : ℝ),p), z ∈ V := hV.mem_nhds hpV
  obtain ⟨O,hOsub,hO,hpO⟩ := mem_nhds_iff.mp
    (hV₀.and ((hOn A hA (hA₀ p hp)).and
      ((hOn K hK (hK₀ p)).and (hKsym.and hKpos))))
  have hAV (i j : Index) : SameParameterTangent O (fun z => A z i j) (fun z => K z i j) := by
    refine ⟨(hA i j).mono (fun z hz => (hOsub hz).1),
      (hK i j).mono (fun z hz => (hOsub hz).1), ?_, ?_⟩
    · intro q hq
      rw [hA₀ q (hOsub hq).1.1.2,hK₀ q]
    · intro q hq
      have hqS := hS.mem_nhds (hOsub hq).1.1.2
      have hD := affineGaugePullMetric_hasDerivAt (g := B.1) (φ := B.2) (V := 0)
        (fun i j => ((hg i j).contDiffAt hqS).differentiableAt (by simp))
        (fun i j => differentiableAt_const _) (hDiffX q (hOsub hq).1.1.2) i j
      refine ⟨L q i j, ?_, ?_⟩
      · have hZero (a : ℝ) : affineMetric B.1 0 a = B.1 := by
          funext x
          simp only [affineMetric, Pi.zero_apply, smul_zero, add_zero]
        simpa only [A,L,Null.movePoints,Prod.fst_zero,hZero,Pi.zero_apply,zero_add] using hD
      · simpa only [K, affineMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          hasDerivAt_affine_value (B.1 q i j) (L q i j)
  have hFG : SameParameterTangent O F G := by
    refine ⟨hF.mono (fun z hz => (hOsub hz).1), hG.mono (fun z hz => (hOsub hz).1), ?_, ?_⟩
    · intro q hq
      simp only [F,G,affineGaugeMap_zero,affineScalar_zero]
    · intro q hq
      have hD := affineGaugePullScalar_hasDerivAt (g := B.1) (V := 0) (X := X)
        ((hφ.contDiffAt (hS.mem_nhds (hOsub hq).1.1.2)).differentiableAt (by simp))
        (differentiableAt_const _)
      refine ⟨ψ q, ?_, ?_⟩
      · simpa only [F,ψ,affineScalar,Null.movePoints,Prod.snd_zero,Pi.zero_apply,mul_zero,add_zero,zero_add] using hD
      · exact hasDerivAt_affine_value (B.2 q) (ψ q)
  have hMom := SameParameterTangent.momenta (c := c) (A := A) (B := K) hO hAV hFG
    (fun _ hz => (hOsub hz).2.1) (fun _ hz => (hOsub hz).2.2.1)
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,p) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds hpO)
  constructor
  · intro i j
    obtain ⟨d,hd,hk⟩ := (hMom.1 i j).rate p hpO
    have hk' : HasDerivAt (fun a => boundaryGeometricMomentum c (affineMetric B.1 L a) p i j)
        d 0 := hk.congr_of_eventuallyEq (hNear.mono fun a ha =>
      congrArg (fun M : Mat3 => M i j) (boundaryGeometricMomentum_eq_densitized c _ p
        (hOsub ha).2.2.2.1 (hOsub ha).2.2.2.2 (hOsub ha).2.2.1.2))
    exact hk'.deriv.trans hd.deriv.symm
  · obtain ⟨_,hd,hk⟩ := hMom.2.rate p hpO
    exact hk.deriv.trans hd.deriv.symm

end QG.Scalar.Fields
