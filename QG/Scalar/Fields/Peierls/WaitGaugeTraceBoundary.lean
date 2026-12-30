import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

/-! Identify the momentum trace of the affine ADM path with the trace of the
full Legendre direction of the same spacetime perturbation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.Energy QG.Canonical.ProperChange QG.Scalar.Geometry.ADM QG.Scalar.Integration
open private directionShift directionLapse affineH affineN affineV from
  QG.Scalar.Fields.Peierls.WaitCausalMomentumTrace
open private const sum from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

set_option maxHeartbeats 1700000

private abbrev Param := ℝ × Four

private theorem assemble_affine_parameter_deriv {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {m : Metric4} {q : Four} (hh : (h q).PosDef) (hn : N q ≠ 0)
    (hm : (m q).IsSymm) (i j : Index) :
    HasDerivAt (fun a : ℝ => assemble (affineH h m (a,q)) (affineN N V m (a,q))
      (fun k => affineV h V m k (a,q)) i j) (m q i j) 0 := by
  let H := h q
  let A := spatialBlock (m q)
  let W : Axis → ℝ := fun k => V k q
  let dW : Axis → ℝ := fun k => directionShift h V m k q
  let U : Axis → ℝ := fun k => m q 0 k.succ
  let dN := directionLapse N V m q
  let T := fun a : ℝ => H + a • A
  let X := fun a : ℝ => W + a • dW
  let L := fun a : ℝ => N q + a * dN
  have hHs : H.IsSymm := isHermitian_iff_isSymm.mp hh.1
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hW : H *ᵥ dW = U - A *ᵥ W := by
    have he : dW = H⁻¹ *ᵥ (U - A *ᵥ W) := rfl
    rw [he, mulVec_mulVec, mul_nonsing_inv _ hHu, one_mulVec]
  have hN : dN = (-(m q 0 0) + 2 * (∑ k, W k * U k) -
      ∑ k, W k * (A *ᵥ W) k) / (2 * N q) := by
    simp only [dN,directionLapse,W,U,mulVec,dotProduct,A,spatialBlock,
      Matrix.submatrix_apply,Finset.mul_sum,mul_assoc]
  have hPair : (∑ k, (H *ᵥ W) k * dW k) = ∑ k, W k * (H *ᵥ dW) k := by
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hHs.apply a b]
    ring
  have hT (a : ℝ) : affineH h m (a,q) = T a := by ext k l; rfl
  have h0 (a : ℝ) : (fun k => affineV h V m k (a,q)) = X a := rfl
  have h1 (a : ℝ) : affineN N V m (a,q) = L a := rfl
  simp_rw [hT,h0,h1]
  have hCol (k : Axis) : HasDerivAt (fun a : ℝ => (T a *ᵥ X a) k) (U k) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l (_ : l ∈ (Finset.univ : Finset Axis)) =>
      (hasDerivAt_affine_value (H k l) (A k l)).mul (hasDerivAt_affine_value (W l) (dW l)))
    have hCov : (∑ l, (A k l * W l + H k l * dW l)) = U k := by
      rw [show (∑ l, (A k l * W l + H k l * dW l)) = (A *ᵥ W) k + (H *ᵥ dW) k by
        simp only [mulVec,dotProduct,Finset.sum_add_distrib], hW, Pi.sub_apply,add_sub_cancel]
    simp only [zero_mul,add_zero,hCov] at h
    exact h
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun k => ?_) j
    · change HasDerivAt (fun a => -(L a)^2 + ∑ k, (T a *ᵥ X a) k * X a k) (m q 0 0) 0
      have h := ((hasDerivAt_affine_value (N q) dN).pow 2).neg.add
        (HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ (Finset.univ : Finset Axis)) =>
          (hCol k).mul (hasDerivAt_affine_value (W k) (dW k))))
      have he : -(2 * (N q) ^ (2 - 1) * dN) +
          (∑ k, (U k * W k + (T 0 *ᵥ X 0) k * dW k)) = m q 0 0 := by
        simp only [T,X,zero_smul,add_zero,Finset.sum_add_distrib,hPair,hW,Pi.sub_apply,
          mul_sub,Finset.sum_sub_distrib,hN]
        field_simp [hn]
        simp only [mul_comm (U _)]
        ring
      have h' : HasDerivAt (fun a => -(L a)^2 + ∑ k, (T a *ᵥ X a) k * X a k)
          (-(2 * (N q) ^ (2 - 1) * dN) + (∑ k, (U k * W k + (T 0 *ᵥ X 0) k * dW k))) 0 := by
        simp only [zero_mul,add_zero] at h
        exact h
      rwa [he] at h'
    · exact hCol k
  · refine Fin.cases ?_ (fun l => ?_) j
    · rw [hm.apply 0 k.succ]
      exact hCol k
    · exact hasDerivAt_affine_value (H k l) (A k l)

private theorem assemble_contDiffOn_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {H : E → Mat3} {L : E → ℝ} {X : Axis → E → ℝ}
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) O)
    (hL : ContDiffOn ℝ ∞ L O) (hX : ∀ i, ContDiffOn ℝ ∞ (X i) O) (i j : Index) :
    ContDiffOn ℝ ∞ (fun z => assemble (H z) (L z) (fun k => X k z) i j) O := by
  have hLower (i : Axis) : ContDiffOn ℝ ∞ (fun z => (H z *ᵥ fun k => X k z) i) O := by
    change ContDiffOn ℝ ∞ (fun z => ∑ k : Axis, H z i k * X k z) O
    exact ContDiffOn.sum fun k _ => (hH i k).mul (hX k)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => hLower j) j
    exact ((hL.pow 2).neg).add (ContDiffOn.sum fun k _ => (hLower k).mul (hX k))
  · exact Fin.cases (hLower i) (fun j => hH i j) j

private theorem boundaryGeometricMomentum_assemble {H : Four → Mat3} {L : Function4}
    {X : Axis → Function4} {p : Four}
    (h : ∀ᶠ q in 𝓝 p, (H q).PosDef ∧ 0 < L q) (c : Constants) :
    boundaryGeometricMomentum c (fun q => assemble (H q) (L q) (fun k => X k q)) p =
      legendreMomentum c.gamma (H p) (Matrix.of (secondForm H L X p)) := by
  let G (q : Four) := assemble (H q) (L q) (fun k => X k q)
  have hMetric : (fun q => spatialBlock (G q)) = H := funext fun q => spatialBlock_assemble ..
  have hL : (fun q => blockLapse (G q)) =ᶠ[𝓝 p] L := h.mono fun q hq => by
    change Real.sqrt (blockLapseSq (assemble (H q) (L q) (fun k => X k q))) = L q
    rw [blockLapseSq_assemble _ _ _ hq.1, Real.sqrt_sq hq.2.le]
  have hX : ∀ k, (fun q => shiftOf (G q) k) =ᶠ[𝓝 p] X k := fun k => h.mono fun q hq =>
    congrFun (shiftOf_assemble _ _ _ hq.1) k
  have hK : ∀ i j, secondForm H (fun q => blockLapse (G q)) (fun k q => shiftOf (G q) k) p i j =
      secondForm H L X p i j := by
    intro i j
    have hD (k : Axis) (a : Index) : d4 (fun q => shiftOf (G q) k) a p = d4 (X k) a p :=
      congrArg (fun d : Four →L[ℝ] ℝ => d (unit4 a)) (hX k).fderiv_eq
    simp only [secondForm,lapseCurvature,normalD,shiftLower,hL.self_of_nhds,hD,
      (hX _).self_of_nhds]
  unfold boundaryGeometricMomentum
  change legendreMomentum c.gamma (spatialBlock (G p))
    (Matrix.of (secondForm (fun q => spatialBlock (G q)) (fun q => blockLapse (G q))
      (fun k q => shiftOf (G q) k) p)) = _
  rw [show spatialBlock (G p) = H p from congrFun hMetric p, hMetric]
  congr 1
  exact Matrix.ext hK

/-- The ADM trace in the weak defect load is exactly the tensor-momentum
trace of the geometric Legendre direction of the same signed variation. -/
theorem gaugeLegendreTraceRate_eq_boundary_trace (c : Constants)
    {S : Set Four} (hS : IsOpen S) {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    {m : Metric4} (hh : ∀ i j, ContDiffOn ℝ ∞ (fun q => h q i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hs : ∀ q ∈ S, (h q).PosDef ∧ 0 < N q ∧ (m q).IsSymm)
    (φ ψ : Function4) {p : Four} (hp : p ∈ S) :
    gaugeLegendreTraceRate c h N V m p =
      (boundaryLegendreDirection c (fun q => assemble (h q) (N q) (fun k => V k q)) φ (m,ψ) p).momentum.trace := by
  let O : Set Param := Prod.snd ⁻¹' S
  let H := affineH h m
  let L := affineN N V m
  let X := affineV h V m
  let g (q : Four) := assemble (h q) (N q) (fun k => V k q)
  let A (z : Param) := assemble (H z) (L z) (fun k => X k z)
  let B (z : Param) := affineMetric g m z.1 z.2
  have hO : IsOpen O := hS.preimage continuous_snd
  have hpO : (0,p) ∈ O := hp
  have hMaps : MapsTo Prod.snd O S := fun _ hz => hz
  have hShift (i : Axis) : ContDiffOn ℝ ∞ (directionShift h V m i) S := by
    unfold directionShift
    exact ContDiffOn.sum fun j _ => (inv_contDiffOn_entries hh (fun p ht => (hs p ht).1.det_pos.ne') i j).mul
      ((hm 0 j.succ).sub (ContDiffOn.sum fun k _ => (hm j.succ k.succ).mul (hV k)))
  have hLapse : ContDiffOn ℝ ∞ (directionLapse N V m) S := by
    unfold directionLapse
    exact ((((hm 0 0).neg.add (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hV j).mul (hm 0 j.succ)))).sub
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ((hV j).mul (hm j.succ k.succ)).mul (hV k))).div
      (contDiffOn_const.mul hN) (fun q hq => mul_ne_zero (by norm_num) (hs q hq).2.1.ne'))
  have hH' (i j : Axis) : ContDiffOn ℝ ∞ (fun z => H z i j) O :=
    ((hh i j).comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul ((hm i.succ j.succ).comp contDiff_snd.contDiffOn hMaps))
  have hL' : ContDiffOn ℝ ∞ L O :=
    (hN.comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul (hLapse.comp contDiff_snd.contDiffOn hMaps))
  have hX' (i : Axis) : ContDiffOn ℝ ∞ (X i) O :=
    ((hV i).comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul ((hShift i).comp contDiff_snd.contDiffOn hMaps))
  have hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) O :=
    assemble_contDiffOn_entries hH' hL' hX'
  have hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S :=
    assemble_contDiffOn_entries hh hN hV
  have hB (i j : Index) : ContDiffOn ℝ ∞ (fun z => B z i j) O :=
    ((hg i j).comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul ((hm i j).comp contDiff_snd.contDiffOn hMaps))
  have hA₀ (q : Four) : A (0,q) = g q := by
    have h₁ : H (0,q) = h q := by ext i j; simp [H,affineH]
    simp only [A,g,h₁,L,X,affineN,affineV,zero_mul,add_zero]
  have hB₀ (q : Four) : B (0,q) = g q := congrFun (affineMetric_zero g m) q
  have hAs (z : Param) (hz : z ∈ O) : (A z).IsSymm := by
    apply assemble_symm
    apply Matrix.IsSymm.ext
    intro i j
    change h z.2 j i + z.1 * m z.2 j.succ i.succ = h z.2 i j + z.1 * m z.2 i.succ j.succ
    rw [(isHermitian_iff_isSymm.mp (hs z.2 hz).1.1).apply i j, (hs z.2 hz).2.2.apply i.succ j.succ]
  have hBs (z : Param) (hz : z ∈ O) : (B z).IsSymm := by
    have hgs := assemble_symm (h z.2) (N z.2) (fun k => V k z.2)
      (isHermitian_iff_isSymm.mp (hs z.2 hz).1.1)
    change (g z.2 + z.1 • m z.2)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, hgs.eq, (hs z.2 hz).2.2.eq]
    rfl
  have hP : (spatialBlock (g p)).PosDef := by
    rw [show spatialBlock (g p) = h p from spatialBlock_assemble ..]
    exact (hs p hp).1
  have hLpos : 0 < blockLapseSq (g p) := by
    rw [show g p = assemble (h p) (N p) (fun k => V k p) from rfl,
      blockLapseSq_assemble _ _ _ (hs p hp).1]
    exact sq_pos_of_pos (hs p hp).2.1
  obtain ⟨OA,hOA,hpA,hAO,hAdmA,_,_,_⟩ := exists_parameterADM_patch hO hpO hA hAs
    (hA₀ p |>.symm ▸ hP) (hA₀ p |>.symm ▸ hLpos)
  obtain ⟨OB,hOB,hpB,hBO,hAdmB,_,_,_⟩ := exists_parameterADM_patch hO hpO hB hBs
    (hB₀ p |>.symm ▸ hP) (hB₀ p |>.symm ▸ hLpos)
  let U := OA ∩ OB
  have hU : IsOpen U := hOA.inter hOB
  have hpU : (0,p) ∈ U := ⟨hpA,hpB⟩
  have hT (i j : Index) : SameParameterTangent U (fun z => A z i j) (fun z => B z i j) := by
    refine ⟨(hA i j).mono (fun z hz => hAO hz.1), (hB i j).mono (fun z hz => hBO hz.2), ?_, ?_⟩
    · intro q _
      rw [hA₀ q,hB₀ q]
    · intro q hq
      have hqS : q ∈ S := hAO hq.1
      exact ⟨m q i j, assemble_affine_parameter_deriv (hs q hqS).1 (hs q hqS).2.1.ne'
        (hs q hqS).2.2 i j, hasDerivAt_affine_value (g q i j) (m q i j)⟩
  have hSig {G : Param → Tensor} {z : Param} (ha : (spatialBlock (G z)).PosDef ∧
      0 < blockLapse (G z) ∧ assemble (spatialBlock (G z)) (blockLapse (G z)) (shiftOf (G z)) = G z) :
      0 < (spatialBlock (G z)).det ∧ (G z).det < 0 := by
    refine ⟨ha.1.det_pos, ?_⟩
    have hd := congrArg Matrix.det ha.2.2
    rw [det_assemble _ _ _ (isHermitian_iff_isSymm.mp ha.1.1)] at hd
    rw [← hd]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ha.2.1)) ha.1.det_pos
  have hTA := (SameParameterTangent.momenta (c := c) (A := A) (B := B) hU hT (const 0)
    (fun _ hz => hSig (hAdmA _ hz.1)) (fun _ hz => hSig (hAdmB _ hz.2))).1
  have hTrace := sum fun k (_ : k ∈ (Finset.univ : Finset Axis)) => hTA k k
  have hPull : Tendsto (fun a : ℝ => (a,p)) (𝓝 0) (𝓝 ((0 : ℝ),p)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hLpos' : ∀ᶠ z in 𝓝 ((0 : ℝ),p), 0 < L z := by
    apply (hL'.continuousOn.continuousAt (hO.mem_nhds hpO)).eventually
    apply Ioi_mem_nhds
    simpa only [L,affineN,zero_mul,add_zero] using (hs p hp).2.1
  have hAdmNear : ∀ᶠ z in 𝓝 ((0 : ℝ),p), (H z).PosDef ∧ 0 < L z := by
    filter_upwards [hOA.mem_nhds hpA,hLpos'] with z hz hLz
    exact ⟨(spatialBlock_assemble (H z) (L z) (fun i => X i z)) ▸ (hAdmA z hz).1,hLz⟩
  obtain ⟨D,hDU,hD,hpD⟩ := mem_nhds_iff.mp (hAdmNear.and (hU.mem_nhds hpU))
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,p) ∈ D := hPull.eventually (hD.mem_nhds hpD)
  have hGeomA : (fun a : ℝ => affineGaugeMomentumTrace c h N V m (a,p)) =ᶠ[𝓝 0]
      (fun a => ∑ k : Axis, densitized c (fun q => A (a,q)) p k k) := by
    filter_upwards [hNear] with a ha
    have hGerm : ∀ᶠ q in 𝓝 p, (H (a,q)).PosDef ∧ 0 < L (a,q) := by
      exact ((continuous_const.prodMk continuous_id).continuousAt.eventually (hD.mem_nhds ha)).mono
        (fun q hq => (hDU hq).1)
    have haU := (hDU ha).2
    have hEq := boundaryGeometricMomentum_assemble (X := fun k q => X k (a,q)) hGerm c
    have hI := boundaryGeometricMomentum_eq_densitized c (fun q => A (a,q)) p
      (hAs _ (hAO haU.1)) (hAdmA _ haU.1).1 (hSig (hAdmA _ haU.1)).2
    exact congrArg Matrix.trace (hEq.symm.trans hI)
  have hGeomB (k : Axis) : (fun a : ℝ => boundaryGeometricMomentum c (affineMetric g m a) p k k)
      =ᶠ[𝓝 0] (fun a => densitized c (fun q => B (a,q)) p k k) := by
    filter_upwards [hNear] with a ha
    have haU := (hDU ha).2
    exact congrArg (fun P : Mat3 => P k k) (boundaryGeometricMomentum_eq_densitized c _ p
      (hBs _ (hBO haU.2)) (hAdmB _ haU.2).1 (hSig (hAdmB _ haU.2)).2)
  have hDelta (k : Axis) := (hTA k k).rate p hpU
  obtain ⟨d,hDa,hDb⟩ := hTrace.rate p hpU
  unfold gaugeLegendreTraceRate
  change deriv (fun a => affineGaugeMomentumTrace c h N V m (a,p)) 0 =
    ∑ k : Axis, deriv (fun a => boundaryGeometricMomentum c (affineMetric g m a) p k k) 0
  rw [hGeomA.deriv_eq, hDa.deriv, ← hDb.deriv]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) (fun k _ =>
    (hDelta k).choose_spec.2)
  rw [hsum.deriv]
  exact Finset.sum_congr rfl fun k _ =>
    ((hGeomB k).deriv_eq.trans (hDelta k).choose_spec.2.deriv).symm

end QG.Scalar.Fields
