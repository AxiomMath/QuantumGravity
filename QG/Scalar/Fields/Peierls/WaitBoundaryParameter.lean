import QG.Scalar.Fields.Peierls.WaitBoundaryVariation
import QG.Scalar.Geometry.Spacetime.HarmonicADM
import QG.Scalar.Geometry.Dirichlet.PerturbSmooth

/-! The affine metric direction and its ADM coefficient derivatives. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM
open private matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth
open private shiftFrame_col_zero shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame

private theorem shiftFrame_assemble (h : Mat3) (N : ℝ) (V W : Axis → ℝ) (hh : h.IsSymm) :
    (shiftFrame W)ᵀ * assemble h N V * shiftFrame W = assemble h N (V - W) := by
  let Q := shiftFrame W
  let G := assemble h N V
  let b := h *ᵥ (V - W)
  let d : Form4 := Fin.cases (-(N ^ 2) + ∑ i, V i * b i) b
  have hzero : (fun i => (G * Q) i 0) = d := by
    change G *ᵥ (fun i => Q i 0) = d
    rw [shiftFrame_col_zero, assemble_mulVec _ _ _ hh]
    have hv : (fun i : Axis => normalMultiple W i.succ + V i * normalMultiple W 0) = V - W := by
      funext i
      change -W i + V i * 1 = V i - W i
      ring
    rw [hv]
    simp only [normalMultiple, Fin.cases_zero, mul_one, d, b]
  have hspace (j : Axis) : (fun i => (G * Q) i j.succ) = fun i => G i j.succ := by
    change G *ᵥ (fun i => Q i j.succ) = _
    rw [shiftFrame_col_space, mulVec_single_one]
    rfl
  change Qᵀ * G * Q = _
  rw [Matrix.mul_assoc]
  ext i j
  change (∑ a, Q a i * (G * Q) a j) = _
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · simp_rw [show ∀ a, Q a 0 = normalMultiple W a from congrFun (shiftFrame_col_zero W)]
    refine Fin.cases ?_ (fun j => ?_) j
    · change (∑ a, normalMultiple W a * (fun k => (G * Q) k 0) a) = _
      rw [hzero, Fin.sum_univ_succ (n := 3)]
      change 1 * (-(N ^ 2) + ∑ i, V i * b i) + (∑ i, -W i * b i) =
        -(N ^ 2) + ∑ i, b i * (V i - W i)
      simp only [one_mul, mul_sub, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        mul_comm (b _) (V _), mul_comm (b _) (W _)]
      ring
    · change (∑ a, normalMultiple W a * (fun k => (G * Q) k j.succ) a) = _
      rw [hspace j, Fin.sum_univ_succ (n := 3)]
      change 1 * (∑ k, h j k * V k) + ∑ i : Axis, -W i * h i j = b j
      simp only [b, Matrix.mulVec, dotProduct, Pi.sub_apply, one_mul, mul_sub,
        Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by rw [hh.apply j i, mul_comm]
  · have he (a : Index) : Q a i.succ = (Pi.single i.succ 1 : Form4) a :=
      congrFun (shiftFrame_col_space W i) a
    simp only [he, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact congrFun hzero i.succ
    · exact congrFun (hspace j) i.succ

private theorem admFrame_parameter_direction {H : ℝ → Mat3} {N : ℝ → ℝ}
    {V : ℝ → Axis → ℝ} {G : ℝ → Tensor} {m : Tensor} {s : ℝ}
    {δh : Mat3} {δN : ℝ} {δV : Axis → ℝ}
    (hh : ∀ i j, HasDerivAt (fun t => H t i j) (δh i j) s)
    (hn : HasDerivAt N δN s) (hv : ∀ i, HasDerivAt (fun t => V t i) (δV i) s)
    (hg : ∀ i j, HasDerivAt (fun t => G t i j) (m i j) s)
    (he : ∀ᶠ t in 𝓝 s, (H t).IsSymm ∧ G t = assemble (H t) (N t) (V t)) :
    (shiftFrame (V s))ᵀ * m * shiftFrame (V s) =
      admFrameVariation (fun _ => H s) (fun _ => N s) (fun _ => δN)
        (fun i _ => δV i) (fun _ => δh) (0 : Four) := by
  let Q := shiftFrame (V s)
  let U (t : ℝ) := V t - V s
  let L (t : ℝ) (i : Axis) := ∑ j, H t i j * U t j
  let w (i : Axis) := ∑ j, H s i j * δV j
  have hU (i : Axis) : HasDerivAt (fun t => U t i) (δV i) s := (hv i).sub_const _
  have hU₀ (i : Axis) : U s i = 0 := by simp [U]
  have hL (i : Axis) : HasDerivAt (fun t => L t i) (w i) s := by
    simpa only [L, w, Pi.mul_apply, hU₀, mul_zero, zero_add] using
      HasDerivAt.fun_sum fun j _ => (hh i j).mul (hU j)
  have hL₀ (i : Axis) : L s i = 0 := by simp [L, hU₀]
  have h00 : HasDerivAt (fun t => -(N t)^2 + ∑ i, L t i * U t i) (-2 * N s * δN) s := by
    have hz : HasDerivAt (fun t => ∑ i, L t i * U t i) 0 s := by
      simpa only [Pi.mul_apply, hL₀, hU₀, zero_mul, mul_zero, add_zero, Finset.sum_const_zero] using
        HasDerivAt.fun_sum fun i _ => (hL i).mul (hU i)
    convert ((hn.pow 2).neg.add hz) using 1
    push_cast
    ring
  have hC (i j : Index) : HasDerivAt (fun t => (Qᵀ * G t * Q) i j) ((Qᵀ * m * Q) i j) s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact HasDerivAt.fun_sum fun k _ =>
      (HasDerivAt.fun_sum fun a _ => (hg a k).const_mul (Q a i)).mul_const (Q k j)
  ext i j
  apply (hC i j).unique
  have heq : (fun t => (Qᵀ * G t * Q) i j) =ᶠ[𝓝 s]
      fun t => assemble (H t) (N t) (U t) i j := he.mono fun t ht => by
    change (Qᵀ * G t * Q) i j = assemble (H t) (N t) (U t) i j
    rw [ht.2]
    exact congrArg (fun M : Tensor => M i j) (shiftFrame_assemble _ _ _ _ ht.1)
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · exact Fin.cases h00 hL j
  · exact Fin.cases (hL i) (hh i) j

private theorem posDef_of_eventually_symmetric {E : Type*} [TopologicalSpace E]
    {H : E → Mat3} {p : E} (hc : ∀ i j, ContinuousAt (fun q => H q i j) p)
    (hs : ∀ᶠ q in 𝓝 p, (H q).IsSymm) (hp : (H p).PosDef) :
    ∀ᶠ q in 𝓝 p, (H q).PosDef := by
  let P (q : E) (u : Axis → ℝ) := 0 < u ⬝ᵥ ((H q) *ᵥ u)
  have hcompact : IsCompact (Metric.sphere (0 : Axis → ℝ) 1) := isCompact_sphere _ _
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hp).2
  have hunit : ∀ᶠ q in 𝓝 p, ∀ u ∈ Metric.sphere (0 : Axis → ℝ) 1, P q u := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro u hu
    have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hne := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    have Hc (i j : Axis) : ContinuousAt (fun z : E × (Axis → ℝ) => H z.1 i j) (p,u) := by
      have hf : ContinuousAt (Prod.fst : E × (Axis → ℝ) → E) (p,u) :=
        continuous_fst.continuousAt
      exact (hc i j).comp hf
    have Wc (i : Axis) : ContinuousAt (fun z : E × (Axis → ℝ) => z.2 i) (p,u) :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    have hc' : ContinuousAt (fun z : E × (Axis → ℝ) => z.2 ⬝ᵥ (H z.1 *ᵥ z.2)) (p,u) := by
      simp only [dotProduct, mulVec]
      exact tendsto_finsetSum _ fun i _ =>
        (Wc i).mul (tendsto_finsetSum _ fun j _ => (Hc i j).mul (Wc j))
    exact hc'.eventually (lt_mem_nhds (hquad hne))
  filter_upwards [hunit, hs] with q hq hs
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hs, fun {u} hu => ?_⟩
  have hnu := norm_pos_iff.mpr hu
  have hv : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Axis → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
  have hw := hq _ hv
  unfold P at hw
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hw (inv_pos.mpr hnu).le) (inv_pos.mpr hnu).le

/-- The ADM coefficients of a smooth symmetric metric family are jointly
smooth near a positive spatial block and a positive squared lapse. This
applies with both variation parameters and all spacetime coordinates. -/
theorem exists_parameterADM_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {z : E} (hO : IsOpen O) (hz : z ∈ O) {G : E → Tensor}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun q => G q i j) O)
    (hs : ∀ q ∈ O, (G q).IsSymm)
    (hh : (spatialBlock (G z)).PosDef) (hn : 0 < blockLapseSq (G z)) :
    ∃ D : Set E, IsOpen D ∧ z ∈ D ∧ D ⊆ O ∧
      (∀ q ∈ D, (spatialBlock (G q)).PosDef ∧ 0 < blockLapse (G q) ∧
        assemble (spatialBlock (G q)) (blockLapse (G q)) (shiftOf (G q)) = G q) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun q => spatialBlock (G q) i j) D) ∧
      ContDiffOn ℝ ∞ (fun q => blockLapse (G q)) D ∧
      ∀ i, ContDiffOn ℝ ∞ (fun q => shiftOf (G q) i) D := by
  let H (q : E) := spatialBlock (G q)
  have hH (i j : Axis) : ContDiffOn ℝ ∞ (fun q => H q i j) O := hG i.succ j.succ
  have hHp : ∀ᶠ q in 𝓝 z, (H q).PosDef := posDef_of_eventually_symmetric
    (fun i j => (hH i j).continuousOn.continuousAt (hO.mem_nhds hz))
    ((show ∀ᶠ q in 𝓝 z, q ∈ O from hO.mem_nhds hz).mono fun q hq => by
      apply Matrix.ext
      intro i j
      exact (hs q hq).apply i.succ j.succ) hh
  obtain ⟨U, hU, hUopen, hzU⟩ := _root_.mem_nhds_iff.mp (hHp.and (hO.mem_nhds hz))
  have hUO : U ⊆ O := fun q hq => (hU hq).2
  have hI (i j : Axis) : ContDiffOn ℝ ∞ (fun q => (H q)⁻¹ i j) U := by
    intro q hq
    exact (matrix_inv_smooth (fun a b => (hH a b).contDiffAt (hO.mem_nhds (hUO hq)))
      (hU hq).1.det_pos.ne' i j).contDiffWithinAt
  have hV (i : Axis) : ContDiffOn ℝ ∞ (fun q => shiftOf (G q) i) U := by
    change ContDiffOn ℝ ∞ (fun q => ∑ j : Axis, (H q)⁻¹ i j * G q 0 j.succ) U
    exact ContDiffOn.sum fun j _ => (hI i j).mul ((hG 0 j.succ).mono hUO)
  have hN : ContDiffOn ℝ ∞ (fun q => blockLapseSq (G q)) U := by
    unfold blockLapseSq dotProduct
    exact (ContDiffOn.sum fun i _ => ((hG 0 i.succ).mono hUO).mul (hV i)).sub ((hG 0 0).mono hUO)
  let D := U ∩ (fun q => blockLapseSq (G q)) ⁻¹' Ioi 0
  have hD : IsOpen D := hN.continuousOn.isOpen_inter_preimage hUopen isOpen_Ioi
  have hDU : D ⊆ U := inter_subset_left
  exact ⟨D,hD,⟨hzU,hn⟩,hDU.trans hUO,fun q hq =>
    ⟨(hU hq.1).1,Real.sqrt_pos.2 hq.2,
      reconstruct_of_blocks (hs q (hUO hq.1))
        (isUnit_iff_ne_zero.mpr (hU hq.1).1.det_pos.ne') hq.2.le⟩,
    fun i j => (hH i j).mono (hDU.trans hUO),
    (hN.mono hDU).sqrt (fun q hq => (show 0 < blockLapseSq (G q) from hq.2).ne'),
    fun i => (hV i).mono hDU⟩

private theorem spatialBlock_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) :
    spatialBlock (assemble h N V) = h := by
  ext i j
  rfl

/-- Parameter rates of the extracted coefficients give the exact metric
frame variation. The moving ADM frame is held at the base parameter in
this identity. -/
theorem frameMetric_eq_admFrameVariation_of_parameter {G : ℝ → Metric4} {m : Metric4}
    {s : ℝ} {p : Four}
    (hG : ∀ᶠ q in 𝓝 p, ∀ i j, HasDerivAt (fun t => G t q i j) (m q i j) s)
    (hS : ∀ᶠ q in 𝓝 p, ∀ᶠ t in 𝓝 s,
      (G t q).IsSymm ∧ (spatialBlock (G t q)).PosDef ∧ 0 < blockLapseSq (G t q))
    (hN : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fun t => blockLapse (G t q)) s)
    (hV : ∀ᶠ q in 𝓝 p, ∀ i, DifferentiableAt ℝ (fun t => shiftOf (G t q) i) s) :
    let h (q : Four) := spatialBlock (G s q)
    let N (q : Four) := blockLapse (G s q)
    let V (i : Axis) (q : Four) := shiftOf (G s q) i
    let δN (q : Four) := deriv (fun t => blockLapse (G t q)) s
    let δV (i : Axis) (q : Four) := deriv (fun t => shiftOf (G t q) i) s
    frameMetric m (admFrame V) =ᶠ[𝓝 p]
      admFrameVariation h N δN δV (boundarySpatialVariation m) := by
  dsimp only
  filter_upwards [hG,hS,hN,hV] with q hq hsq hnq hvq
  apply admFrame_parameter_direction (s := s) (G := fun t => G t q)
    (H := fun t => spatialBlock (G t q)) (V := fun t => shiftOf (G t q))
    (N := fun t => blockLapse (G t q))
  · exact fun i j => hq i.succ j.succ
  · exact hnq.hasDerivAt
  · exact fun i => (hvq i).hasDerivAt
  · exact hq
  · exact hsq.mono fun t ht =>
      ⟨Matrix.isHermitian_iff_isSymm.mp ht.2.1.1,
        (reconstruct_of_blocks ht.1 (isUnit_iff_ne_zero.mpr ht.2.1.det_pos.ne') ht.2.2.le).symm⟩

end QG.Scalar.Fields
