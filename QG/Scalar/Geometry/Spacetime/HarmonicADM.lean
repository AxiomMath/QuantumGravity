import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments
import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import QG.Canonical.RecoverMetric
import QG.Scalar.Fields.Slices.ADMWaitSupport

/-! Extracting the ADM data of a Lorentzian metric in a harmonic patch. -/

noncomputable section
open Matrix Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM
open ScalarModel Gauge

open QG.Canonical.Energy

def blockLapseSq (G : Tensor) : ℝ :=
  (fun i : Axis => G 0 i.succ) ⬝ᵥ shiftOf G - G 0 0

def blockLapse (G : Tensor) : ℝ := Real.sqrt (blockLapseSq G)

theorem reconstruct_of_blocks {G : Tensor} (hG : G.IsSymm)
    (hh : IsUnit (spatialBlock G).det) (hN : 0 ≤ blockLapseSq G) :
    assemble (spatialBlock G) (blockLapse G) (shiftOf G) = G := by
  have hv : spatialBlock G *ᵥ shiftOf G = fun i => G 0 i.succ := by
    change spatialBlock G *ᵥ ((spatialBlock G)⁻¹ *ᵥ fun i => G 0 i.succ) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ hh, one_mulVec]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change -(blockLapse G) ^ 2 + (∑ k : Axis,
        (spatialBlock G *ᵥ shiftOf G) k * shiftOf G k) = G 0 0
      rw [blockLapse, Real.sq_sqrt hN, hv, blockLapseSq, dotProduct]
      ring
    · change (spatialBlock G *ᵥ shiftOf G) j = G 0 j.succ
      exact congrFun hv j
  · refine Fin.cases ?_ (fun j => ?_) j
    · change (spatialBlock G *ᵥ shiftOf G) i = G i.succ 0
      rw [hv, hG.apply 0 i.succ]
    · rfl

theorem blockLapseSq_assemble (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hh : h.PosDef) :
    blockLapseSq (assemble h N V) = N ^ 2 := by
  rw [blockLapseSq, shiftOf_assemble h N V hh]
  change (h *ᵥ V) ⬝ᵥ V - (-(N ^ 2) + ∑ k : Axis, (h *ᵥ V) k * V k) = _
  unfold dotProduct
  ring

theorem lapseOf_eq_blockLapse {G : Tensor} (hG : G.IsSymm)
    (hh : (spatialBlock G).PosDef) (hN : 0 < blockLapseSq G) :
    lapseOf G = blockLapse G := by
  have h: 0 < blockLapse G := Real.sqrt_pos.2 hN
  have hdec := reconstruct_of_blocks hG ((Matrix.isUnit_iff_isUnit_det _).mp hh.isUnit) hN.le
  exact (congrArg lapseOf hdec).symm.trans
    (lapseOf_assemble _ _ _ hh h)


private theorem real_posDef_iff_pair {G : Mat3} :
    G.PosDef ↔ G.IsSymm ∧ ∀ u : Axis → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (G *ᵥ u) := by
  simpa only [Matrix.isHermitian_iff_isSymm, star_trivial] using
    (Matrix.posDef_iff_dotProduct_mulVec (M := G))

/-- Spatial positive definiteness persists locally inside the symmetric
matrix fields. Compactness is applied to all unit vectors at once. -/
theorem spatialPosDef_eventually {H : Four → Mat3} {p : Four}
    (hH : ∀ i j, ContinuousAt (fun q => H q i j) p)
    (hS : ∀ᶠ q in 𝓝 p, (H q).IsSymm) (hP : (H p).PosDef) :
    ∀ᶠ q in 𝓝 p, (H q).PosDef := by
  let P (q : Four) (u : Axis → ℝ) := 0 < u ⬝ᵥ ((H q) *ᵥ u)
  have hcompact : IsCompact (sphere (0 : Axis → ℝ) 1) := isCompact_sphere _ _
  have hp := real_posDef_iff_pair.mp hP
  have hunit : ∀ᶠ q in 𝓝 p, ∀ u ∈ sphere (0 : Axis → ℝ) 1, P q u := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro u hu
    have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    have Hc (i j : Axis) : ContinuousAt (fun z : Four × (Axis → ℝ) => H z.1 i j) (p,u) := by
      have hh : ContinuousAt (fun q => H q i j) ((p,u) : Four × (Axis → ℝ)).1 := hH i j
      exact hh.comp continuous_fst.continuousAt
    have Wc (i : Axis) : ContinuousAt (fun z : Four × (Axis → ℝ) => z.2 i) (p,u) :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun z : Four × (Axis → ℝ) => z.2 ⬝ᵥ (H z.1 *ᵥ z.2)) (p,u) := by
      simp only [dotProduct, mulVec]
      exact tendsto_finsetSum _ fun i _ =>
        (Wc i).mul (tendsto_finsetSum _ fun j _ => (Hc i j).mul (Wc j))
    exact hc.eventually (lt_mem_nhds (hp.2 u hne))
  filter_upwards [hunit,hS] with q hq hs
  refine real_posDef_iff_pair.mpr ⟨hs,fun u hu => ?_⟩
  have hnu := norm_pos_iff.mpr hu
  have hv : ‖u‖⁻¹ • u ∈ sphere (0 : Axis → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
  have hw := hq _ hv
  unfold P at hw
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hw (inv_pos.mpr hnu).le) (inv_pos.mpr hnu).le

/-- Recover the smooth ADM lapse and shift on an open neighborhood
of a chart centre with strictly spacelike initial slice. -/
theorem exists_ADM_patch {O : Set Four} (hO : IsOpen O) {p : Four} (hp : p ∈ O)
    {g : Metric4} (hg : ContDiffOn ℝ ∞ g O) (hS : ∀ q ∈ O, (g q).IsSymm)
    (hSpatial : (spatialBlock (g p)).PosDef) (hLapse : 0 < blockLapseSq (g p)) :
    ∃ D : Set Four, IsOpen D ∧ p ∈ D ∧ D ⊆ O ∧
      ∀ (h : Four → Mat3) (N : Function4) (V : Four → Axis → ℝ),
        h = (fun q => spatialBlock (g q)) → N = (fun q => blockLapse (g q)) →
        V = (fun q => shiftOf (g q)) →
        (∀ q ∈ D, (h q).PosDef ∧ 0 < N q ∧ g q = assemble (h q) (N q) (V q)) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun q => (h q)⁻¹ i j) D) ∧
        ContDiffOn ℝ ∞ N D ∧ (∀ i, ContDiffOn ℝ ∞ (fun q => V q i) D) := by
  let h (q : Four) := spatialBlock (g q)
  have hE (i j : Axis) : ContDiffOn ℝ ∞ (fun q => h q i j) O := by
    intro q hq
    exact ((ADM.contDiffAt_metric_iff.mp (hg.contDiffAt (hO.mem_nhds hq))) i.succ j.succ).contDiffWithinAt
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun q => g q i j) O := by
    intro q hq
    exact ((ADM.contDiffAt_metric_iff.mp (hg.contDiffAt (hO.mem_nhds hq))) i j).contDiffWithinAt
  have hP : ∀ᶠ q in 𝓝 p, (h q).PosDef := spatialPosDef_eventually
    (fun i j => ((hE i j).continuousOn.continuousAt (hO.mem_nhds hp)))
    ((show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq =>
      by
        apply Matrix.ext
        intro i j
        exact (hS q hq).apply i.succ j.succ)
    hSpatial
  obtain ⟨U,hU,hUn,hpU⟩ := _root_.mem_nhds_iff.mp (hP.and (hO.mem_nhds hp))
  have hUO : U ⊆ O := fun _ hq => (hU hq).2
  have hI (i j : Axis) : ContDiffOn ℝ ∞ (fun q => (h q)⁻¹ i j) U :=
    Fields.inv_contDiffOn_entries (fun i j => (hE i j).mono hUO)
      (fun q hq => (hU hq).1.det_pos.ne') i j
  have hV (i : Axis) : ContDiffOn ℝ ∞ (fun q => shiftOf (g q) i) U := by
    change ContDiffOn ℝ ∞ (fun q => ∑ j : Axis, (h q)⁻¹ i j * g q 0 j.succ) U
    exact ContDiffOn.sum fun j _ => (hI i j).mul ((hG 0 j.succ).mono hUO)
  have hN : ContDiffOn ℝ ∞ (fun q => blockLapseSq (g q)) U := by
    unfold blockLapseSq dotProduct
    exact (ContDiffOn.sum fun i _ => ((hG 0 i.succ).mono hUO).mul (hV i)).sub ((hG 0 0).mono hUO)
  let D := U ∩ (fun q => blockLapseSq (g q)) ⁻¹' Ioi 0
  have hD : IsOpen D := hN.continuousOn.isOpen_inter_preimage hUn isOpen_Ioi
  refine ⟨D,hD,⟨hpU,hLapse⟩,fun _ hq => hUO hq.1,?_⟩
  rintro _ _ _ rfl rfl rfl
  exact ⟨fun q hq => ⟨(hU hq.1).1, Real.sqrt_pos.2 hq.2,
    (reconstruct_of_blocks (hS q (hUO hq.1))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hU hq.1).1.isUnit) hq.2.le).symm⟩,
    fun i j => (hI i j).mono inter_subset_left,
    (hN.mono inter_subset_left).sqrt (fun q hq => (show 0 < blockLapseSq (g q) from hq.2).ne'),
    fun i => (hV i).mono inter_subset_left⟩

/-- Recover the smooth ADM lapse and shift on an open neighborhood
of a chart centre with strictly spacelike initial slice. -/
theorem exists_harmonicADM_patch {O : Set Four} (hO : IsOpen O) {p : Four} (hp : p ∈ O)
    {g : Metric4} (hg : ContDiffOn ℝ ∞ g O) (hS : ∀ q ∈ O, (g q).IsSymm)
    {H : Mat3} (hH : H.PosDef) (h0 : g p = assemble H 1 0) :
    ∃ D : Set Four, IsOpen D ∧ p ∈ D ∧ D ⊆ O ∧
      ∀ (h : Four → Mat3) (N : Function4) (V : Four → Axis → ℝ),
        h = (fun q => spatialBlock (g q)) → N = (fun q => blockLapse (g q)) →
        V = (fun q => shiftOf (g q)) →
        (∀ q ∈ D, (h q).PosDef ∧ 0 < N q ∧ g q = assemble (h q) (N q) (V q)) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun q => (h q)⁻¹ i j) D) ∧
        ContDiffOn ℝ ∞ N D ∧ (∀ i, ContDiffOn ℝ ∞ (fun q => V q i) D) :=
  exists_ADM_patch hO hp hg hS (by simpa [h0,spatialBlock_assemble] using hH)
    (by rw [h0,blockLapseSq_assemble _ _ _ hH]; norm_num)

end QG.Scalar.Geometry.ADM
