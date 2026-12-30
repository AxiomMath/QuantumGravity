import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Geometry.Dirichlet.DilationAuxiliaryNear
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! The literal continuation solve follows the exact stationary dilation
where the dilation orbit remains in its entrance chart. -/

noncomputable section
open Filter Set Metric
open scoped Topology NNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
open private aux_eq_of_slots from QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall

/-- The selected order-six solve agrees with the physical dilation
near scale one. A strong order-six free tangent suffices. -/
theorem continuation_selected_dilationGerm
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ)
    (hOrbit : ContinuousAt (fun s : ℝ => coordinates 6 (dilatedEnergy (1+s) (A.y a))) 0) :
    ∀ᶠ s : ℝ in 𝓝 0,
      A.solve a (dilatedEnergy (1+s) (A.y a)) = dilatedAux (1+s) (A.a a) := by
  let t : ({a} : Set ℝ) := ⟨a,by simp⟩
  have hK : IsCompact ({a} : Set ℝ) := isCompact_singleton
  obtain ⟨e,he,ρ,hρ,_,hGraphs⟩ := continuationCentre_phaseSixStationaryGraph_uniform A hK 1
  obtain ⟨Z,_,_,_,hUnique⟩ := hGraphs t
  obtain ⟨r,hr,L,hSelected⟩ := continuation_selected_mixed_compact A hK 1
  obtain ⟨Z',_,_,_,_,hRep⟩ := hSelected t
  let w := min r (min e (ρ/((L : ℝ)+1)))
  have hLp : 0 < (L : ℝ)+1 := by positivity
  have hw : 0 < w := lt_min hr (lt_min he (div_pos hρ hLp))
  let Y (s : ℝ) := dilatedEnergy (1+s) (A.y a)
  have hY₀ : Y 0 = A.y a := by
    funext k i
    simp [Y,dilatedEnergy]
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hs : ∀ᶠ s : ℝ in 𝓝 0, 1+s ∈ Icc (1/4 : ℝ) 4 := by
    apply (continuous_const.add continuous_id).continuousAt.eventually
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  have hY : ∀ᶠ s in 𝓝 (0 : ℝ), SmoothEnergy (Y s) :=
    hs.mono fun s h n => (dilatedEnergy_X_active h (hy n)).1
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), xNorm 6 (Y s - A.y a) < w := by
    have hC : Tendsto (fun s => coordinates 6 (Y s)) (𝓝 (0 : ℝ)) (𝓝 (coordinates 6 (A.y a))) := by
      rw [← hY₀]
      exact hOrbit
    exact (xNorm_sub_tendsto_of_coordinates (hy 6) (hY.mono (fun s h => h 6)) hC).eventually
      (gt_mem_nhds hw)
  let l (s : ℝ) : Ioi (0 : ℝ) :=
    if h : 0 < 1+s then ⟨(1+s)⁻¹,mem_Ioi.mpr (inv_pos.mpr h)⟩ else ⟨1,mem_Ioi.mpr zero_lt_one⟩
  have hPos : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1+s :=
    hs.mono fun s h => (by norm_num : (0 : ℝ) < 1/4).trans_le h.1
  have hInv : Tendsto (fun s : ℝ => (1+s)⁻¹) (𝓝 0) (𝓝 1) := by
    have hh : ContinuousAt (fun s : ℝ => ((1 : ℝ)+s)⁻¹) 0 :=
      (continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num)
    simpa only [add_zero,inv_one] using hh.tendsto
  have hl : Tendsto l (𝓝 0) (𝓝 (⟨1,mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))) := by
    apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
    exact hInv.congr' (hPos.mono fun s h => by simp [l,h])
  have hAux := hl.eventually (continuation_dilatedAux_strong_increment_eventually A a hρ)
  filter_upwards [hPos,hNear,hY,hAux] with s hps hNs hYs hA
  obtain ⟨u,hu,hEq⟩ := hA
  have heqL : ((l s : Ioi (0 : ℝ)) : ℝ)⁻¹ = 1+s := by simp [l,hps]
  rw [heqL] at hEq
  let p := coordinates 6 (Y s) - coordinates 6 (A.y a)
  have hPn : ‖p‖ ≤ xNorm 6 (Y s-A.y a) := by
    change ‖coordinates 6 (Y s)-coordinates 6 (A.y a)‖ ≤ _
    rw [← coordinates_sub (hYs 6) (hy 6)]
    exact coordinates_norm_le_xNorm (x_sub (hYs 6) (hy 6))
  have hp : p ∈ ball (0 : Phase) e := by
    rw [mem_ball,dist_zero_right]
    exact (hPn.trans_lt hNs).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCoord : coordinates 6 (A.y a)+p = coordinates 6 (Y s) := by dsimp only [p]; abel
  have hAuxRep : phaseSixAuxiliary (A.a a) (p,u) = dilatedAux (1+s) (A.a a) := by
    apply aux_eq_of_slots
    intro q x
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    change auxiliarySlot (A.a a) q x + dirichletValue 4 (u q) x = _
    rw [hEq q x, add_comm, sub_add_cancel]
  have hStat := stationary_dilated hps (A.lift a).2.2.2.2.2.1
  have hZu : Z p = u := by
    apply (hUnique p hp u (by simpa [mem_closedBall,dist_zero_right] using hu.le) (Y s) hYs hCoord).mpr
    rw [hAuxRep]
    intro v hv
    obtain ⟨test,rfl⟩ := exists_testAux hv
    exact stationary_compact_weak_zero hStat hYs test hv
  obtain ⟨hEqSel,hStatSel,hB⟩ := hRep (Y s) hYs (hNs.trans_le (min_le_left _ _))
  have hu' : Z' p ∈ closedBall (0 : AuxiliarySlot → ScalarCompletion 6) ρ := by
    rw [mem_closedBall,dist_zero_right]
    have hh : ((L : ℝ)+1)*xNorm 6 (Y s-A.y a) < ρ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hLp).mp (hNs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact (hB.trans_lt ((mul_le_mul_of_nonneg_right
      (by linarith : (L : ℝ) ≤ (L : ℝ)+1) (xNorm_nonneg _ _)).trans_lt hh)).le
  have hZZ : Z p = Z' p := by
    apply (hUnique p hp (Z' p) hu' (Y s) hYs hCoord).mpr
    rw [hEqSel]
    intro v hv
    obtain ⟨test,rfl⟩ := exists_testAux hv
    exact stationary_compact_weak_zero hStatSel hYs test hv
  rw [← hEqSel, ← hZZ, hZu, hAuxRep]

end QG.Scalar.Geometry.Dirichlet
