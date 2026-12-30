import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
import QG.Scalar.Geometry.Spacetime.HarmonicADM
import QG.Scalar.Fields.Reconstruction.CausalCone

/-! Uniform Lorentzian margins and coordinate speed for the carrier. -/

noncomputable section
open Filter Matrix Metric Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Fields QG.Canonical.Energy

open private reducedMetric_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
open private real_posDef_iff_pair from QG.Scalar.Geometry.Spacetime.HarmonicADM

private theorem space3_dot_self (u : Space3) :
    (fun j => u j) ⬝ᵥ (fun j => u j) = ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm

abbrev ReducedConfiguration := ReducedComponent → ℝ

/-- The carrier metric is uniformly spacelike near the flat chart, with
coordinate speeds bounded by five in the Euclidean spatial norm. -/
theorem exists_carrierNearFlat_adm :
    ∃ r > (0 : ℝ), ∀ z : ReducedConfiguration, ‖z‖ < r →
      (∀ i j : Index, z (.inl (i,j)) = z (.inl (j,i))) →
      let g := reducedMetric z
      let h := spatialBlock g
      let N := ADM.blockLapse g
      let V := shiftOf g
      h.PosDef ∧ 1/2 < N ∧ N < 2 ∧
      g = assemble h N V ∧ g.det < 0 ∧
      (∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5) := by
  let g : ReducedConfiguration → Tensor := reducedMetric
  let h (z : ReducedConfiguration) := spatialBlock (g z)
  let V (z : ReducedConfiguration) := shiftOf (g z)
  let P (z : ReducedConfiguration) (u : Space3) :=
    admSpatialPair (h z) (fun j => u j) (fun j => u j)
  have hG (i j : Index) : Continuous (fun z => g z i j) :=
    continuous_const.add (continuous_apply (Sum.inl (i,j) : ReducedComponent))
  have hH : Continuous h := continuous_matrix fun i j => hG i.succ j.succ
  have hFlat : h 0 = (1 : Mat3) := by simp [h,g,reducedMetric_zero,spatialBlock_assemble]
  have hSphere : ∀ᶠ z : ReducedConfiguration in 𝓝 0,
      ∀ v ∈ sphere (0 : Space3) 1, (1/4 : ℝ) < P z v := by
    apply (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv₁ := mem_sphere_zero_iff_norm.mp hv
    have hP : Continuous (fun q : ReducedConfiguration × Space3 => P q.1 q.2) := by
      have hu (i : Axis) : Continuous (fun q : ReducedConfiguration × Space3 => q.2 i) :=
        (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_snd
      simp only [P,admSpatialPair,mulVec,dotProduct]
      exact continuous_finsetSum _ fun i _ => (hu i).mul
        (continuous_finsetSum _ fun j _ => ((hG i.succ j.succ).comp continuous_fst).mul (hu j))
    have hP₀ : P 0 v = 1 := by
      simp only [P,hFlat,admSpatialPair,one_mulVec,space3_dot_self,hv₁,one_pow]
    have hbound : (1/4 : ℝ) < P 0 v := by rw [hP₀]; norm_num
    exact hP.continuousAt.eventually (lt_mem_nhds hbound)
  have hInv : ContinuousAt (fun z => (h z)⁻¹) 0 := by
    apply (continuousAt_matrix_inv (h 0) ?_).comp hH.continuousAt
    rw [hFlat, Matrix.det_one]
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0))
  have hV (i : Axis) : ContinuousAt (fun z => V z i) 0 := by
    change ContinuousAt (fun z => ∑ j, (h z)⁻¹ i j * g z 0 j.succ) 0
    refine tendsto_finsetSum _ fun j _ => ?_
    have hEntry : Continuous (fun m : Mat3 => m i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact ((hEntry.continuousAt.comp hInv).mul (hG 0 j.succ).continuousAt).tendsto
  have hV₀ : V 0 = 0 := by
    simp only [V,g,reducedMetric_zero,shiftOf_assemble _ _ _ Matrix.PosDef.one]
  have hVBound : ∀ᶠ z : ReducedConfiguration in 𝓝 0, ‖(WithLp.toLp 2 (V z) : Space3)‖ < 1 := by
    have hc : ContinuousAt (fun z => (WithLp.toLp 2 (V z) : Space3)) 0 := by
      exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr hV)
    have hb : ‖(WithLp.toLp 2 (V 0) : Space3)‖ < 1 := by
      rw [hV₀, show (WithLp.toLp 2 (0 : Axis → ℝ) : Space3) = 0 from rfl, norm_zero]
      exact zero_lt_one
    exact hc.norm.eventually (gt_mem_nhds hb)
  have hL : ContinuousAt (fun z => ADM.blockLapseSq (g z)) 0 := by
    unfold ADM.blockLapseSq dotProduct
    have hc : ContinuousAt (fun z => ∑ j, g z 0 j.succ * V z j) 0 :=
      tendsto_finsetSum _ fun j _ => (hG 0 j.succ).continuousAt.mul (hV j)
    exact hc.sub (hG 0 0).continuousAt
  have hL₀ : ADM.blockLapseSq (g 0) = 1 := by
    simp only [g,reducedMetric_zero,ADM.blockLapseSq_assemble _ _ _ Matrix.PosDef.one,one_pow]
  have hLBound : ∀ᶠ z : ReducedConfiguration in 𝓝 0, ADM.blockLapseSq (g z) ∈ Ioo (1/4) 4 :=
    hL.eventually (by
      change Ioo (1/4 : ℝ) 4 ∈ 𝓝 (ADM.blockLapseSq (g 0))
      rw [hL₀]
      exact isOpen_Ioo.mem_nhds ⟨by norm_num,by norm_num⟩)
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp ((hSphere.and hVBound).and hLBound)
  refine ⟨r,hr,?_⟩
  intro z hz hSym
  have hz' : z ∈ ball (0 : ReducedConfiguration) r := by
    simpa only [mem_ball,dist_zero_right] using hz
  obtain ⟨⟨hs,hShift⟩,hLapse⟩ := hrB hz'
  have hgSym : (g z).IsSymm := by
    change (assemble (1 : Mat3) 1 0 + Matrix.of (fun i j => z (.inl (i,j)))).IsSymm
    exact (ADM.assemble_symm _ _ _ Matrix.isSymm_one).add (Matrix.IsSymm.ext fun i j => hSym j i)
  have hhSym : (h z).IsSymm := Matrix.IsSymm.ext (fun i j => hgSym.apply i.succ j.succ)
  have hLower (v : Space3) : (‖v‖/2)^2 ≤ P z v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [P,admSpatialPair,dotProduct]
    have hv₀ := norm_pos_iff.mpr hv
    let u : Space3 := ‖v‖⁻¹ • v
    have hu : u ∈ sphere (0 : Space3) 1 := by
      rw [mem_sphere_zero_iff_norm,show ‖u‖ = ‖‖v‖⁻¹‖ * ‖v‖ from norm_smul ..,
        Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv₀),inv_mul_cancel₀ hv₀.ne']
    have hvu : v = ‖v‖ • u := by simp [u,smul_smul,mul_inv_cancel₀ hv₀.ne']
    have hl := mul_le_mul_of_nonneg_left (hs u hu).le (sq_nonneg ‖v‖)
    have he : P z v = ‖v‖^2 * P z u := by
      rw [show P z v = P z (‖v‖ • u) by nth_rw 1 [hvu]]
      change ((‖v‖ • (fun j => u j)) ⬝ᵥ (h z *ᵥ (‖v‖ • (fun j => u j)))) =
        ‖v‖^2 * ((fun j => u j) ⬝ᵥ (h z *ᵥ (fun j => u j)))
      rw [mulVec_smul,dotProduct_smul,smul_dotProduct]
      simp only [smul_eq_mul]
      ring
    rw [he]
    nlinarith only [hl]
  have hh : (h z).PosDef := by
    refine real_posDef_iff_pair.mpr ⟨hhSym,fun u hu => ?_⟩
    let v : Space3 := WithLp.toLp 2 u
    have hv : v ≠ 0 := by
      intro he
      exact hu (congrArg WithLp.ofLp he)
    exact (sq_pos_of_pos (half_pos (norm_pos_iff.mpr hv))).trans_le (hLower v)
  let N := ADM.blockLapse (g z)
  have hSq : N^2 = ADM.blockLapseSq (g z) := Real.sq_sqrt (by linarith [hLapse.1])
  have hNu : 1/2 < N := by
    have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
    nlinarith only [hSq,hLapse.1,hN₀]
  have hNb : N < 2 := by
    have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
    nlinarith only [hSq,hLapse.2,hN₀]
  have hg : g z = assemble (h z) N (V z) :=
    (ADM.reconstruct_of_blocks hgSym (isUnit_iff_ne_zero.mpr hh.det_pos.ne')
      (by linarith [hLapse.1])).symm
  refine ⟨hh,hNu,hNb,hg,?_,?_⟩
  · change (g z).det < 0
    rw [hg, ADM.det_assemble _ _ _ hhSym]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by linarith))) hh.det_pos
  · intro v hv
    let w : Space3 := WithLp.toLp 2 (V z)
    have hv' : P z (v+w) ≤ N^2 := hv
    have hlo := (hLower (v+w)).trans hv'
    have hnv : ‖v+w‖ ≤ 4 := by nlinarith only [hlo,hNb,hNu,norm_nonneg (v+w)]
    have he : v = v+w-w := by abel
    have hb : ‖v‖ ≤ ‖v+w‖ + ‖w‖ := by
      calc
        ‖v‖ = ‖v+w-w‖ := congrArg norm he
        _ ≤ ‖v+w‖ + ‖w‖ := norm_sub_le _ _
    exact hb.trans (by linarith)

end QG.Scalar.Geometry.AuxiliaryPrice
