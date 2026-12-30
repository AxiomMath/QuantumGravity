import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorDivergence

/-! Rotated stereographic components of a Cartesian screen tensor. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers Matrix
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereoTangent stereo_norm sphereFactor sphereFactor_pos angularPair
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_stereoBasis from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScreenDivergence
open private flatFaceAxisExpansion from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatRicci_trace_changeBasis from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Cartesian angular tensor expressed on the two rotated chart legs. -/
def flatRicciTensorChart (O : Space3 ≃ₗᵢ[ℝ] Space3) (B : Space3 → Mat3)
    (i j : Index) (p : Four) : ℝ :=
  ∑ k : Axis, ∑ l : Axis, O (stereoTangent i p) k * B (O (stereo p)) k l *
    O (stereoTangent j p) l

private theorem flatRicci_tensorChart_pair (O : Space3 ≃ₗᵢ[ℝ] Space3) (B : Space3 → Mat3)
    (i j : Index) (p : Four) :
    flatRicciTensorChart O B i j p = ⟪(B (O (stereo p))).toEuclideanLin
      (O (stereoTangent j p)),O (stereoTangent i p)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp only [star_trivial,flatRicciTensorChart]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ l : Axis, _ * B (O (stereo p)) k l * _) =
    O (stereoTangent i p) k * ((B (O (stereo p))) *ᵥ (fun l => O (stereoTangent j p) l)) k
  rw [mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem flatRicci_tensorChart_symm (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3} (hB : (B (O (stereo p)))ᵀ = B (O (stereo p))) (i j : Index) :
    flatRicciTensorChart O B i j p = flatRicciTensorChart O B j i p := by
  unfold flatRicciTensorChart
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h : B (O (stereo p)) l k = B (O (stereo p)) k l :=
    congrArg (fun M : Mat3 => M k l) hB
  rw [h]
  ring

/-- The ordinary trace over the two unnormalized conformal legs vanishes
for any tangential trace-free Cartesian block. -/
theorem flatRicci_tensorChart_trace (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3}
    (hB : TTproject (O (stereo p)) (B (O (stereo p))) = B (O (stereo p))) :
    flatRicciTensorChart O B 2 2 p + flatRicciTensorChart O B 3 3 p = 0 := by
  let n := O (stereo p)
  let A := (B n).toEuclideanLin
  let s := Real.sqrt (sphereFactor p)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (sphereFactor_pos p)).ne'
  have hn : ‖n‖ = 1 := by simpa only [n,LinearIsometryEquiv.norm_map] using stereo_norm p
  have hAn : A n = 0 := by
    apply WithLp.ofLp_injective 2
    change B n *ᵥ (fun i => n i) = 0
    have h := ttproject_mul_normal n hn (B n)
    rw [hB] at h
    exact h
  have htrace : (B n).trace = 0 := by
    have h := ttproject_trace n hn (B n)
    rw [hB] at h
    exact h
  obtain ⟨E,hE₀,hE₁,hE₂⟩ := flatRicci_stereoBasis p O
  let Q : Space3 →ₗ[ℝ] Space3 →L[ℝ] ℝ := (innerSL ℝ).toLinearMap.comp A
  have hBasis (k : Axis) : Q (axis k) (axis k) = B n k k := by
    change ⟪A (axis k),axis k⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [star_trivial]
    change (∑ i : Axis, axis k i * (B n *ᵥ (fun l => axis k l)) i) = B n k k
    simp [mulVec,dotProduct,axis,EuclideanSpace.single,PiLp.single_apply]
  have h := flatRicci_trace_changeBasis Q E
  simp_rw [hBasis] at h
  change (B n).trace = _ at h
  rw [htrace,Fin.sum_univ_three] at h
  change E 0 = n at hE₀
  change E 1 = s⁻¹ • O (stereoTangent 2 p) at hE₁
  change E 2 = s⁻¹ • O (stereoTangent 3 p) at hE₂
  change 0 = ⟪A (E 0),E 0⟫_ℝ + ⟪A (E 1),E 1⟫_ℝ + ⟪A (E 2),E 2⟫_ℝ at h
  rw [hE₀,hE₁,hE₂,hAn] at h
  simp only [inner_zero_left,zero_add,map_smul,real_inner_smul_left,real_inner_smul_right] at h
  rw [flatRicci_tensorChart_pair,flatRicci_tensorChart_pair]
  change ⟪A (O (stereoTangent 2 p)),O (stereoTangent 2 p)⟫_ℝ +
    ⟪A (O (stereoTangent 3 p)),O (stereoTangent 3 p)⟫_ℝ = 0
  field_simp [hs] at h
  linarith

/-- A symmetric trace-free tangential Cartesian tensor obeys the
coordinate divergence formula at every regular point of the chart. -/
theorem flatRicci_cartesianTensorDiv_of_stereo (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3}
    (hB : TTproject (O (stereo p)) (B (O (stereo p))) = B (O (stereo p)))
    (hSym : (B (O (stereo p)))ᵀ = B (O (stereo p)))
    (hDiff : ∀ i j, DifferentiableAt ℝ (fun n => B n i j) (O (stereo p)))
    (j : Index) (hj : j = 2 ∨ j = 3) :
    sphereFactor p * (∑ k : Axis, O (stereoTangent j p) k *
      flatFaceSphereTensorDiv B k (O (stereo p))) =
      d4 (flatRicciTensorChart O B 2 j) 2 p + d4 (flatRicciTensorChart O B 3 j) 3 p := by
  let n := O (stereo p)
  let V (k : Axis) (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => B y i k)
  have hn : ‖n‖ = 1 := by simpa only [n,LinearIsometryEquiv.norm_map] using stereo_norm p
  have hV (k : Axis) : DifferentiableAt ℝ (V k) n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp n
      (differentiableAt_pi.mpr (fun i => hDiff i k))
  have he (k l : Axis) : V k n l = V l n k := congrArg (fun M : Mat3 => M k l) hSym
  have hN (k : Axis) : ⟪n,V k n⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [star_trivial]
    have h := ttproject_mul_normal n hn (B n)
    rw [hB] at h
    have hk := congrFun h k
    change (∑ l : Axis, V l n k * n l) = 0 at hk
    simpa only [he k] using hk
  have hChart (a b : Index) : (fun q : Four => ∑ k : Axis, O (stereoTangent b q) k *
      ⟪V k (O (stereo q)),O (stereoTangent a q)⟫_ℝ) = flatRicciTensorChart O B a b := by
    funext q
    rw [flatRicciTensorChart,Finset.sum_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change O (stereoTangent b q) k * (O (stereoTangent a q) l * B (O (stereo q)) l k) =
      O (stereoTangent a q) l * B (O (stereo q)) l k * O (stereoTangent b q) k
    ring
  have hSym' : (∑ k : Axis, O (stereoTangent 2 p) k * ⟪V k n,O (stereoTangent 3 p)⟫_ℝ) =
      ∑ k : Axis, O (stereoTangent 3 p) k * ⟪V k n,O (stereoTangent 2 p)⟫_ℝ := by
    change (fun q => ∑ k : Axis, O (stereoTangent 2 q) k *
      ⟪V k (O (stereo q)),O (stereoTangent 3 q)⟫_ℝ) p = _
    rw [hChart]
    change _ = (fun q => ∑ k : Axis, O (stereoTangent 3 q) k *
      ⟪V k (O (stereo q)),O (stereoTangent 2 q)⟫_ℝ) p
    rw [hChart]
    exact flatRicci_tensorChart_symm p O hSym 3 2
  have hTr : (∑ k : Axis, O (stereoTangent 2 p) k * ⟪V k n,O (stereoTangent 2 p)⟫_ℝ) +
      (∑ k : Axis, O (stereoTangent 3 p) k * ⟪V k n,O (stereoTangent 3 p)⟫_ℝ) = 0 := by
    have h₁ := congrFun (hChart 2 2) p
    have h₂ := congrFun (hChart 3 3) p
    exact (congrArg₂ (· + ·) h₁ h₂).trans (flatRicci_tensorChart_trace p O hB)
  have h := flatRicci_tensorDiv_of_stereo p O V j hj hV hN he hSym' hTr
  change _ = d4 (fun q => ∑ k : Axis, O (stereoTangent j q) k *
      ⟪V k (O (stereo q)),O (stereoTangent 2 q)⟫_ℝ) 2 p +
    d4 (fun q => ∑ k : Axis, O (stereoTangent j q) k *
      ⟪V k (O (stereo q)),O (stereoTangent 3 q)⟫_ℝ) 3 p at h
  rw [hChart,hChart] at h
  exact h

end QG.Scalar.Laboratory
