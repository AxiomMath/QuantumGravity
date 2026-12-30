import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxContraction
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciEquations

/-! Current in areal coordinates with the negative mixed entry of the seed.
The lapse products in the two first variations agree and cancel. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private arealInverse dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private reciprocity_d4_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {g m : Metric4} {p : Four} {B E Q : ℝ}

private theorem seedFlux_metric (hB : B < 0) (hQ : 0 < Q)
    (hg : g p = !![-E,B,0,0; B,0,0,0; 0,0,Q,0; 0,0,0,Q]) :
    (g p)⁻¹ = arealInverse B E Q ∧ (g p).det < 0 ∧ massElement (g p) = -B*Q := by
  have hd : (g p).det = -(-B*Q)^2 := by
    rw [hg, Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    rw [show (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 by decide]
    simp
    ring
  have h : 0 < -B*Q := mul_pos (neg_pos.mpr hB) hQ
  refine ⟨?_,hd.symm ▸ neg_lt_zero.mpr (sq_pos_of_pos h),?_⟩
  · apply Matrix.inv_eq_right_inv
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [arealInverse,Matrix.mul_apply,Fin.sum_univ_four,hB.ne,hQ.ne']
    field_simp
    ring
  · rw [massElement, hd, neg_neg, Real.sqrt_sq h.le]

private theorem seedFlux_bondi_symm (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    (m p).IsSymm := by
  rw [hm.eq_of_nhds]
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem seedFlux_rate (hB : B < 0) (hQ : 0 < Q)
    (hI : (g p)⁻¹ = arealInverse B E Q) (hρ : massElement (g p) = -B*Q)
    (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    let W := faceKomarDensityInvRate g m p
    (∀ i, W i 0 = 0) ∧ (∀ j, W 0 j = 0) ∧
    W 2 2 = -m p 0 1 + B/Q * m p 2 2 ∧ W 2 3 = B/Q * m p 2 3 ∧
    W 3 2 = B/Q * m p 2 3 ∧ W 3 3 = -m p 0 1 - B/Q * m p 2 2 := by
  intro W
  have hT : contract (m p) (g p)⁻¹ = 2 * m p 0 1 / B := by
    conv_lhs => rw [hm.eq_of_nhds, hI]
    simp [contract, Fin.sum_univ_four, seedRicciChartVariation,flatBondiVariation,arealInverse]
    ring
  have h (i j : Index) : W i j = -B*Q *
      ((2 * m p 0 1 / B / 2) * arealInverse B E Q i j -
        (arealInverse B E Q * seedRicciChartVariation m p * arealInverse B E Q) i j) := by
    dsimp only [W,faceKomarDensityInvRate,raise]
    rw [hT,hρ,hI,hm.eq_of_nhds]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      simp [h,seedRicciChartVariation,flatBondiVariation,arealInverse,hB.ne,hQ.ne']
    ring
  · intro i
    fin_cases i <;>
      simp [h,seedRicciChartVariation,flatBondiVariation,arealInverse,hB.ne,hQ.ne']
    ring
  all_goals
    simp [h,seedRicciChartVariation,flatBondiVariation,arealInverse]
    field_simp [hB.ne,hQ.ne'] <;> ring

variable {E' B' Q' : ℝ}

private theorem seedFlux_connection (hI : (g p)⁻¹ = arealInverse B E Q)
    (hr : matrixD g 1 p = !![-E',B',0,0; B',0,0,0; 0,0,Q',0; 0,0,0,Q'])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    let A := connectionVariation g m p 0
    A 1 1 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧ A 2 1 = 0 ∧ A 3 1 = 0 ∧
    A 2 2 = (m p 0 1 / B^2 * Q' - (matrixD m 1 p 2 2)/B) / 2 ∧
    A 2 3 = -(matrixD m 1 p 2 3)/B / 2 ∧ A 3 2 = -(matrixD m 1 p 2 3)/B / 2 ∧
    A 3 3 = (m p 0 1 / B^2 * Q' + (matrixD m 1 p 2 2)/B) / 2 := by
  intro A
  have hA (i j : Index) : A i j =
      (-(m p 0 1)/B^2 * connectionNumerator g p 1 i j +
        B⁻¹ * connectionNumerator m p 1 i j) / 2 := by
    change connectionVariation g m p 0 i j = _
    rw [connectionVariation, raise, hI,hm.eq_of_nhds]
    simp [seedRicciChartVariation,flatBondiVariation,arealInverse,Fin.sum_univ_four]
    ring
  have hD (i : Index) : matrixD m i p = matrixD (seedRicciChartVariation m) i p := by
    ext a b
    simp only [matrixD_apply]
    exact reciprocity_d4_germ (hm.fun_comp fun M => M a b) i
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [hA,connectionNumerator,hr,h₂,h₃,hD]
    simp [matrixD_apply,seedRicciChartVariation,flatBondiVariation,dconst,dneg] <;> ring

private theorem seedFlux_contraction_bondi (c : Constants) (φ : Function4)
    {u v : Source} (hB : B < 0) (hQ : 0 < Q)
    (hI : (g p)⁻¹ = arealInverse B E Q) (hρ : massElement (g p) = -B*Q)
    (hr : matrixD g 1 p = !![-E',B',0,0; B',0,0,0; 0,0,Q',0; 0,0,0,Q'])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hu : u.1 =ᶠ[𝓝 p] seedRicciChartVariation u.1)
    (hv : v.1 =ᶠ[𝓝 p] seedRicciChartVariation v.1) :
    seedFluxContraction c g φ u v 0 p =
      c.gamma⁻¹ * (-(u.1 p 0 1 * v.1 p 0 1) / B^2 * Q' -
        (u.1 p 2 2 * matrixD v.1 1 p 2 2 + u.1 p 2 3 * matrixD v.1 1 p 2 3) / Q) +
        Q * v.2 p * d4 u.2 1 p := by
  obtain ⟨h₀,h₀',h22,h23,h32,h33⟩ := seedFlux_rate hB hQ hI hρ hu
  obtain ⟨h11,h12,h13,h21,h31,hA22,hA23,hA32,hA33⟩ :=
    seedFlux_connection hI hr h₂ h₃ hv
  simp [seedFluxContraction,Fin.sum_univ_four,h₀,h₀',h22,h23,h32,h33,
    h11,h12,h13,h21,h31,hA22,hA23,hA32,hA33,densityInv,hI,hρ,arealInverse]
  field_simp [hB.ne,hQ.ne']
  ring

/-- In an areal Bondi germ the clock current uses only the radial
scalar derivatives and the two independent angular metric entries. -/
theorem seedFlux_current_bondi (c : Constants) {φ : Function4} {u v : Source}
    (hB : B < 0) (hQ : 0 < Q)
    (hg : g p = !![-E,B,0,0; B,0,0,0; 0,0,Q,0; 0,0,0,Q])
    (hr : matrixD g 1 p = !![-E',B',0,0; B',0,0,0; 0,0,Q',0; 0,0,0,Q'])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hgs : ContDiffAt ℝ 2 g p) (hφ : DifferentiableAt ℝ φ p)
    (hu : u.1 =ᶠ[𝓝 p] seedRicciChartVariation u.1)
    (hus : ContDiffAt ℝ 2 u.1 p) (hf : ContDiffAt ℝ 2 u.2 p)
    (hv : v.1 =ᶠ[𝓝 p] seedRicciChartVariation v.1)
    (hvs : ContDiffAt ℝ 2 v.1 p) (he : ContDiffAt ℝ 2 v.2 p) :
    einsteinScalarLagrangeCurrent c g φ u v 0 p =
      -((u.1 p 2 2 * matrixD v.1 1 p 2 2 + u.1 p 2 3 * matrixD v.1 1 p 2 3) -
        (v.1 p 2 2 * matrixD u.1 1 p 2 2 + v.1 p 2 3 * matrixD u.1 1 p 2 3)) / (Q*c.gamma) -
        Q * (u.2 p * d4 v.2 1 p - d4 u.2 1 p * v.2 p) := by
  obtain ⟨hI,hd,hρ⟩ := seedFlux_metric hB hQ hg
  rw [seedFluxContraction_current c (contDiffAt_metric_iff.mp hgs) hφ hd
    (contDiffAt_metric_iff.mp hus) (seedFlux_bondi_symm hu) (hf.differentiableAt (by norm_num))
    (contDiffAt_metric_iff.mp hvs) (seedFlux_bondi_symm hv) (he.differentiableAt (by norm_num)),
    seedFlux_contraction_bondi c φ hB hQ hI hρ hr h₂ h₃ hu hv,
    seedFlux_contraction_bondi c φ hB hQ hI hρ hr h₂ h₃ hv hu]
  ring

end QG.Scalar.Laboratory
