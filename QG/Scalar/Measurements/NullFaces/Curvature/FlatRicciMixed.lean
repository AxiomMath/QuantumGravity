import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial

/-! The mixed linearized vacuum Ricci coefficients at a stereographic pole. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (coordinate matrixD matrixD_apply d4_mul)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatIncomingStereographicMetric flatBondiVariation
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private arealInverse areal_inverse radius sphereFactor sphereFactor_pos rad_diff
  angular_metric_d4 sphere_d4 sphere_diff sphereLogSlope dsphereLogAtPole den_diff den_pos
  stereographicDenominator dcoord dconst dneg pole_coords
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem flatRicci_pole_angularJets (u r : ℝ) :
    let p := facePastArealPole u r
    let h (q : Four) := (radius q)^2*sphereFactor q
    (∀ i, d4 h i p = if i = 1 then 8*r else 0) ∧
    (∀ i j, d4 (d4 h j) i p =
      if i = 1 ∧ j = 1 then 8
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -16*r^2 else 0) := by
  intro p h
  obtain ⟨_,hr,hx,hy⟩ := pole_coords u r
  change radius p = r at hr
  have hSphere : sphereFactor p = 4 := by simp [p,sphereFactor,stereographicDenominator,hx,hy]
  have hLog₂ : sphereLogSlope 2 p = 0 := by simp [p,sphereLogSlope,hx]
  have hLog₃ : sphereLogSlope 3 p = 0 := by simp [p,sphereLogSlope,hy]
  have hSpD (i : Index) : d4 sphereFactor i p = 0 := by
    rw [sphere_d4,hLog₂,hLog₃]
    fin_cases i <;> simp
  have hrD (i : Index) : d4 radius i p = if i = 1 then 1 else 0 := by
    change d4 (coordinate 1) i p = _
    simpa only [eq_comm] using dcoord 1 i p
  have hD (j : Index) :
      d4 h j = ![fun _ => 0, fun q => 2*radius q*sphereFactor q,
        fun q => 2*h q*sphereLogSlope 2 q, fun q => 2*h q*sphereLogSlope 3 q] j := by
    funext q
    change d4 (fun q => (radius q)^2*sphereFactor q) j q = _
    rw [angular_metric_d4]
    fin_cases j <;> rfl
  constructor
  · intro i
    rw [hD]
    fin_cases i <;> simp [hSphere,hr,hLog₂,hLog₃]
    ring
  · intro i j
    have hAux (j : Index) (hj : j = 2 ∨ j = 3) (hj0 : sphereLogSlope j p = 0) :
        d4 (fun q => 2*h q*sphereLogSlope j q) i p =
          if j = i then -16*r^2 else 0 := by
      have hh : DifferentiableAt ℝ h p := ((rad_diff p).pow 2).mul (sphere_diff p)
      have hc : DifferentiableAt ℝ (coordinate j) p := (coordinate j).differentiableAt
      have hn : DifferentiableAt ℝ (fun q => (-2 : ℝ) * coordinate j q) p := hc.const_mul _
      have hl : DifferentiableAt ℝ (sphereLogSlope j) p := by
        unfold sphereLogSlope
        simp only [div_eq_mul_inv]
        exact hn.fun_mul ((den_diff p).inv (den_pos p).ne')
      rw [d4_mul (hh.const_mul 2) hl,dsphereLogAtPole u r j hj,hj0]
      rw [mul_zero,zero_add]
      dsimp only [h]
      rw [hr,hSphere]
      split_ifs <;> ring
    rw [hD]
    fin_cases j
    · simp [dconst]
    · change d4 (fun q => 2*radius q*sphereFactor q) i p = _
      rw [d4_mul ((rad_diff p).const_mul 2) (sphere_diff p),hSpD,mul_zero,add_zero]
      rw [d4_mul (differentiableAt_const _) (rad_diff p),dconst,hrD,hSphere]
      fin_cases i <;> norm_num
    · exact (hAux 2 (Or.inl rfl) hLog₂).trans (by fin_cases i <;> simp)
    · exact (hAux 3 (Or.inr rfl) hLog₃).trans (by fin_cases i <;> simp)

private theorem flatRicci_pole_firstJet (u r : ℝ) (i a b : Index) :
    let p := facePastArealPole u r
    d4 (fun q => flatIncomingStereographicMetric q a b) i p =
      if i = 1 ∧ ((a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3)) then 8*r else 0 := by
  intro p
  have h := (flatRicci_pole_angularJets u r).1
  fin_cases a <;> fin_cases b <;>
    simp [flatIncomingStereographicMetric,facePastArealMetric,p,dconst,h]

private theorem flatRicci_pole_secondJet (u r : ℝ) (i j a b : Index) :
    let p := facePastArealPole u r
    metricSecond flatIncomingStereographicMetric p i j a b =
      if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
        if i = 1 ∧ j = 1 then 8
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -16*r^2 else 0
      else 0 := by
  intro p
  have h := (flatRicci_pole_angularJets u r).2
  have hConst (z : ℝ) : (d4 (fun _ => z) j) = (fun _ => 0) := funext fun q => dconst z j q
  fin_cases a <;> fin_cases b <;>
    simp [metricSecond,flatIncomingStereographicMetric,facePastArealMetric,p,dconst,hConst,h]

private theorem flatRicci_pole_inverse (u r : ℝ) (hr : r ≠ 0) :
    (flatIncomingStereographicMetric (facePastArealPole u r))⁻¹ =
      arealInverse (-1) 1 (4*r^2) := by
  let p := facePastArealPole u r
  obtain ⟨_,hr',hx,hy⟩ := pole_coords u r
  have hF : sphereFactor p = 4 := by simp [p,sphereFactor,stereographicDenominator,hx,hy]
  have hR : radius p = r := hr'
  change (facePastArealMetric (fun _ => -1) (fun _ => 1) p)⁻¹ = _
  rw [areal_inverse (by norm_num) (hR.symm ▸ hr),hR,hF]
  simp only [mul_comm ((r : ℝ)^2) 4]

/-- Both mixed radial-angular coefficients with the literal stereographic
metric factor at the pole. The six variations are physical coordinate entries. -/
theorem flatBondi_mixedRicciVariation_of_chart
    (T L U₁ U₂ C S : Function4) (u r : ℝ) (hr : r ≠ 0)
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let R := ricciVariation flatIncomingStereographicMetric (flatBondiVariation T L U₁ U₂ C S) p
    2*R 1 2 = d4 (d4 L 1) 2 p - 2*d4 L 2 p/r - d4 (d4 U₁ 1) 1 p + 2*U₁ p/r^2 +
      (d4 (d4 C 1) 2 p + d4 (d4 S 1) 3 p - 2*(d4 C 2 p+d4 S 3 p)/r)/(4*r^2) ∧
    2*R 1 3 = d4 (d4 L 1) 3 p - 2*d4 L 3 p/r - d4 (d4 U₂ 1) 1 p + 2*U₂ p/r^2 +
      (d4 (d4 S 1) 2 p - d4 (d4 C 1) 3 p - 2*(d4 S 2 p-d4 C 3 p)/r)/(4*r^2) := by
  intro p R
  have hD := flatRicci_pole_firstJet u r
  have hDD (i j a b : Index) :
      d4 (d4 (fun q => flatIncomingStereographicMetric q a b) j) i (facePastArealPole u r) =
        if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
          if i = 1 ∧ j = 1 then 8
          else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -16*r^2 else 0
        else 0 := flatRicci_pole_secondJet u r i j a b
  have hInv := flatRicci_pole_inverse u r hr
  have hN (i : Index) : d4 (fun q => -C q) i = fun q => -d4 C i q :=
    funext fun q => dneg C i q
  have hZ (i : Index) : d4 (fun _ => (0 : ℝ)) i = fun _ => 0 :=
    funext fun q => dconst 0 i q
  have hL : ContDiffAt ℝ 2 L p := (contDiffAt_metric_iff.mp hm 0 1)
  have hL2 : d4 (d4 L 2) 1 p = d4 (d4 L 1) 2 p := d4_comm_at hL 2 1
  have hL3 : d4 (d4 L 3) 1 p = d4 (d4 L 1) 3 p := d4_comm_at hL 3 1
  dsimp only [p] at hL2 hL3
  change _ ∧ _
  constructor <;> dsimp only [R,p] <;>
    simp only [ricciVariation,Matrix.of_apply,ricciVariationQuadratic,connectionVariation,
      connectionDerivativeVariation,connectionDerivativeVariationLower,connectionNumeratorSecond,
      inverseDerivative,inverseDerivativeVariation,connection_eq_sum,connectionNumerator,raise,
      Matrix.mul_apply,Matrix.neg_apply,Matrix.add_apply,matrixD_apply,metricSecond,
      Fin.sum_univ_four] <;>
    simp [hD,hDD,hInv,arealInverse,flatBondiVariation,hN,hZ,dconst,dneg,hL2,hL3] <;>
    field_simp [hr] <;> ring

end QG.Scalar.Laboratory
