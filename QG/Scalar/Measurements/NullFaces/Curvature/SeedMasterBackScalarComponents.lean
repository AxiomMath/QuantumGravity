import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarComponents

/-! The four first-variation scalar current components in rotated Bondi coordinates. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param polarFrame radialMap)
open QG.Canonical.Null (Bondi)
open QG.Scalar.Geometry.Gauge (pullMetric pullMetric_eq)
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private base radius sphereFactor sphereFactor_pos stereo base_d4 from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_tangent_zero
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric SeedDiamondRawInputs.seedRicci_chart_bondi
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedMasterScalarCurrent_entries
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarComponents
open private radialSliceDeriv radialSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The quotient components of the linearized scalar current contain the
clock variation, while the two angular components contain the negative shift. -/
theorem SeedDiamondRawInputs.seedMaster_backScalarComponents
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (v : Source) (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    Bondi D v.1 → base p ∈ D.patch →
    (v.1 (flatRicci_chart D.q O p)).IsSymm →
        let Y := flatRicci_chart D.q O
        let G := seedRicciArealMetric D
        let K := pullMetric Y v.1
        let Φ := D.φ ∘ base
        let Ψ := v.2 ∘ Y
        let a := base p
        let r := a.2
        let F := sphereFactor p
        let w := seedRicciClock D v.1 (flatRicciChartCut O p)
        let φr := radialSliceDeriv D.φ a
        let U (i : Index) := flatRicciCovectorChart O (seedSphereShift D v.1) i p
        (G p).det < 0 ∧
        ∀ i : Index, seedMasterScalarCurrent G K Φ Ψ i p =
          ![-(r^2*F) * d4 Ψ 1 p,
            -(r^2*F) * d4 Ψ 0 p + r*D.V a*F*d4 Ψ 1 p + r*w*F*φr,
            D.k a*d4 Ψ 2 p - U 2*φr,
            D.k a*d4 Ψ 3 p - U 3*φr] i := by
  intro D hBondi hp hSymV Y G K Φ Ψ a r F w φr U
  let k := D.k a
  let V := D.V a
  have hk : 0 < k := (D.chart.2.2.2 a hp).1
  have hr : 0 < r := hp.2.2
  have hF : 0 < F := sphereFactor_pos p
  have hYp : Y p = radialMap D.q a (O (stereo p)) := flatRicci_chart_point D.q O p
  obtain ⟨hSym,h11,h12,h13,hTr⟩ := SeedDiamondRawInputs.seedRicci_chart_bondi
    P hχ hz O v.1 hp hBondi hSymV
  change (K p).IsSymm at hSym
  change K p 1 1 = 0 at h11
  change K p 1 2 = 0 at h12
  change K p 1 3 = 0 at h13
  have h33 : K p 3 3 = -K p 2 2 := by linarith
  have h21 := (hSym.apply 1 2).trans h12
  have h31 := (hSym.apply 1 3).trans h13
  have hK : K p = !![K p 0 0,K p 0 1,K p 0 2,K p 0 3;
      K p 0 1,0,0,0; K p 0 2,0,K p 2 2,K p 2 3; K p 0 3,0,K p 2 3,-K p 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11,h12,h13,h21,h31,h33, hSym.apply 0 1,
      hSym.apply 0 2,hSym.apply 0 3,hSym.apply 2 3,Matrix.cons_val_three]
  have hg : G p = !![-(k*(V/r)),-k,0,0; -k,0,0,0; 0,0,r^2*F,0; 0,0,0,r^2*F] := rfl
  have hDiff : DifferentiableAt ℝ D.φ a :=
    ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)).differentiableAt_one
  have hφ (i : Index) := base_d4 hDiff i
  have hφ₁ : d4 Φ 1 p = φr := by
    rw [show d4 Φ 1 p = _ from hφ 1]
    exact (radialSliceDeriv_eq hDiff).symm
  have hφ₂ : d4 Φ 2 p = 0 := hφ 2
  have hφ₃ : d4 Φ 3 p = 0 := hφ 3
  have hFields := seedSphere_chart_fields D v.1 O hp
  have hShift₂ : K p 0 2 = -U 2 := hFields.2.1 2 (Or.inl rfl)
  have hShift₃ : K p 0 3 = -U 3 := hFields.2.1 3 (Or.inr rfl)
  have h00 : K p 0 0 = metricPair (v.1 (radialMap D.q a (O (stereo p))))
      (polarFrame D.q a (O (stereo p)) (1,0) 0) (polarFrame D.q a (O (stereo p)) (1,0) 0) := by
    have hD := seedRicci_chart_derivative O
      ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp)) 0
    change fderiv ℝ Y p (unit4 0) = _ at hD
    rw [flatRicci_tangent_zero _ _ (Or.inl rfl), map_zero, flatRicci_directions] at hD
    simp only [K,pullMetric_eq,Matrix.of_apply,hYp,hD,a,Matrix.cons_val_zero]
  have hClock : -r * K p 0 0 / k + V * K p 0 1 / k = w := by
    rw [h00,show K p 0 1 = _ from hFields.1]
    dsimp only [r,k,V,w,seedRicciClock,flatRicciChartCut,a]
    field_simp [show D.k (base p) ≠ 0 from hk.ne'] ; ring
  obtain ⟨hDet,hComponents⟩ := seedMasterScalarCurrent_entries (ψ := Ψ) hk hr hF hg hK hφ₂ hφ₃
  refine ⟨hDet, fun i => ?_⟩
  rw [hComponents i, hClock, hφ₁, hShift₂, hShift₃]
  simp only [neg_mul,sub_eq_add_neg,k,V]

end QG.Scalar.Laboratory
