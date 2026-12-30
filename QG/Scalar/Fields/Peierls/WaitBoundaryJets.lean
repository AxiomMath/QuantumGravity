import QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential

/-! Joint smoothness of the geometric momentum and trace terms of the
canonical time potential. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Canonical.Energy (lapseOf_assemble shiftOf_assemble spatialBlock_assemble)
open private parameterCoordinate_smooth d4_eq_parameterCoordinate
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private matrix_det_smooth matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set (E × Four)} {h : E → Four → Mat3} {N : E → Function4}
  {V : E → Axis → Function4}

private theorem coordinateCut_contDiffOn (hO : IsOpen O) {F : E × Four → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) (i : Index) :
    ContDiffOn ℝ ∞ (fun z => d4 (fun q => F (z.1,q)) i z.2) O :=
  (parameterCoordinate_smooth hO hF i).congr fun _ hz => d4_eq_parameterCoordinate hO hF hz i

private theorem normalCut_contDiffOn (hO : IsOpen O) {F : E × Four → ℝ}
    (hF : ContDiffOn ℝ ∞ F O)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun z : E × Four => V z.1 i z.2) O) :
    ContDiffOn ℝ ∞ (fun z => normalD (V z.1) (fun q => F (z.1,q)) z.2) O := by
  unfold normalD
  exact (coordinateCut_contDiffOn hO hF 0).sub
    (ContDiffOn.sum fun i _ => (hV i).mul (coordinateCut_contDiffOn hO hF i.succ))

/-- Joint smoothness of the Legendre data for smooth ADM coefficients on
an open positive patch. -/
theorem boundaryJets_contDiffOn (c : Constants) (hO : IsOpen O)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z : E × Four => h z.1 z.2 i j) O)
    (hn : ContDiffOn ℝ ∞ (fun z : E × Four => N z.1 z.2) O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z : E × Four => V z.1 i z.2) O)
    (hp : ∀ z ∈ O, 0 < (h z.1 z.2).det ∧ 0 < N z.1 z.2) :
    let vol (z : E × Four) := boundarySpatialVolume (h z.1) z.2
    let K (z : E × Four) := Matrix.of (secondForm (h z.1) (N z.1) (V z.1) z.2)
    (ContDiffOn ℝ ∞ (fun z => vol z * boundaryMeanCurvature (h z.1) (N z.1) (V z.1) z.2) O) ∧
    (ContDiffOn ℝ ∞ (fun z => vol z / N z.1 z.2) O) ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun z => legendreMomentum c.gamma (h z.1 z.2) (K z) i j) O := by
  dsimp only
  let vol (z : E × Four) := boundarySpatialVolume (h z.1) z.2
  let H (z : E × Four) := h z.1 z.2
  let K (z : E × Four) := Matrix.of (secondForm (h z.1) (N z.1) (V z.1) z.2)
  have hd : ContDiffOn ℝ ∞ (fun z => (H z).det) O := by
    intro z hz
    exact (matrix_det_smooth (fun i j => (hh i j).contDiffAt (hO.mem_nhds hz))).contDiffWithinAt
  have hB (i j : Axis) : ContDiffOn ℝ ∞ (fun z => (H z)⁻¹ i j) O := by
    intro z hz
    exact (matrix_inv_smooth (fun a b => (hh a b).contDiffAt (hO.mem_nhds hz))
      (hp z hz).1.ne' i j).contDiffWithinAt
  have hvol : ContDiffOn ℝ ∞ vol O := hd.sqrt fun z hz => (hp z hz).1.ne'
  have hL (i j : Axis) : ContDiffOn ℝ ∞ (fun z : E × Four => shiftLower (h z.1) (V z.1) z.2 i j) O :=
    ContDiffOn.sum fun k _ => (hh i k).mul (coordinateCut_contDiffOn hO (hv k) j.succ)
  have hK (i j : Axis) : ContDiffOn ℝ ∞ (fun z => K z i j) O := by
    unfold K secondForm lapseCurvature
    simp only [Matrix.of_apply]
    exact ((((normalCut_contDiffOn hO (hh i j) hv).sub (hL j i)).sub (hL i j)).div_const 2).div hn
      (fun z hz => (hp z hz).2.ne')
  have htheta : ContDiffOn ℝ ∞ (fun z : E × Four => boundaryMeanCurvature (h z.1) (N z.1) (V z.1) z.2) O :=
    by
      change ContDiffOn ℝ ∞ (fun z => dot3 ((H z)⁻¹) (K z)) O
      unfold dot3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hB i j).mul (hK i j)
  refine ⟨hvol.mul htheta, hvol.div hn (fun z hz => (hp z hz).2.ne'), fun i j => ?_⟩
  have hBK (i j : Axis) : ContDiffOn ℝ ∞ (fun z => ((H z)⁻¹ * K z) i j) O :=
    by
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ => (hB i k).mul (hK k j)
  have htr : ContDiffOn ℝ ∞ (fun z => ((H z)⁻¹ * K z).trace) O :=
    ContDiffOn.sum fun k _ => hBK k k
  have hBKB : ContDiffOn ℝ ∞ (fun z => ((H z)⁻¹ * K z * (H z)⁻¹) i j) O :=
    by
      rw [show (fun z => ((H z)⁻¹ * K z * (H z)⁻¹) i j) =
        fun z => ∑ k, ((H z)⁻¹ * K z) i k * (H z)⁻¹ k j from rfl]
      exact ContDiffOn.sum fun k _ => (hBK i k).mul (hB k j)
  change ContDiffOn ℝ ∞ (fun z => legendreMomentum c.gamma (H z) (K z) i j) O
  simp only [legendreMomentum, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact (hvol.div_const c.gamma).mul (hBKB.sub (htr.mul (hB i j)))

/-- The scalar Legendre datum is jointly smooth on the same ADM patch. -/
theorem boundaryScalarPi_contDiffOn (hO : IsOpen O)
    {g : E → Metric4} {φ : E → Function4}
    (hReg : ∀ z ∈ O, g z.1 z.2 = assemble (h z.1 z.2) (N z.1 z.2) (fun i => V z.1 i z.2) ∧
      (h z.1 z.2).PosDef ∧ 0 < N z.1 z.2)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z : E × Four => h z.1 z.2 i j) O)
    (hn : ContDiffOn ℝ ∞ (fun z : E × Four => N z.1 z.2) O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z : E × Four => V z.1 i z.2) O)
    (hφ : ContDiffOn ℝ ∞ (fun z : E × Four => φ z.1 z.2) O) :
    ContDiffOn ℝ ∞ (fun z : E × Four => scalarPi (g z.1,φ z.1) z.2) O := by
  let H (z : E × Four) := h z.1 z.2
  have hd : ContDiffOn ℝ ∞ (fun z => (H z).det) O := by
    intro z hz
    exact (matrix_det_smooth (fun i j => (hh i j).contDiffAt (hO.mem_nhds hz))).contDiffWithinAt
  have hR := (hd.sqrt fun z hz => (hReg z hz).2.1.det_pos.ne').div hn fun z hz => (hReg z hz).2.2.ne'
  apply (hR.mul (normalCut_contDiffOn hO hφ hv)).congr
  intro z hz
  have h := hReg z hz
  change scalarPi (g z.1,φ z.1) z.2 = _
  unfold scalarPi
  simp only [h.1]
  rw [lapseOf_assemble _ _ _ h.2.1 h.2.2, shiftOf_assemble _ _ _ h.2.1, spatialBlock_assemble]
  rfl

end

end QG.Scalar.Fields
