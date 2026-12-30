import QG.Scalar.Measurements.Area.Focusing.AreaFocusingScreenTrace
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingScreenProjection
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingTidalNull

/-! Coordinate matrices of the original affine generator, screen, and variations. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply unit_expansion)
open private metricPair_dot coordinate_unit from QG.Scalar.Fields.Reconstruction.CausalNormal
open private project_mul_self project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private tidalVector from QG.Scalar.Measurements.Area.Focusing.AreaFocusingScreenProjection
open private metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

def jacobiColumns {ι : Type*} (v : ι → Four) : Matrix Index ι ℝ :=
  Matrix.of fun i j => at4 (v j) i

def jacobiFrame (K : Four) (S : Axis → Four) : Tensor :=
  jacobiColumns (Fin.cases K S)

def jacobiProjectedColumns (P : Mat3) (F g : Tensor) (Y : Matrix Index Axis ℝ) : Mat3 :=
  P * Matrix.of (fun i j : Axis => (Fᵀ * g * Y) i.succ j)

def jacobiProjectedTidal (P : Mat3) (F g A : Tensor) : Mat3 :=
  P * Matrix.of (fun i j : Axis => (Fᵀ * g * A * F) i.succ j.succ) * P

theorem jacobiColumns_pair {ι κ : Type*} (g : Tensor) (v : ι → Four) (w : κ → Four)
    (i : ι) (j : κ) :
    ((jacobiColumns v)ᵀ * g * jacobiColumns w) i j = metricPair g (v i) (w j) := by
  rw [Matrix.mul_assoc, metricPair_dot]
  rfl

theorem jacobiColumns_tidal {ι : Type*} (g : Metric4) (p K : Four) (v : ι → Four) :
    affineTidalMatrix g p K * jacobiColumns v =
      jacobiColumns (fun j => tidalVector g p K (v j)) := by
  ext i j
  rw [show jacobiColumns (fun j => tidalVector g p K (v j)) i j =
      at4 (tidalVector g p K (v j)) i from rfl, ← coordinate_apply]
  simp only [tidalVector,map_sum,map_smul,coordinate_unit,smul_eq_mul,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

private theorem jacobiTidalFrame_zero_col (g : Metric4) (p K : Four) (S : Axis → Four)
    (i : Index) :
    ((jacobiFrame K S)ᵀ * g p * affineTidalMatrix g p K * jacobiFrame K S) i 0 = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have h (j : Index) : (affineTidalMatrix g p K * jacobiFrame K S) j 0 = 0 := by
    exact congrFun (affineTidalMatrix_generator g p K) j
  simp only [Matrix.mul_apply,h,mul_zero,Finset.sum_const_zero]

private theorem jacobiTidalFrame_zero_row {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    {p : Four} (hp : p ∈ O) (hG : ContDiffAt ℝ 2 g p) (K : Four) (S : Axis → Four)
    (i : Index) :
    ((jacobiFrame K S)ᵀ * g p * affineTidalMatrix g p K * jacobiFrame K S) 0 i = 0 := by
  rw [Matrix.mul_assoc (jacobiFrame K S)ᵀ]
  have h (j : Index) : ((jacobiFrame K S)ᵀ * (g p * affineTidalMatrix g p K)) 0 j = 0 := by
    exact congrFun (affineTidalMatrix_orthogonal hO hSym hInv hp hG K) j
  simp only [Matrix.mul_apply,h,zero_mul,Finset.sum_const_zero]

private theorem jacobiFrame_gram {g : Tensor} (hg : g.IsSymm) (K : Four) (S : Axis → Four)
    {n : Space3}
    (hK : metricPair g K K = 0)
    (hKS : ∀ v : Space3, ∀ i : Axis, v = axis i → metricPair g K (S i) = ⟪n,v⟫_ℝ)
    (hS : ∀ i j, metricPair g (S i) (S j) = ⟪axis i,axis j⟫_ℝ) :
    let F := jacobiFrame K S
    (Fᵀ * g * F) 0 0 = 0 ∧
      (∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i) ∧
      (∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i) ∧
      ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j := by
  have hKS' (i : Axis) : metricPair g K (S i) = n i := by
    rw [hKS _ i rfl]
    simp [axis, EuclideanSpace.inner_single_right]
  intro F
  simp only [F,jacobiFrame,jacobiColumns_pair,Fin.cases_zero,Fin.cases_succ,hK,hKS',true_and]
  refine ⟨fun _ => trivial,?_⟩
  constructor
  · intro i
    rw [metricPair_comm hg,hKS']
  · intro i j
    rw [hS]
    simp [axis, EuclideanSpace.inner_single_right,Matrix.one_apply,eq_comm]

/-- Padded projection preserves the mixed angular Gram form. -/
theorem jacobiProjected_mixedGram {n : Space3} (hn : ‖n‖ = 1) {F g : Tensor}
    (hg : g.IsSymm)
    (h00 : (Fᵀ * g * F) 0 0 = 0)
    (h0s : ∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i)
    (hs0 : ∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i)
    (hss : ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j)
    {Y Z : Matrix Index Axis ℝ}
    (hY : ∀ i, (Fᵀ * g * Y) 0 i = 0)
    (hZ : ∀ i, (Fᵀ * g * Z) 0 i = 0) :
    let P := Project n
    let M := jacobiProjectedColumns P F g Y + (1-P)
    let V := jacobiProjectedColumns P F g Z
    Mᵀ * V = Yᵀ * g * Z := by
  intro P M V
  let L := Matrix.of fun i j : Axis => (Fᵀ * g * Y) i.succ j
  let R := Matrix.of fun i j : Axis => (Fᵀ * g * Z) i.succ j
  have hP : P * P = P := project_mul_self n hn
  have hPt : Pᵀ = P := project_transpose n hn
  change (P * L + (1-P))ᵀ * (P * R) = _
  rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_sub,
      Matrix.transpose_one,hPt,add_mul,Matrix.mul_assoc Lᵀ P,
      ← Matrix.mul_assoc P P,hP,← Matrix.mul_assoc Lᵀ,
      ← Matrix.mul_assoc (1-P),sub_mul,one_mul,hP,sub_self,zero_mul,add_zero]
  exact (affineNullFrame_projected_product hn hg h00 h0s hs0 hss Y Z hY hZ).symm

/-- The projected tidal endomorphism has the same trace as the spacetime
tidal operator. -/
theorem jacobiProjectedTidal_trace {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    {p : Four} (hp : p ∈ O) (hG : ContDiffAt ℝ 2 g p) (K : Four) (S : Axis → Four)
    {n : Space3} (hn : ‖n‖ = 1)
    (hK : metricPair (g p) K K = 0)
    (hKS : ∀ i : Axis, metricPair (g p) K (S i) = ⟪n,axis i⟫_ℝ)
    (hS : ∀ i j, metricPair (g p) (S i) (S j) = ⟪axis i,axis j⟫_ℝ) :
    (jacobiProjectedTidal (Project n) (jacobiFrame K S) (g p)
      (affineTidalMatrix g p K)).trace = -metricPair (ricci g p) K K := by
  obtain ⟨h00,h0s,hs0,hss⟩ := jacobiFrame_gram (hSym p hp) K S hK
    (fun _ i h => h.symm ▸ hKS i) hS
  have h := affineNullFrame_trace hn h00 h0s hs0 hss
    (jacobiTidalFrame_zero_row hO hSym hInv hp hG K S)
    (jacobiTidalFrame_zero_col g p K S)
  rw [← affineTidalMatrix_trace]
  unfold jacobiProjectedTidal
  rw [Matrix.trace_mul_cycle,project_mul_self _ hn]
  exact h.symm

end QG.Scalar.Laboratory
