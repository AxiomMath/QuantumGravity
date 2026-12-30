import QG.Scalar.Scattering.Trees.Vertices.WardDifferentialFrame

/-! Algebraic coordinate changes for the canonical Ricci tensor. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering.WardFrame
open QG.ScalarModel

variable {R : Type} [CommRing R] (D : WardFrame R)

structure CoordinateChange where
  pull : R →+* R
  jacobian : Tensor R
  inverse : Tensor R
  left_inv : inverse * jacobian = 1
  right_inv : jacobian * inverse = 1
  chain : ∀ i x, D.diff i (pull x) = ∑ a, jacobian a i * pull (D.diff a x)
  mixed : ∀ a i j, D.diff i (jacobian a j) = D.diff j (jacobian a i)

namespace CoordinateChange

variable {D} (C : CoordinateChange D)

private theorem mapMat_add (G H : Tensor R) : (G + H).map C.pull = G.map C.pull + H.map C.pull := by
  ext a b
  simp

private theorem mapMat_sub (G H : Tensor R) : (G - H).map C.pull = G.map C.pull - H.map C.pull := by
  ext a b
  simp

private theorem mapMat_mul (G H : Tensor R) : (G * H).map C.pull = G.map C.pull * H.map C.pull := by
  ext a b
  simp [Matrix.mul_apply, map_sum]

def pullTensor (g : Tensor R) : Tensor R := C.jacobianᵀ * g.map C.pull * C.jacobian

def pullInverse (h : Tensor R) : Tensor R := C.inverse * h.map C.pull * C.inverseᵀ

theorem pullTensor_symm {g : Tensor R} (hs : gᵀ = g) : (C.pullTensor g)ᵀ = C.pullTensor g := by
  simp [pullTensor, Matrix.transpose_mul, ← Matrix.transpose_map, hs, mul_assoc]

theorem pullInverse_left {g h : Tensor R} (ihg : h * g = 1) :
    C.pullInverse h * C.pullTensor g = 1 := by
  have ht : C.inverseᵀ * C.jacobianᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose C.right_inv
  have hm : h.map C.pull * g.map C.pull = 1 := by
    rw [← C.mapMat_mul, ihg]
    exact Matrix.map_one C.pull (map_zero C.pull) (map_one C.pull)
  unfold pullInverse pullTensor
  calc
    _ = C.inverse * h.map C.pull * (C.inverseᵀ * C.jacobianᵀ) * g.map C.pull * C.jacobian := by noncomm_ring
    _ = _ := by rw [ht, mul_one, mul_assoc C.inverse, hm, mul_one, C.left_inv]

theorem pullInverse_right {g h : Tensor R} (igh : g * h = 1) :
    C.pullTensor g * C.pullInverse h = 1 := by
  have ht : C.jacobianᵀ * C.inverseᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose C.left_inv
  have hm : g.map C.pull * h.map C.pull = 1 := by
    rw [← C.mapMat_mul, igh]
    exact Matrix.map_one C.pull (map_zero C.pull) (map_one C.pull)
  unfold pullInverse pullTensor
  calc
    _ = C.jacobianᵀ * g.map C.pull * (C.jacobian * C.inverse) * h.map C.pull * C.inverseᵀ := by noncomm_ring
    _ = _ := by rw [C.right_inv, mul_one, mul_assoc C.jacobianᵀ, hm, mul_one, ht]

def connectionForms (Γ : Index → Tensor R) (i : Index) : Tensor R :=
  ∑ a, C.jacobian a i • (Γ a).map C.pull

def pullConnection (Γ : Index → Tensor R) (i : Index) : Tensor R :=
  C.inverse * (D.dMat i C.jacobian + C.connectionForms Γ i * C.jacobian)

theorem pullConnection_intertwines (Γ : Index → Tensor R) (i : Index) :
    C.jacobian * C.pullConnection Γ i = D.dMat i C.jacobian + C.connectionForms Γ i * C.jacobian := by
  rw [pullConnection, ← mul_assoc, C.right_inv, one_mul]

theorem pullConnection_torsion {Γ : Index → Tensor R} (ht : TorsionFree Γ) :
    TorsionFree (C.pullConnection Γ) := by
  intro a i j
  have h (b : Index) : (C.connectionForms Γ i * C.jacobian) b j =
      (C.connectionForms Γ j * C.jacobian) b i := by
    simp only [connectionForms, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [ht b d c]
      ring
  rw [pullConnection, pullConnection, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Matrix.add_apply, Matrix.add_apply, D.dMat_apply, D.dMat_apply, C.mixed b i j, h b]

theorem dMat_chain (g : Tensor R) (i : Index) :
    D.dMat i (g.map C.pull) = ∑ a, C.jacobian a i • (D.dMat a g).map C.pull := by
  ext a b
  simpa only [dMat_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    C.chain i (g a b)

theorem pullConnection_compatible {g : Tensor R} {Γ : Index → Tensor R}
    (hC : D.Compatible g Γ) : D.Compatible (C.pullTensor g) (C.pullConnection Γ) := by
  intro i
  let B := C.connectionForms Γ i
  let J := C.jacobian
  let P := g.map C.pull
  let F := C.pullConnection Γ i
  have hB : D.dMat i P = Bᵀ * P + P * B := by
    change D.dMat i (g.map C.pull) = Bᵀ * P + P * B
    rw [C.dMat_chain]
    simp only [P, B, show ∀ a, D.dMat a g = (Γ a)ᵀ * g + g * Γ a from hC,
      C.mapMat_add, C.mapMat_mul, Matrix.transpose_map,
      connectionForms, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, Finset.sum_add_distrib]
  have hF : J * F = D.dMat i J + B * J := C.pullConnection_intertwines Γ i
  have hFt : Fᵀ * Jᵀ = (D.dMat i J)ᵀ + Jᵀ * Bᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_add] using congrArg Matrix.transpose hF
  change D.dMat i (Jᵀ * P * J) = Fᵀ * (Jᵀ * P * J) + (Jᵀ * P * J) * F
  rw [D.dMat_mul, D.dMat_mul, D.dMat_transpose, hB]
  calc
    _ = ((D.dMat i J)ᵀ + Jᵀ * Bᵀ) * P * J + Jᵀ * P * (D.dMat i J + B * J) := by noncomm_ring
    _ = _ := by rw [← hFt, ← hF]; noncomm_ring

theorem pull_connection_eq (half : R) (hhalf : half + half = 1) {g h : Tensor R}
    (hs : gᵀ = g) (ihg : h * g = 1) (igh : g * h = 1) (i : Index) :
    C.pullConnection (D.connection half g h) i = D.connection half (C.pullTensor g) (C.pullInverse h) i :=
  D.connection_unique half hhalf (C.pullTensor_symm hs) (C.pullInverse_left ihg)
    (C.pullConnection_compatible (D.connection_compatible half hhalf hs igh))
    (C.pullConnection_torsion (D.connection_torsionFree half hs)) i

private theorem forms_extDiff (Γ : Index → Tensor R) (i j : Index) :
    D.dMat i (C.connectionForms Γ j) - D.dMat j (C.connectionForms Γ i) =
      ∑ a, ∑ b, (C.jacobian a i * C.jacobian b j) •
        ((D.dMat a (Γ b) - D.dMat b (Γ a)).map C.pull) := by
  let J := C.jacobian
  have hchain (i j : Index) : D.dMat i (C.connectionForms Γ j) =
      ∑ a, ((D.diff i (J a j)) • (Γ a).map C.pull + J a j • D.dMat i ((Γ a).map C.pull)) := by
    simp only [connectionForms, D.dMat_sum, D.dMat_smul, J]
  have hcancel : D.dMat i (C.connectionForms Γ j) - D.dMat j (C.connectionForms Γ i) =
      (∑ a, J a j • D.dMat i ((Γ a).map C.pull)) -
        ∑ a, J a i • D.dMat j ((Γ a).map C.pull) := by
    rw [hchain i j, hchain j i, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [C.mixed a i j]; abel
  have hterm (i j : Index) : (∑ a, J a j • D.dMat i ((Γ a).map C.pull)) =
      ∑ a, ∑ b, (J a i * J b j) • (D.dMat a (Γ b)).map C.pull := by
    simp_rw [C.dMat_chain, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  have hswap : (∑ a, ∑ b, (J a j * J b i) • (D.dMat a (Γ b)).map C.pull) =
      ∑ a, ∑ b, (J a i * J b j) • (D.dMat b (Γ a)).map C.pull := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (J b j)]
  rw [hcancel, hterm i j, hterm j i, hswap]
  simp only [C.mapMat_sub, smul_sub, Finset.sum_sub_distrib, J]

private theorem forms_commutator (Γ : Index → Tensor R) (i j : Index) :
    C.connectionForms Γ i * C.connectionForms Γ j - C.connectionForms Γ j * C.connectionForms Γ i =
      ∑ a, ∑ b, (C.jacobian a i * C.jacobian b j) •
        ((Γ a * Γ b - Γ b * Γ a).map C.pull) := by
  let J := C.jacobian
  have hterm (i j : Index) : C.connectionForms Γ i * C.connectionForms Γ j =
      ∑ a, ∑ b, (J a i * J b j) • ((Γ a * Γ b).map C.pull) := by
    simp only [connectionForms, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Finset.smul_sum, smul_smul, Matrix.map_mul, J]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  have hswap : (∑ a, ∑ b, (J a j * J b i) • ((Γ a * Γ b).map C.pull)) =
      ∑ a, ∑ b, (J a i * J b j) • ((Γ b * Γ a).map C.pull) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (J b j)]
  rw [hterm i j, hterm j i, hswap]
  simp only [C.mapMat_sub, smul_sub, Finset.sum_sub_distrib, J]

theorem curvature_pullback (Γ : Index → Tensor R) (i j : Index) :
    C.jacobian * D.curvature (C.pullConnection Γ) i j =
      (∑ a, ∑ b, (C.jacobian a i * C.jacobian b j) • (D.curvature Γ a b).map C.pull) * C.jacobian := by
  rw [D.curvature_connection_change (C.pullConnection_intertwines Γ)]
  congr 1
  unfold curvature
  rw [add_sub_assoc, C.forms_extDiff, C.forms_commutator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [add_sub_assoc, C.mapMat_add, smul_add]

private def curvatureEnd (Γ : Index → Tensor R) (i j : Index) : Tensor R :=
  Matrix.of fun a k => ∑ b, ∑ d, C.jacobian b j * C.jacobian d i *
    C.pull (D.curvature Γ k b a d)

private theorem curvatureEnd_trace (Γ : Index → Tensor R) (i j : Index) :
    (C.curvatureEnd Γ i j).trace = C.pullTensor (D.ricci Γ) i j := by
  simp only [curvatureEnd, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pullTensor, ricci, Matrix.map_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring

private def curvatureColumn (Γ : Index → Tensor R) (i j : Index) : Tensor R :=
  Matrix.of fun a k => D.curvature Γ k j a i

private theorem curvatureColumn_trace (Γ : Index → Tensor R) (i j : Index) :
    (curvatureColumn (D := D) Γ i j).trace = D.ricci Γ i j := rfl

theorem ricci_pullback (Γ : Index → Tensor R) :
    D.ricci (C.pullConnection Γ) = C.pullTensor (D.ricci Γ) := by
  ext i j
  rw [← curvatureColumn_trace, ← C.curvatureEnd_trace]
  have hconj : C.jacobian * curvatureColumn (D := D) (C.pullConnection Γ) i j =
      C.curvatureEnd Γ i j * C.jacobian := by
    ext a k
    have he := congrArg (fun M : Tensor R => M a i) (C.curvature_pullback Γ k j)
    simp only [curvatureColumn, Matrix.mul_apply, Matrix.of_apply]
    rw [show (∑ r, C.jacobian a r * D.curvature (C.pullConnection Γ) k j r i) =
      (C.jacobian * D.curvature (C.pullConnection Γ) k j) a i from rfl, he]
    simp only [curvatureEnd, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => by ring
  have h := congrArg (fun M : Tensor R => C.inverse * M) hconj
  simp only [← mul_assoc, C.left_inv, one_mul] at h
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, C.right_inv, Matrix.one_mul]

end CoordinateChange
end QG.Scalar.Scattering.WardFrame
