import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificateBase

namespace QG.Scalar.Scattering.RecoilCertificate
open ScalarModel

def mulFast (a b : ℚ) : ℚ := if a = 0 then 0 else if b = 0 then 0 else a * b

theorem mulFast_eq (a b : ℚ) : mulFast a b = a * b := by
  by_cases ha : a = 0
  · simp [mulFast, ha]
  by_cases hb : b = 0 <;> simp [mulFast, ha, hb]

def jetMulFast (f g : Subset → ℚ) (A : Subset) : ℚ :=
  ∑ B ∈ A.powerset, mulFast (f B) (g (A \ B))

theorem jetMulFast_eq (f g : Subset → ℚ) (A : Subset) :
    jetMulFast f g A = jetMul f g A := by simp only [jetMulFast, jetMul, mulFast_eq]

def inverseFast (g h : Tensor) : Tensor := fun A i j =>
  if A.Nonempty then
    -(∑ B ∈ A.ssubsets, ∑ k, mulFast (h B i k) (g (A \ B) k j)) *
      (if j = 0 then -1 else 1)
  else metricEta i j

theorem inverseFast_eq (g h : Tensor) : inverseFast g h = inverseStep g h := by
  funext A i j
  simp only [inverseFast, inverseStep, mulFast_eq]
  split
  · unfold metricEta
    rw [Matrix.mul_diagonal]
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply]
  · rfl

abbrev SignedPermutation := ℤ × Index × Index × Index × Index

private def permData (σ : Equiv.Perm Index) : SignedPermutation :=
  ((Equiv.Perm.sign σ : ℤ), σ 0, σ 1, σ 2, σ 3)

private def signedPerms : List SignedPermutation :=
  [(1, 0, 1, 2, 3), (-1, 0, 1, 3, 2), (-1, 0, 2, 1, 3), (1, 0, 2, 3, 1),
   (1, 0, 3, 1, 2), (-1, 0, 3, 2, 1), (-1, 1, 0, 2, 3), (1, 1, 0, 3, 2),
   (1, 1, 2, 0, 3), (-1, 1, 2, 3, 0), (-1, 1, 3, 0, 2), (1, 1, 3, 2, 0),
   (1, 2, 0, 1, 3), (-1, 2, 0, 3, 1), (-1, 2, 1, 0, 3), (1, 2, 1, 3, 0),
   (1, 2, 3, 0, 1), (-1, 2, 3, 1, 0), (-1, 3, 0, 1, 2), (1, 3, 0, 2, 1),
   (1, 3, 1, 0, 2), (-1, 3, 1, 2, 0), (-1, 3, 2, 0, 1), (1, 3, 2, 1, 0)]

private theorem permData_univ :
    ((Finset.univ : Finset (Equiv.Perm Index)).val.map permData) =
      (signedPerms : Multiset SignedPermutation) := by
  decide +kernel

private theorem signedPerms_sum (f : SignedPermutation → ℚ) :
    (signedPerms.map f).sum = ∑ σ, f (permData σ) := by
  change ((signedPerms : Multiset SignedPermutation).map f).sum = _
  rw [← permData_univ, Multiset.map_map]
  rfl

private def detEntry (g : Tensor) (A : Subset) (row : SignedPermutation) : ℚ :=
  let (sgn, i, j, k, l) := row
  (sgn : ℚ) *
    (∑ B ∈ A.powerset, mulFast (g B i 0)
      (∑ C ∈ (A \ B).powerset, mulFast (g C j 1)
        (∑ D ∈ ((A \ B) \ C).powerset, mulFast (g D k 2) (g (((A \ B) \ C) \ D) l 3))))

def detFast (g : Tensor) : Subset → ℚ := fun A =>
  (signedPerms.map (detEntry g A)).sum

theorem detFast_eq (g : Tensor) : detFast g = metricDeterminantJet g := by
  funext A
  rw [detFast, signedPerms_sum]
  simp only [detEntry, permData, metricDeterminantJet, mulFast_eq, Finset.mul_sum, mul_assoc]

def christoffelFast (d : Subset → Index → ℚ) (g h : Tensor) : Connection :=
  fun a i j A => half * ∑ b, jetMulFast (fun B => h B a b) (fun B =>
    jetD d i (fun C => g C b j) B + jetD d j (fun C => g C b i) B -
      jetD d b (fun C => g C i j) B) A

theorem christoffelFast_eq (d : Subset → Index → ℚ) (g h : Tensor) :
    christoffelFast d g h = jetChristoffel half d g h := by
  funext a i j A
  simp only [christoffelFast, jetChristoffel, jetMulFast_eq]

def ricciFast (d : Subset → Index → ℚ) (Γ : Connection) : Tensor :=
  fun A i j => -(∑ a,
    (jetD d a (Γ a j i) A - jetD d j (Γ a a i) A +
      ∑ b, (jetMulFast (Γ a a b) (Γ b j i) A - jetMulFast (Γ a j b) (Γ b a i) A)))

theorem ricciFast_eq (d : Subset → Index → ℚ) (Γ : Connection) :
    ricciFast d Γ = (fun A => (-1 : ℚ) • jetRicci d Γ A) := by
  funext A i j
  simp only [ricciFast, jetRicci, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    neg_one_mul, jetMulFast_eq]

def boxFast (d : Subset → Index → ℚ) (h : Tensor) (Γ : Connection) (φ : Subset → ℚ) :
    Subset → ℚ := fun A =>
  -(∑ i, ∑ j, jetMulFast (fun B => h B i j) (fun B => jetD d i (jetD d j φ) B -
    ∑ a, jetMulFast (Γ a i j) (jetD d a φ) B) A)

theorem boxFast_eq (d : Subset → Index → ℚ) (h : Tensor) (Γ : Connection) (φ : Subset → ℚ) :
    boxFast d h Γ φ = (fun B => (-1 : ℚ) * jetBox d h Γ φ B) := by
  funext A
  simp only [boxFast, jetBox, jetMulFast_eq, neg_one_mul]

def matrixMulFast (f g : Tensor) : Tensor := fun A i j =>
  ∑ B ∈ A.powerset, ∑ k, mulFast (f B i k) (g (A \ B) k j)

theorem matrixMulFast_eq (f g : Tensor) : matrixMulFast f g = jetMatrixMul f g := by
  funext A i j
  simp only [matrixMulFast, jetMatrixMul, Matrix.sum_apply, Matrix.mul_apply, mulFast_eq]

def traceFast (f g : Tensor) : Subset → ℚ := fun A =>
  ∑ i : Index, ∑ j : Index, jetMulFast (fun B => f B i j) (fun B => g B i j) A

theorem traceFast_eq (f g : Tensor) : traceFast f g = jetTrace f g := by
  funext A
  simp only [traceFast, jetTrace, jetMulFast_eq]

end QG.Scalar.Scattering.RecoilCertificate
