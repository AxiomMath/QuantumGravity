import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialMasks

/-! Mask-indexed convolutions for the checked symbolic Euler calculation. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel
open RecoilCertificate (Subset fromMask maskOf masks)

variable {K : Type} [CommRing K] [DecidableEq K]

abbrev MaskTensor (K : Type) := ℕ → Matrix Index Index K
abbrev MaskConnection (K : Type) := Index → Index → Index → ℕ → K

def read {V : Type} (f : ℕ → V) (A : Subset) : V := f (maskOf A)

def readΓ (f : MaskConnection K) (a i j : Index) : Subset → K := read (f a i j)

def times (a b : K) : K := if a = 0 then 0 else if b = 0 then 0 else a * b

theorem times_eq (a b : K) : times a b = a * b := by
  by_cases ha : a = 0
  · simp [times, ha]
  by_cases hb : b = 0 <;> simp [times, ha, hb]

def convolution (f g : ℕ → K) (m : ℕ) : K :=
  ((splits m).map fun (b, c) => times (f b) (g c)).sum

theorem read_convolution (f g : ℕ → K) : read (convolution f g) = jetMul (read f) (read g) := by
  funext A
  simp only [read, convolution, splits_sum, encodeSplit, times_eq, jetMul]

def derivative (d : ℕ → Index → K) (i : Index) (f : ℕ → K) (m : ℕ) : K :=
  times (d m i) (f m)

theorem read_derivative (d : ℕ → Index → K) (i : Index) (f : ℕ → K) :
    read (derivative d i f) = jetD (read d) i (read f) := by
  funext A
  simp only [read, derivative, times_eq, jetD]

def metricStep (u : ℕ → JetMode K) (m : ℕ) : Matrix Index Index K :=
  (if m = 0 then metricEta else 0) + (u m).1

private theorem mask_zero_iff (A : Subset) : maskOf A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    rw [← fromMask_maskOf A, h]
    decide +kernel
  · rintro rfl
    decide +kernel

omit [DecidableEq K] in
theorem read_metricStep (u : ℕ → JetMode K) : read (metricStep u) = jetMetric 1 (read u) := by
  funext A
  simp only [read, metricStep, jetMetric, mask_zero_iff, one_smul]

def inverseStep (g h : MaskTensor K) : MaskTensor K := fun m i j =>
  if m = 0 then metricEta i j else
    -((properSplits m).map fun (b,c) => ∑ k, times (h b i k) (g c k j)).sum *
      (if j = 0 then -1 else 1)

theorem read_inverseStep (g h : MaskTensor K) (A : Subset) :
    read (inverseStep g h) A =
      if A.Nonempty then -(∑ B ∈ A.ssubsets, read h B * read g (A \ B)) * metricEta else metricEta := by
  funext i j
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [read, inverseStep, (mask_zero_iff ∅).2 rfl]
  have hn : maskOf A ≠ 0 := fun h => hA.ne_empty ((mask_zero_iff A).mp h)
  simp only [read, inverseStep, ite_eq_left hA, ite_eq_right hn, properSplits_sum, encodeSplit, times_eq]
  unfold metricEta
  rw [Matrix.mul_diagonal]
  simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply]

def volumeStep (half : K) (d v : ℕ → K) (m : ℕ) : K :=
  if m = 0 then 1 else
    (-d m - ((innerSplits m).map fun (b,c) => times (v b) (v c)).sum) * half

theorem read_volumeStep (half : K) (d v : ℕ → K) (A : Subset) :
    read (volumeStep half d v) A =
      if A.Nonempty then (-read d A - ∑ B ∈ A.ssubsets.erase ∅,
        read v B * read v (A \ B)) * half else 1 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [read, volumeStep, (mask_zero_iff ∅).2 rfl]
  have hn : maskOf A ≠ 0 := fun h => hA.ne_empty ((mask_zero_iff A).mp h)
  simp only [read, volumeStep, ite_eq_left hA, ite_eq_right hn, innerSplits_sum, encodeSplit, times_eq]

def christoffel (half : K) (d : ℕ → Index → K) (g h : MaskTensor K) : MaskConnection K :=
  fun a i j m => half * ∑ b, convolution (fun n => h n a b) (fun n =>
    derivative d i (fun c => g c b j) n + derivative d j (fun c => g c b i) n -
      derivative d b (fun c => g c i j) n) m

theorem read_christoffel (half : K) (d : ℕ → Index → K) (g h : MaskTensor K) :
    readΓ (christoffel half d g h) = jetChristoffel half (read d) (read g) (read h) := by
  funext a i j A
  change half * ∑ b, read (convolution (fun n => h n a b) (fun n =>
    derivative d i (fun c => g c b j) n + derivative d j (fun c => g c b i) n -
      derivative d b (fun c => g c i j) n)) A = _
  simp only [read_convolution, jetChristoffel]
  simp only [read, derivative, jetD, times_eq]
  rfl

def ricci (d : ℕ → Index → K) (Γ : MaskConnection K) : MaskTensor K :=
  fun m i j => -(∑ a, (derivative d a (Γ a j i) m - derivative d j (Γ a a i) m +
    ∑ b, (convolution (Γ a a b) (Γ b j i) m - convolution (Γ a j b) (Γ b a i) m)))

theorem read_ricci (d : ℕ → Index → K) (Γ : MaskConnection K) :
    read (ricci d Γ) = (fun A => (-1 : K) • jetRicci (read d) (readΓ Γ) A) := by
  funext A i j
  change -(∑ a, (read (derivative d a (Γ a j i)) A - read (derivative d j (Γ a a i)) A +
    ∑ b, (read (convolution (Γ a a b) (Γ b j i)) A - read (convolution (Γ a j b) (Γ b a i)) A))) = _
  simp only [read_derivative, read_convolution, jetRicci, readΓ, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, neg_one_mul]

def grad (d : ℕ → Index → K) (φ : ℕ → K) : MaskTensor K :=
  fun m i j => -convolution (derivative d i φ) (derivative d j φ) m

theorem read_grad (d : ℕ → Index → K) (φ : ℕ → K) :
    read (grad d φ) = (fun A => (-1 : K) • jetGradProduct (read d) (read φ) A) := by
  funext A i j
  change -read (convolution (derivative d i φ) (derivative d j φ)) A = _
  simp only [read_convolution, read_derivative, jetGradProduct, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, neg_one_mul]

def wave (d : ℕ → Index → K) (h : MaskTensor K) (Γ : MaskConnection K) (φ : ℕ → K) :
    ℕ → K := fun m =>
  -(∑ i, ∑ j, convolution (fun n => h n i j) (fun n => derivative d i (derivative d j φ) n -
    ∑ a, convolution (Γ a i j) (derivative d a φ) n) m)

theorem read_wave (d : ℕ → Index → K) (h : MaskTensor K) (Γ : MaskConnection K) (φ : ℕ → K) :
    read (wave d h Γ φ) = (fun B => (-1 : K) * jetBox (read d) (read h) (readΓ Γ) (read φ) B) := by
  funext A
  change -(∑ i, ∑ j, read (convolution (fun n => h n i j)
    (fun n => derivative d i (derivative d j φ) n -
      ∑ a, convolution (Γ a i j) (derivative d a φ) n)) A) = _
  simp only [read_convolution, jetBox, neg_one_mul]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext B
  change read (derivative d i (derivative d j φ)) B -
    (∑ a, read (convolution (Γ a i j) (derivative d a φ)) B) = _
  simp only [read_derivative, read_convolution, readΓ]

def matrixMul (f g : MaskTensor K) : MaskTensor K := fun m i j =>
  ((splits m).map fun (b,c) => ∑ k, times (f b i k) (g c k j)).sum

theorem read_matrixMul (f g : MaskTensor K) :
    read (matrixMul f g) = jetMatrixMul (read f) (read g) := by
  funext A i j
  simp only [matrixMul, jetMatrixMul, read, splits_sum, encodeSplit, times_eq, Matrix.sum_apply, Matrix.mul_apply]

def matrixScale (f : ℕ → K) (g : MaskTensor K) : MaskTensor K := fun m i j =>
  convolution f (fun n => g n i j) m

theorem read_matrixScale (f : ℕ → K) (g : MaskTensor K) :
    read (matrixScale f g) = jetMatrixScale (read f) (read g) := by
  funext A i j
  change read (convolution f (fun m => g m i j)) A = _
  simp only [read_convolution, jetMul, jetMatrixScale, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

def trace (f g : MaskTensor K) : ℕ → K := fun m =>
  ∑ i, ∑ j, convolution (fun n => f n i j) (fun n => g n i j) m

theorem read_trace (f g : MaskTensor K) :
    read (trace f g) = jetTrace (read f) (read g) := by
  funext A
  change ∑ i, ∑ j, read (convolution (fun n => f n i j) (fun n => g n i j)) A = _
  simp only [read_convolution, jetTrace]
  rfl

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

omit [DecidableEq K] in
private theorem signedPerms_sum (f : SignedPermutation → K) :
    (signedPerms.map f).sum = ∑ σ, f (permData σ) := by
  change ((signedPerms : Multiset SignedPermutation).map f).sum = _
  rw [← permData_univ, Multiset.map_map]
  rfl

private def detEntry (g : MaskTensor K) (m : ℕ) (row : SignedPermutation) : K :=
  let (sgn, i, j, k, l) := row
  (sgn : K) *
    (((splits m).map fun (b, rest) => times (g b i 0)
      (((splits rest).map fun (c, rest') => times (g c j 1)
        (((splits rest').map fun (d, e) => times (g d k 2) (g e l 3)).sum)).sum)).sum)

def determinant (g : MaskTensor K) : ℕ → K := fun m =>
  (signedPerms.map (detEntry g m)).sum

theorem read_determinant (g : MaskTensor K) :
    read (determinant g) = metricDeterminantJet (read g) := by
  funext A
  change (signedPerms.map (detEntry g (maskOf A))).sum = _
  rw [signedPerms_sum]
  simp only [detEntry, permData, splits_sum, encodeSplit, times_eq, metricDeterminantJet,
    read, Finset.mul_sum, mul_assoc]

end QG.Scalar.Scattering.RecoilCertificatePolynomial
