import QG.Scalar.Measurements.Stations.Readout.StationRowWord

/-! Exact actions of the ideal word on the port columns and the joint complement. -/

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpMul pulseSharpSub pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationRowRestrict_eq_mul stationRowRestriction_stockSharp
  stationRowRestriction_stockBlock from QG.Scalar.Measurements.Stations.Readout.StationRowRestriction
open private rowTotalStep_sharpZero from QG.Scalar.Measurements.Stations.Readout.StationRowTotalStep

set_option autoImplicit false

/-- The joined word of sharp exchanges on the literal chronological list. -/
def stationRowExchangeWord {α β γ Row : Type} [Fintype α] [Fintype β] [Fintype γ]
    (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (H : Matrix (AxisIndex α) (AxisIndex β) ℝ) (ports : Row → Finset β) (l : List Row) :=
  l.foldl (fun R i =>
    let e := fun j : ↥(ports i) => j.val
    let D := X * stationRowRestrict H e - stationRowRestrict Z e
    R * (1 - D * symplecticAdjoint D)) 1

/-- The ideal word exchanges precisely the listed port pairs and fixes the
joint symplectic complement. -/
theorem stationRowIdealPorts {α β γ Row : Type} [Fintype α] [Fintype β] [Fintype γ]
    (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0) (hA : symplecticAdjoint A * A = 1)
    (ports : Row → Finset β) (l : List Row)
    (hd : l.Pairwise (fun i j => Disjoint (ports i) (ports j))) :
    let W := stationRowExchangeWord X Z A ports l
    (∀ j : AxisIndex β, (∃ i ∈ l, j.1 ∈ ports i) →
      W *ᵥ Z.col j = X *ᵥ A.col j ∧ W *ᵥ (X *ᵥ A.col j) = Z.col j) ∧
    (∀ j : AxisIndex β, (∀ i ∈ l, j.1 ∉ ports i) →
      W *ᵥ Z.col j = Z.col j ∧ W *ᵥ (X *ᵥ A.col j) = X *ᵥ A.col j) ∧
    ∀ v : AxisIndex γ → ℝ, symplecticAdjoint Z *ᵥ v = 0 →
      symplecticAdjoint A *ᵥ (symplecticAdjoint X *ᵥ v) = 0 → W *ᵥ v = v := by
  intro W
  let U := X * A
  let D := U - Z
  let present (I : List Row) (b : β) := ∃ i ∈ I, b ∈ ports i
  let mask (p : β → Prop) : Matrix (AxisIndex β) (AxisIndex β) ℝ :=
    Matrix.diagonal (fun j => if p j.1 then 1 else 0)
  let M (i : Row) := mask (fun b => b ∈ ports i)
  let N (I : List Row) := mask (present I)
  let C (T : Matrix (AxisIndex β) (AxisIndex β) ℝ) := D * T * symplecticAdjoint D
  let S (i : Row) :=
    let e := fun j : ↥(ports i) => j.val
    let E := X * stationRowRestrict A e - stationRowRestrict Z e
    1 - E * symplecticAdjoint E
  have hUU : symplecticAdjoint U * U = 1 := by
    simp only [U, pulseSharpMul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (symplecticAdjoint X), hX, Matrix.one_mul, hA]
  have hUZ : symplecticAdjoint U * Z = 0 := by
    simp [U, pulseSharpMul, Matrix.mul_assoc, hXZ]
  have hZU : symplecticAdjoint Z * U = 0 := by
    simpa only [pulseSharpMul, pulseSharpSharp, rowTotalStep_sharpZero] using
      congrArg symplecticAdjoint hUZ
  have hDU : symplecticAdjoint D * U = 1 := by
    simp [D, pulseSharpSub, Matrix.sub_mul, hUU, hZU]
  have hDZ : symplecticAdjoint D * Z = -1 := by
    simp [D, pulseSharpSub, Matrix.sub_mul, hUZ, hZ]
  have hDD : symplecticAdjoint D * D = 1 + 1 := by
    change symplecticAdjoint D * (U - Z) = _
    rw [Matrix.mul_sub, hDU, hDZ, sub_neg_eq_add]
  have hS (i : Row) : S i = 1 - C (M i) := by
    let e := fun j : ↥(ports i) => j.val
    let E := stationStockAxes e
    let r (b : β) : ℕ := if b ∈ ports i then 0 else 1
    have hr (j : β) : j ∈ Set.range e ↔ r j = 0 := by
      have hSupport : j ∈ Set.range e ↔ j ∈ ports i :=
        ⟨fun ⟨p, hp⟩ => hp ▸ p.property, fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
      rw [hSupport]
      by_cases h : j ∈ ports i <;> simp [r, h]
    have hProj : E * Eᵀ = M i := calc
      _ = stationRowBlock (fun j : AxisIndex β => r j.1) 0 :=
        stationRowRestriction_stockBlock r 0 e Subtype.val_injective hr
      _ = _ := by
        ext a b
        by_cases hab : a = b
        · subst b
          by_cases ha : a.1 ∈ ports i <;> simp [stationRowBlock, M, mask, r, ha]
        · simp [stationRowBlock, M, mask, hab]
    have hCol : X * stationRowRestrict A e - stationRowRestrict Z e = D * E := by
      rw [stationRowRestrict_eq_mul, stationRowRestrict_eq_mul]
      change X * (A * E) - Z * E = (X * A - Z) * E
      rw [Matrix.sub_mul, Matrix.mul_assoc]
    change 1 - (X * stationRowRestrict A e - stationRowRestrict Z e) *
      symplecticAdjoint (X * stationRowRestrict A e - stationRowRestrict Z e) = _
    rw [hCol, pulseSharpMul, stationRowRestriction_stockSharp]
    change 1 - (D*E)*(Eᵀ*symplecticAdjoint D) = 1 - D*(M i)*symplecticAdjoint D
    rw [← hProj]
    simp only [Matrix.mul_assoc]
  have hNil : N [] = 0 := by simp [N, mask, present]
  have hCons (i : Row) (I : List Row)
      (hdisj : ∀ j ∈ I, Disjoint (ports i) (ports j)) :
      N (i::I) = M i + N I ∧ M i * N I = 0 := by
    have hOr (b : β) : present (i::I) b ↔ b ∈ ports i ∨ present I b := by
      constructor
      · rintro ⟨j,hj,hb⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hb
        · exact Or.inr ⟨j,hj,hb⟩
      · rintro (h | ⟨j,hj,hb⟩)
        · exact ⟨i,List.mem_cons_self ..,h⟩
        · exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩
    have hNo (b : β) (hb : b ∈ ports i) : ¬ present I b := by
      rintro ⟨j,hj,hb'⟩
      exact (Finset.disjoint_left.mp (hdisj j hj)) hb hb'
    constructor
    · ext a b
      by_cases hab : a = b
      · subst b
        by_cases ha : a.1 ∈ ports i
        · simp [M, N, mask, hOr, ha, hNo _ ha]
        · simp [M, N, mask, hOr, ha]
      · simp [M, N, mask, hab]
    · ext a b
      simp only [M, N, mask, Matrix.diagonal_mul, Matrix.zero_apply]
      by_cases ha : a.1 ∈ ports i
      · simp [ha, hNo _ ha, Matrix.diagonal_apply]
      · simp [ha]
  have hFold (I : List Row) (hI : I.Pairwise (fun i j => Disjoint (ports i) (ports j)))
      (R : Matrix (AxisIndex γ) (AxisIndex γ) ℝ) :
      I.foldl (fun T i => T * S i) R = R * (1 - C (N I)) := by
    induction I generalizing R with
    | nil => simp [hNil, C]
    | cons i I ih =>
      obtain ⟨hDisj,hTail⟩ := List.pairwise_cons.mp hI
      obtain ⟨hMask,hMaskZero⟩ := hCons i I hDisj
      have hCross : C (M i) * C (N I) = 0 := calc
        _ = D * (M i * ((symplecticAdjoint D * D) * N I)) * symplecticAdjoint D := by
          simp only [C, Matrix.mul_assoc]
        _ = 0 := by
          rw [hDD]
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hMaskZero,
            add_zero, Matrix.mul_zero, Matrix.zero_mul]
      have hAdd : C (N (i::I)) = C (M i) + C (N I) := by
        rw [hMask]
        simp only [C, Matrix.mul_add, Matrix.add_mul]
      have hMerge : S i * (1-C (N I)) = 1-C (N (i::I)) := by
        rw [hS, hAdd, Matrix.mul_sub]
        simp only [Matrix.sub_mul, mul_one, one_mul, hCross, sub_zero]
        abel
      rw [List.foldl_cons, ih hTail, Matrix.mul_assoc, hMerge]
  have hW : W = 1 - C (N l) := by
    change l.foldl (fun R i => R * S i) 1 = _
    rw [hFold l hd, one_mul]
  have hWZ : W * Z = Z + D * N l := by
    rw [hW, Matrix.sub_mul, Matrix.one_mul]
    simp only [C, Matrix.mul_assoc, hDZ, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add]
  have hWU : W * U = U - D * N l := by
    rw [hW, Matrix.sub_mul, Matrix.one_mul]
    simp only [C, Matrix.mul_assoc, hDU, Matrix.mul_one]
  have hDCol (j : AxisIndex β) : (D * N l).col j =
      if present l j.1 then D.col j else 0 := by
    ext a
    by_cases h : present l j.1
    · simp [N, mask, Matrix.col_apply, Matrix.mul_diagonal, h]
    · simp [N, mask, Matrix.col_apply, Matrix.mul_diagonal, h]
  have hZCol (j : AxisIndex β) : W *ᵥ Z.col j =
      Z.col j + (if present l j.1 then D.col j else 0) := by
    rw [← Matrix.col_mul_eq_mulVec_col, hWZ]
    change Z.col j + (D * N l).col j = _
    rw [hDCol]
  have hUCol (j : AxisIndex β) : W *ᵥ U.col j =
      U.col j - (if present l j.1 then D.col j else 0) := by
    rw [← Matrix.col_mul_eq_mulVec_col, hWU]
    change U.col j - (D * N l).col j = _
    rw [hDCol]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    change present l j.1 at hj
    change W *ᵥ Z.col j = U.col j ∧ W *ᵥ U.col j = Z.col j
    have hD : D.col j = U.col j - Z.col j := rfl
    rw [hZCol, hUCol, ite_eq_left hj, hD]
    constructor <;> abel
  · intro j hj
    have h : ¬ present l j.1 := by
      rintro ⟨i,hi,hp⟩
      exact hj i hi hp
    change W *ᵥ Z.col j = Z.col j ∧ W *ᵥ U.col j = U.col j
    simp only [hZCol, hUCol, ite_eq_right h, add_zero, sub_zero, and_self]
  · intro v hvz hvu
    have hv : symplecticAdjoint D *ᵥ v = 0 := by
      simp only [D, U, pulseSharpSub, pulseSharpMul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        hvz, hvu, sub_zero]
    rw [hW, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [C, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]

end QG.Scalar.Measurements.Stations
