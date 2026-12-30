import QG.Scalar.Scattering.Trees.Vertices.WardDensity

/-! Restricting the jet ring to coefficients that omit an external label. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering.WardJet
open QG.ScalarModel

variable {ι : Type} [DecidableEq ι]

def omitLabel (l : ι) : WardJet ι →+* WardJet ι where
  toFun f A := if l ∈ A then 0 else f A
  map_zero' := by ext A; split <;> rfl
  map_one' := by
    ext A
    change (if l ∈ A then 0 else (1 : WardJet ι) A) = (1 : WardJet ι) A
    by_cases hl : l ∈ A
    · have hA : A ≠ ∅ := Finset.ne_empty_of_mem hl
      simp only [hl, ite_true, one_apply, hA, ite_false]
    · simp only [hl, ite_false]
  map_add' f g := by
    ext A
    change (if l ∈ A then 0 else (f + g) A) =
      (if l ∈ A then 0 else f A) + (if l ∈ A then 0 else g A)
    by_cases hl : l ∈ A <;> simp [hl]
  map_mul' f g := by
    ext A
    change (if l ∈ A then 0 else (f * g) A) =
      jetMul (fun B => if l ∈ B then 0 else f B) (fun B => if l ∈ B then 0 else g B) A
    simp only [mul_apply, jetMul]
    by_cases hl : l ∈ A
    · rw [ite_eq_left hl]
      symm
      apply Finset.sum_eq_zero
      intro B hB
      by_cases hb : l ∈ B
      · simp [hb]
      · have he : l ∈ A \ B := Finset.mem_sdiff.mpr ⟨hl, hb⟩
        simp [he]
    · rw [ite_eq_right hl]
      apply Finset.sum_congr rfl
      intro B hB
      have hb : l ∉ B := fun hb => hl (Finset.mem_powerset.mp hB hb)
      have he : l ∉ A \ B := fun he => hl (Finset.sdiff_subset he)
      simp [hb, he]

theorem omitLabel_apply (l : ι) (f : WardJet ι) (A : Finset ι) :
    omitLabel l f A = if l ∈ A then 0 else f A := rfl

theorem omitLabel_diff (l : ι) (k : ι → Four) (i : Index) (f : WardJet ι) :
    omitLabel l ((momentumFrame k).diff i f) = (momentumFrame k).diff i (omitLabel l f) := by
  ext A
  simp only [momentumFrame_diff, jetD, omitLabel_apply]
  by_cases h : l ∈ A <;> simp [h]

theorem omitLabel_eq_iff (l : ι) (f g : WardJet ι) :
    omitLabel l f = omitLabel l g ↔ SupportedAt l (f - g) := by
  constructor
  · intro h A hA
    have h' := congrArg (fun v : WardJet ι => v A) h
    simpa only [omitLabel_apply, ite_eq_right hA, sub_apply, sub_eq_zero] using h'
  · intro h
    ext A
    by_cases hA : l ∈ A
    · simp [omitLabel_apply, hA]
    · simpa only [omitLabel_apply, ite_eq_right hA, sub_apply, sub_eq_zero] using h A hA

theorem omitLabel_const (l : ι) (z : ℂ) : omitLabel l (constant z) = constant z := by
  ext A
  by_cases h : l ∈ A
  · have he : A ≠ ∅ := Finset.ne_empty_of_mem h
    simp [omitLabel_apply, constant_apply, h, he]
  · simp [omitLabel_apply, h]

def omitCoordinate (l : ι) (k : ι → Four) : (momentumFrame k).CoordinateChange where
  pull := omitLabel l
  jacobian := 1
  inverse := 1
  left_inv := one_mul _
  right_inv := one_mul _
  chain i f := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (omitLabel_diff l k i f).symm
  mixed a i j := by
    have hz (b : Index) : (momentumFrame k).diff i ((1 : WardFrame.Tensor (WardJet ι)) a b) = 0 := by
      by_cases h : a = b <;> simp [Matrix.one_apply, h, WardFrame.diff_one]
    have hz' : (momentumFrame k).diff j ((1 : WardFrame.Tensor (WardJet ι)) a i) = 0 := by
      by_cases h : a = i <;> simp [Matrix.one_apply, h, WardFrame.diff_one]
    rw [hz, hz']

theorem omitCoordinate_tensor (l : ι) (k : ι → Four) (g : WardFrame.Tensor (WardJet ι)) :
    (omitCoordinate l k).pullTensor g = g.map (omitLabel l) := by
  simp [WardFrame.CoordinateChange.pullTensor, omitCoordinate]

theorem omitCoordinate_inverse (l : ι) (k : ι → Four) (h : WardFrame.Tensor (WardJet ι)) :
    (omitCoordinate l k).pullInverse h = h.map (omitLabel l) := by
  simp [WardFrame.CoordinateChange.pullInverse, omitCoordinate]

theorem omitCoordinate_connection (l : ι) (k : ι → Four) (Γ : Index → WardFrame.Tensor (WardJet ι))
    (i : Index) : (omitCoordinate l k).pullConnection Γ i = (Γ i).map (omitLabel l) := by
  simp only [WardFrame.CoordinateChange.pullConnection, omitCoordinate, WardFrame.dMat_one,
    mul_one, zero_add, one_mul, WardFrame.CoordinateChange.connectionForms, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem omitCoordinate_density (l : ι) (k : ι → Four) (α half : ℂ)
    (hh : (constant half : WardJet ι) + constant half = 1)
    {g h : WardFrame.Tensor (WardJet ι)} (hs : gᵀ = g) (hg : h * g = 1) (gh : g * h = 1)
    (φ V : WardJet ι) :
    (momentumFrame k).density (constant α) (constant half) (g.map (omitLabel l)) (h.map (omitLabel l))
      (omitLabel l φ) (omitLabel l V) =
      omitLabel l ((momentumFrame k).density (constant α) (constant half) g h φ V) := by
  have he := (omitCoordinate l k).pull_density (constant α) (constant half) (omitLabel_const l α)
    (omitLabel_const l half) hh hs hg gh φ V
  rw [omitCoordinate_tensor, omitCoordinate_inverse] at he
  change (momentumFrame k).density (constant α) (constant half) (g.map (omitLabel l))
    (h.map (omitLabel l)) (omitLabel l φ) ((1 : WardFrame.Tensor (WardJet ι)).det * omitLabel l V) =
      (1 : WardFrame.Tensor (WardJet ι)).det *
        omitLabel l ((momentumFrame k).density (constant α) (constant half) g h φ V) at he
  simpa only [Matrix.det_one, one_mul] using he

end QG.Scalar.Scattering.WardJet
