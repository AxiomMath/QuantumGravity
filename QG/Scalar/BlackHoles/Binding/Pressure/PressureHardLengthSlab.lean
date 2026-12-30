import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardCartesianChart
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeCone

/-! Exact energy and product-length coordinates for Cartesian conical slabs. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Binding.PressureHardLengthSlab

open PressureHardCartesianChart
open private coareaEnergy_eq from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private vacancyRestShape_radial radialShape orbitLength from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

private def totalMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
  (∑ i, LinearMap.proj i).prod (LinearMap.pi fun i : Fin n => LinearMap.proj i.castSucc)

private theorem totalMap_apply (n : ℕ) (y : Fin (n + 1) → ℝ) :
    totalMap n y = (∑ i, y i, Fin.init y) := by
  ext i <;> simp [totalMap, Fin.init]

/-- Keep the total length and all but the last leg; the remaining leg is
then fixed by the total. -/
def totalSplit (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) := by
  let L := totalMap n
  have hL := totalMap_apply n
  have hInv (y : Fin (n + 1) → ℝ) :
      Fin.snoc (Fin.init y) ((∑ i, y i) - ∑ i, Fin.init y i) = y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.sum_univ_castSucc]
      change (∑ i : Fin n, y i.castSucc) + y (Fin.last n) - ∑ i : Fin n, y i.castSucc = _
      abel
    · simp [Fin.init]
  have hBij : Function.Bijective L := by
    constructor
    · intro x y h
      have he : ((∑ i, x i), Fin.init x) = ((∑ i, y i), Fin.init y) := by simpa only [L, hL] using h
      have hSum : (∑ i, x i) = ∑ i, y i := congrArg Prod.fst he
      have hInit : Fin.init x = Fin.init y := congrArg Prod.snd he
      exact (hInv x).symm.trans (by rw [hSum, hInit, hInv])
    · rintro ⟨a, y⟩
      refine ⟨Fin.snoc y (a - ∑ i, y i), ?_⟩
      rw [hL, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
      congr 1
      abel
  exact (LinearEquiv.ofBijective L hBij).toContinuousLinearEquiv

theorem totalSplit_apply (n : ℕ) (q : Fin (n + 1) → ℝ) :
    totalSplit n q = (∑ i, q i, Fin.init q) := by
  exact totalMap_apply n q

/-- The physical energy read is exactly the first length coordinate times
the fixed length conversion. -/
theorem energy_rawLengths (c : Constants) {n : ℕ} (q : Shell n) :
    BH.Body.energy c (vacancyRestClose q) =
      c.length * (totalSplit n (rawLengths n q)).1 := by
  rw [coareaEnergy_eq, totalSplit_apply]
  rfl

/-- Projecting a Cartesian tuple onto the normalized shape divides every
labelled length by the same total. -/
theorem shape_rawLengths {n : ℕ} (q : Shell n) (i : Fin (n + 1)) :
    ‖shape (vacancyRestClose q) i‖ =
      rawLengths n q i / (totalSplit n (rawLengths n q)).1 := by
  rw [vacancyRestShape_radial, radialShape, norm_smul, Real.norm_eq_abs, orbitLength,
    abs_of_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => norm_nonneg _)),
    totalSplit_apply, div_eq_inv_mul]
  rfl

/-- Intervals about the prescribed normalized lengths on the selected
directions, and fixed intervals in all remaining directions. -/
def lengthWindow {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (v w t : ℝ) (i : Fin n) : Set ℝ :=
  if i ∈ s then Icc (t * (x i - w)) (t * (x i + w))
  else Icc (x i - v) (x i + v)

def ratioSlab {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (v w a b : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 ∈ Icc a b ∧ ∀ i, p.2 i ∈ lengthWindow s x v w p.1 i}

theorem ratioSlab_measurable {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (v w a b : ℝ) : MeasurableSet (ratioSlab s x v w a b) := by
  have hE (i : Fin n) : MeasurableSet
      {p : ℝ × (Fin n → ℝ) | p.2 i ∈ lengthWindow s x v w p.1 i} := by
    have hCoord : Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 i) :=
      (measurable_pi_apply i : Measurable (fun q : Fin n → ℝ => q i)).comp measurable_snd
    by_cases hi : i ∈ s
    · simp only [lengthWindow, hi, ↓reduceIte, mem_Icc]
      exact (measurableSet_le (measurable_fst.mul measurable_const)
        hCoord).inter
        (measurableSet_le hCoord
          (measurable_fst.mul measurable_const))
    · simp only [lengthWindow, hi, ↓reduceIte]
      exact measurableSet_Icc.preimage hCoord
  have hEq : ratioSlab s x v w a b =
      Prod.fst ⁻¹' Icc a b ∩ ⋂ i, {p : ℝ × (Fin n → ℝ) | p.2 i ∈ lengthWindow s x v w p.1 i} := by
    ext p
    simp [ratioSlab]
  rw [hEq]
  exact (measurableSet_Icc.preimage measurable_fst).inter (MeasurableSet.iInter hE)

/-- Exact Lebesgue volume of the relative length slab. In particular,
with six selected legs the only shrinking factor is the sixth power of
the relative half-width. The centre drops out of the volume. -/
theorem ratioSlab_volume {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ)
    (v w a b : ℝ) :
    (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) (ratioSlab s x v w a b) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (2 * t * w) ^ s.card *
        ENNReal.ofReal (2 * v) ^ (n - s.card) := by
  rw [Measure.prod_apply (ratioSlab_measurable s x v w a b), ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Icc a b
  · have hSection : Prod.mk t ⁻¹' ratioSlab s x v w a b =
        Set.pi univ (lengthWindow s x v w t) := by
      ext y
      change (t ∈ Icc a b ∧ _) ↔ _
      simp only [h, true_and, Set.mem_pi, Set.mem_univ, true_implies]
    rw [hSection, Set.indicator_of_mem h, volume_pi_pi]
    have hVol (i : Fin n) :
        volume (lengthWindow s x v w t i) =
          if i ∈ s then ENNReal.ofReal (2 * t * w) else ENNReal.ofReal (2 * v) := by
      by_cases hi : i ∈ s <;> simp only [lengthWindow, hi, ↓reduceIte, Real.volume_Icc] <;> congr 1 <;> ring
    simp_rw [hVol]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hs₁ : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by
      ext i
      simp
    have hs₂ : Finset.univ.filter (fun i : Fin n => i ∉ s) = Finset.univ \ s := by
      ext i
      simp
    rw [hs₁, hs₂, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  · have hSection : Prod.mk t ⁻¹' ratioSlab s x v w a b = ∅ := by
      ext y
      change (t ∈ Icc a b ∧ _) ↔ y ∈ (∅ : Set (Fin n → ℝ))
      simp only [h, false_and, Set.mem_empty_iff_false]
    rw [hSection, measure_empty, Set.indicator_of_notMem h]

end QG.Scalar.Binding.PressureHardLengthSlab
