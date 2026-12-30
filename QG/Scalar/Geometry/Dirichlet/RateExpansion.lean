import QG.Scalar.Geometry.Dirichlet.PerturbCoefficient

/-! The bilinear first-order density in finite rate coordinates. -/

noncomputable section
open Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

abbrev RateIndex :=
  (Axis × Axis × Axis) ⊕ (Axis × Axis) ⊕ Unit ⊕ Axis ⊕ Axis ⊕ (Axis × Axis)

def DensityRates.entry (D : DensityRates) : RateIndex → ℝ
  | .inl (k,i,j) => D.metricGrad k i j
  | .inr (.inl (i,j)) => D.momentum i j
  | .inr (.inr (.inl _)) => D.scalarMomentum
  | .inr (.inr (.inr (.inl i))) => D.scalarGrad i
  | .inr (.inr (.inr (.inr (.inl i)))) => D.lapseGrad i
  | .inr (.inr (.inr (.inr (.inr (i,j))))) => D.shiftGrad i j

def DensityRates.ofEntry (f : RateIndex → ℝ) : DensityRates where
  metricGrad k i j := f (.inl (k,i,j))
  momentum := Matrix.of fun i j => f (.inr (.inl (i,j)))
  scalarMomentum := f (.inr (.inr (.inl ())))
  scalarGrad i := f (.inr (.inr (.inr (.inl i))))
  lapseGrad i := f (.inr (.inr (.inr (.inr (.inl i)))))
  shiftGrad i j := f (.inr (.inr (.inr (.inr (.inr (i,j))))))

@[simp] theorem DensityRates.entry_ofEntry (f : RateIndex → ℝ) (i : RateIndex) :
    (DensityRates.ofEntry f).entry i = f i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl

@[simp] theorem DensityRates.ofEntry_entry (D : DensityRates) : DensityRates.ofEntry D.entry = D := by
  cases D
  rfl

theorem DensityRates.entry_injective : Function.Injective DensityRates.entry := by
  intro D E h
  rw [← DensityRates.ofEntry_entry D, h, DensityRates.ofEntry_entry]

@[simp] theorem DensityRates.entry_shiftBy (D E : DensityRates) (t : ℝ) (i : RateIndex) :
    (D.shiftBy E t).entry i = D.entry i + t * E.entry i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl

@[simp] theorem DensityRates.entry_scaleRates (t : ℝ) (D : DensityRates) (i : RateIndex) :
    (scaleRates t D).entry i = t * D.entry i := by
  rw [scaleRates, DensityRates.entry_shiftBy]
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> exact zero_add _

def rateBasis (i : RateIndex) : DensityRates := DensityRates.ofEntry (Pi.single i 1)

def rateEntry (c : Constants) (H : DensityValues) (i j : RateIndex) : ℝ :=
  densityRatePair c H (rateBasis i) (rateBasis j)

private theorem ofEntry_add (f g : RateIndex → ℝ) :
    DensityRates.ofEntry (f + g) = (DensityRates.ofEntry f).shiftBy (DensityRates.ofEntry g) 1 := by
  apply DensityRates.entry_injective
  funext i
  simp only [DensityRates.entry_ofEntry, DensityRates.entry_shiftBy, Pi.add_apply, one_mul]

private theorem ofEntry_smul (t : ℝ) (f : RateIndex → ℝ) :
    DensityRates.ofEntry (t • f) = scaleRates t (DensityRates.ofEntry f) := by
  apply DensityRates.entry_injective
  funext i
  simp only [DensityRates.entry_ofEntry, DensityRates.entry_scaleRates, Pi.smul_apply, smul_eq_mul]

private def ratePairLeft (c : Constants) (H : DensityValues) (E : DensityRates) : (RateIndex → ℝ) →ₗ[ℝ] ℝ where
  toFun f := densityRatePair c H (DensityRates.ofEntry f) E
  map_add' f g := by
    simp only [ofEntry_add, densityRatePair_affine_left, one_mul]
  map_smul' t f := by
    simp only [ofEntry_smul, pair_scale_left, RingHom.id_apply, smul_eq_mul]

private def ratePairRight (c : Constants) (H : DensityValues) (D : DensityRates) : (RateIndex → ℝ) →ₗ[ℝ] ℝ where
  toFun f := densityRatePair c H D (DensityRates.ofEntry f)
  map_add' f g := by
    simp only [ofEntry_add, densityRatePair_affine_right, one_mul]
  map_smul' t f := by
    simp only [ofEntry_smul, pair_scale_right, RingHom.id_apply, smul_eq_mul]

theorem pi_single_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ i, v i • Pi.single i 1 := by
  funext j
  simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]

private theorem densityRatePair_expand_left (c : Constants) (H : DensityValues) (D E : DensityRates) :
    densityRatePair c H D E = ∑ i, D.entry i * densityRatePair c H (rateBasis i) E := by
  let L := ratePairLeft c H E
  have h : L D.entry = densityRatePair c H D E := by
    change densityRatePair c H (DensityRates.ofEntry D.entry) E = _
    rw [DensityRates.ofEntry_entry]
  rw [← h]
  conv_lhs => rw [pi_single_expand D.entry]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private theorem densityRatePair_expand_right (c : Constants) (H : DensityValues) (D E : DensityRates) :
    densityRatePair c H D E = ∑ j, E.entry j * densityRatePair c H D (rateBasis j) := by
  let L := ratePairRight c H D
  have h : L E.entry = densityRatePair c H D E := by
    change densityRatePair c H D (DensityRates.ofEntry E.entry) = _
    rw [DensityRates.ofEntry_entry]
  rw [← h]
  conv_lhs => rw [pi_single_expand E.entry]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem densityRatePair_expand (c : Constants) (H : DensityValues) (D E : DensityRates) :
    densityRatePair c H D E = ∑ i, ∑ j, rateEntry c H i j * D.entry i * E.entry j := by
  rw [densityRatePair_expand_left]
  simp only [densityRatePair_expand_right c H _ E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold rateEntry; ring

end QG.Scalar.Geometry
