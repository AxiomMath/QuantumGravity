import QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
import QG.Scalar.BlackHoles.Microscopic.Residence.ThermalMixture

/-! Temperature tilt and integer rounding at the stationary cavity cutoff. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic

open private tsum_fin_product from QG.Scalar.BlackHoles.Microscopic.Residence.ThermalMixture
open private occupationBox cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity

private theorem tsum_occupation_product {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    (∑' a : ι → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  rw [← E.tsum_eq]
  simp_rw [← e.symm.prod_comp]
  simpa [E, Equiv.arrowCongr_apply] using tsum_fin_product _ (fun i k => f (e.symm i) k)

private theorem tsum_ofReal_geometric_mul {c q : ℝ} (hc : 0 ≤ c) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑' n : ℕ, ENNReal.ofReal (c * q ^ n)) = ENNReal.ofReal (c / (1 - q)) := by
  have hs := (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hc (pow_nonneg hq₀ n)) hs.summable,
    hs.tsum_eq, div_eq_mul_inv]

/-- The physical energy of a finite list of oscillator occupations. -/
def occupationEnergy {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a : ι → ℕ) : ℝ :=
  ∑ i, ω i * a i

/-- The normalized product geometric law on the full occupation space. -/
def thermalOccupationProduct {ι : Type*} [Fintype ι] (ω : ι → ℝ) (u : ℝ) (a : ι → ℕ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (geometricOccupationWeight (Real.exp (-u * ω i)) (a i))

private theorem occupationEnergy_exp {ι : Type*} [Fintype ι]
    (ω : ι → ℝ) (a : ι → ℕ) (t : ℝ) :
    Real.exp (t * occupationEnergy ω a) = ∏ i, Real.exp (t * (ω i * a i)) := by
  rw [occupationEnergy, Finset.mul_sum, Real.exp_sum]

private theorem exp_mul_geometricOccupationWeight (u t ω : ℝ) (n : ℕ) :
    Real.exp (t * (ω * n)) * geometricOccupationWeight (Real.exp (-u * ω)) n =
      (1 - Real.exp (-u * ω)) * Real.exp (-(u - t) * ω) ^ n := by
  rw [geometricOccupationWeight, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- Exact exponential moment of the independent geometric occupation
vector. Each tilted denominator uses the reduced inverse temperature. -/
theorem thermalOccupationProduct_mgf {ι : Type*} [Fintype ι] (ω : ι → ℝ) (hω : ∀ i, 0 < ω i)
    {u t : ℝ} (hu : 0 < u) (ht : t < u) :
    (∑' a : ι → ℕ, ENNReal.ofReal (Real.exp (t * occupationEnergy ω a)) *
        thermalOccupationProduct ω u a) =
      ENNReal.ofReal (∏ i, (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-(u - t) * ω i))) := by
  have hq (i : ι) : Real.exp (-u * ω i) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (hω i))
  have hr (i : ι) : Real.exp (-(u - t) * ω i) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ht)) (hω i))
  simp_rw [occupationEnergy_exp, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    thermalOccupationProduct, ← Finset.prod_mul_distrib, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    exp_mul_geometricOccupationWeight]
  rw [tsum_occupation_product (fun i n => ENNReal.ofReal
    ((1 - Real.exp (-u * ω i)) * Real.exp (-(u - t) * ω i) ^ n))]
  have hsum (i : ι) := tsum_ofReal_geometric_mul (sub_nonneg.mpr (hq i).le) (Real.exp_nonneg _) (hr i)
  simp_rw [hsum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    div_nonneg (sub_nonneg.mpr (hq i).le) (sub_nonneg.mpr (hr i).le))]

/-- At positive temperature parameters the occupation weights sum to one. -/
theorem thermalOccupationProduct_tsum_one {ι : Type*} [Fintype ι]
    (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) {u : ℝ} (hu : 0 < u) :
    ∑' a : ι → ℕ, thermalOccupationProduct ω u a = 1 := by
  have hden (i : ι) : 1 - Real.exp (-u * ω i) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (hω i)))).ne'
  have hc (i : ι) : (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-u * ω i)) = 1 := div_self (hden i)
  simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, sub_zero, hc, Finset.prod_const_one]
    using thermalOccupationProduct_mgf ω hω hu hu (t := 0)

private theorem expOccupationEnergy_tsum {ι : Type*} [Fintype ι] (ω : ι → ℝ) (hω : ∀ i, 0 < ω i)
    {t : ℝ} (ht : 0 < t) :
    (∑' a : ι → ℕ, ENNReal.ofReal (Real.exp (-t * occupationEnergy ω a))) =
      ENNReal.ofReal (∏ i, (1 - Real.exp (-t * ω i))⁻¹) := by
  have hq (i : ι) : Real.exp (-t * ω i) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (hω i))
  simp_rw [occupationEnergy_exp, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    show ∀ i (n : ℕ), Real.exp (-t * (ω i * n)) = 1 * Real.exp (-t * ω i) ^ n by
      intro i n
      rw [one_mul, ← Real.exp_nat_mul]
      congr 1
      ring]
  rw [tsum_occupation_product (fun i n => ENNReal.ofReal (1 * Real.exp (-t * ω i) ^ n))]
  have hsum (i : ι) := tsum_ofReal_geometric_mul zero_le_one (Real.exp_nonneg _) (hq i)
  simp_rw [hsum, one_div]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr (hq i).le))]

/-- Chernoff's bound for the energy discarded above a deterministic
cutoff under the full independent geometric law. -/
theorem thermalOccupationProduct_tail_le_ratio {ι : Type*} [Fintype ι] (ω : ι → ℝ) (hω : ∀ i, 0 < ω i)
    {u t : ℝ} (hu : 0 < u) (ht₀ : 0 ≤ t) (ht : t < u) (cutoff : ℝ) :
    (∑' a : ι → ℕ, if cutoff < occupationEnergy ω a then thermalOccupationProduct ω u a else 0) ≤
      ENNReal.ofReal (Real.exp (-t * cutoff) *
        ∏ i, (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-(u - t) * ω i))) := by
  let f (a : ι → ℕ) := ENNReal.ofReal (Real.exp (t * occupationEnergy ω a)) *
    thermalOccupationProduct ω u a
  calc
    _ ≤ ∑' a : ι → ℕ, ENNReal.ofReal (Real.exp (-t * cutoff)) * f a := by
      apply ENNReal.tsum_le_tsum
      intro a
      split_ifs with ha
      · dsimp only [f]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        have h : 1 ≤ ENNReal.ofReal (Real.exp (-t * cutoff + t * occupationEnergy ω a)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by
            nlinarith [mul_le_mul_of_nonneg_left ha.le ht₀]))
        simpa only [one_mul] using mul_le_mul_left h (thermalOccupationProduct ω u a)
      · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-t * cutoff) *
        ∏ i, (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-(u - t) * ω i))) := by
      rw [ENNReal.tsum_mul_left, thermalOccupationProduct_mgf ω hω hu ht,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- A tilt up to half the inverse temperature costs at most two per
participating bin. -/
theorem thermalOccupationProduct_tail_le {ι : Type*} [Fintype ι] (ω : ι → ℝ) (hω : ∀ i, 0 < ω i)
    {u t : ℝ} (hu : 0 < u) (ht₀ : 0 ≤ t) (ht : t ≤ u / 2) (cutoff : ℝ) :
    (∑' a : ι → ℕ, if cutoff < occupationEnergy ω a then thermalOccupationProduct ω u a else 0) ≤
      ENNReal.ofReal (Real.exp (-t * cutoff) * (2 : ℝ) ^ Fintype.card ι) := by
  have htu : t < u := by linarith
  refine (thermalOccupationProduct_tail_le_ratio ω hω hu ht₀ htu cutoff).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← Finset.card_univ (α := ι), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => div_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (hω i).le)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr htu.le)) (hω i).le))))
      (fun i _ => geometric_tilt_ratio_le_two (hω i) hu ht)

/-- Counting admitted occupations by an unnormalized geometric sum. -/
theorem occupationEnergy_card_le {ι κ : Type*} [Fintype ι] [Fintype κ] (ω : ι → ℝ)
    (hω : ∀ i, 0 < ω i) (encode : κ ↪ (ι → ℕ)) {t ωmin : ℝ} (ht : 0 < t) (hmin : 0 < ωmin)
    (hfreq : ∀ i, ωmin ≤ t * ω i) (cutoff : ℝ) (hcutoff : ∀ a, occupationEnergy ω (encode a) ≤ cutoff) :
    (Fintype.card κ : ℝ) ≤
      Real.exp (t * cutoff) * ((1 - Real.exp (-ωmin))⁻¹) ^ Fintype.card ι := by
  have hd : 0 < 1 - Real.exp (-ωmin) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hmin))
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  let f (a : ι → ℕ) := ENNReal.ofReal (Real.exp (-t * occupationEnergy ω a))
  calc
    _ = ∑ a : κ, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ a : κ, ENNReal.ofReal (Real.exp (t * cutoff)) * f (encode a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (hcutoff a) ht.le]))
    _ ≤ ∑' a : ι → ℕ, ENNReal.ofReal (Real.exp (t * cutoff)) * f a := by
      rw [← Finset.sum_map (f := fun a => ENNReal.ofReal (Real.exp (t * cutoff)) * f a)]
      exact ENNReal.sum_le_tsum _
    _ = ENNReal.ofReal (Real.exp (t * cutoff) * ∏ i, (1 - Real.exp (-t * ω i))⁻¹) := by
      rw [ENNReal.tsum_mul_left, expOccupationEnergy_tsum ω hω ht,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [← Finset.card_univ (α := ι), ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr ?_)) ?_
      · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hω i).le)
      · intro i _
        apply inv_anti₀ hd
        apply sub_le_sub_left
        exact Real.exp_le_exp.mpr (by linarith [hfreq i])

section Stationary

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- The unfloored residual multiplicity of the actual participating list. -/
def unflooredCavityResidual (d : Mesh s) (I : Finset Bin) (l : ℕ) : ℝ :=
  ∫ u in Set.Ioi 0, cavityGaussian d.rate (IdleLaw.mass s l) u * cavityFactor s I u

private theorem unflooredCavityResidual_nonneg (d : Mesh s) (I : Finset Bin) (l : ℕ)
    (hs : 0 ≤ spacing s) : 0 ≤ unflooredCavityResidual d I l := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (by unfold cavityGaussian; positivity) (cavityFactor_nonneg hs I hu.le)

/-- The weighted integer debit and the physical occupation energy use
the same stationary grid scale. -/
theorem stationaryOccupation_energy_eq_mass {I : Finset Bin} (a : I → ℕ) :
    occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) a =
      IdleLaw.mass s (∑ i : I, i.val.2 * a i) := by
  simp only [occupationEnergy, IdleLaw.mass, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The energy event in the tail estimate is exactly the discarded
integer-debit event. -/
theorem stationaryOccupation_cutoff_iff {I : Finset Bin} (hs : 0 < spacing s) (m : ℕ) (a : I → ℕ) :
    IdleLaw.mass s m / 10 < occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) a ↔
      m / 10 < ∑ i : I, i.val.2 * a i := by
  let n := ∑ i : I, i.val.2 * a i
  rw [stationaryOccupation_energy_eq_mass]
  change (m : ℝ) * spacing s / 10 < (n : ℝ) * spacing s ↔ m / 10 < n
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10),
    show (n : ℝ) * spacing s * 10 = (10 * (n : ℝ)) * spacing s by ring, mul_lt_mul_iff_left₀ hs]
  exact_mod_cast (show m < 10 * n ↔ m / 10 < n by omega)

private theorem cavityWord_energy_eq {I : Finset Bin} {k : ℕ} (w : CavityWords I k) :
    occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) (fun i => w.val i) =
      IdleLaw.mass s (index w.val) := by
  have hindex : index w.val = ∑ i ∈ I, i.2 * w.val i := by
    unfold index Finsupp.sum
    exact Finset.sum_subset w.property.1 (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])
  rw [stationaryOccupation_energy_eq_mass, hindex]
  congr 1
  exact Finset.sum_coe_sort I (fun i : Bin => i.2 * w.val i)

private theorem stationaryFrequency_pos (D : Allocation d) (hs : 0 < spacing s) (m : ℕ)
    (i : D.I m) : 0 < IdleLaw.mass s i.val.2 :=
  mul_pos (Nat.cast_pos.mpr ((D.bands m i).mp i.property).1) hs

/-- Inside the positive Gaussian window `d.rate * E ≤ u`, discarding
occupations above the physical threshold `E / 10` has an explicit
exponential cost. Here `E` is the source energy. -/
theorem stationaryCavity_debitTail_le (D : Allocation d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : d.rate * IdleLaw.mass s m ≤ u) :
    let E := IdleLaw.mass s m
    let ω (i : D.I m) := IdleLaw.mass s i.val.2
    (∑' a : (D.I m) → ℕ, if E / 10 < occupationEnergy ω a then thermalOccupationProduct ω u a else 0) ≤
      ENNReal.ofReal (Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ (D.I m).card) := by
  let E := IdleLaw.mass s m
  let ω (i : D.I m) := IdleLaw.mass s i.val.2
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hrate : 0 < d.rate := d.allowed.2.2.2.2.1.1
  have hwindow : 0 < d.rate * E := mul_pos hrate hE
  have h := thermalOccupationProduct_tail_le ω (stationaryFrequency_pos D hs m)
    (hwindow.trans_le hu) (show 0 ≤ d.rate * E / 2 by positivity)
    (show d.rate * E / 2 ≤ u / 2 by linarith) (E / 10)
  have hpow : -(d.rate * E / 2) * (E / 10) = -(d.rate * E ^ 2 / 20) := by ring
  simpa only [Fintype.card_coe, hpow] using h

/-- The same geometric tail bound stated in the grid debit used by
`CavityWords`. -/
theorem stationaryCavity_debitTail_index_le (D : Allocation d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : d.rate * IdleLaw.mass s m ≤ u) :
    let E := IdleLaw.mass s m
    let ω (i : D.I m) := IdleLaw.mass s i.val.2
    (∑' a : (D.I m) → ℕ, if m / 10 < ∑ i : D.I m, i.val.2 * a i then
      thermalOccupationProduct ω u a else 0) ≤
      ENNReal.ofReal (Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ (D.I m).card) := by
  simpa only [stationaryOccupation_cutoff_iff hs m] using stationaryCavity_debitTail_le D hs hm hu

/-- Below the stationary debit cutoff, counting the integer occupations
by an unnormalized geometric partition function gives the floor-loss
count. The lower frequency bound is on the scaled frequencies `E * ω`. -/
theorem stationaryCavity_cutoff_card_le (D : Allocation d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hmin : ∀ i ∈ D.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    let E := IdleLaw.mass s m
    (Nat.card (CavityWords (D.I m) (m / 10)) : ℝ) ≤
      Real.exp (b * E ^ 2 / 10) * ((1 - Real.exp (-(b * δ)))⁻¹) ^ (D.I m).card := by
  let I := D.I m
  let E := IdleLaw.mass s m
  let ω (i : I) := IdleLaw.mass s i.val.2
  have hI : ∀ i ∈ I, 0 < i.2 := fun i hi => ((D.bands m i).mp hi).1
  let := cavityWords_finite (l := m / 10) hI
  let := Fintype.ofFinite (CavityWords I (m / 10))
  let encode : CavityWords I (m / 10) ↪ (I → ℕ) :=
    ⟨fun w i => w.val i, fun w v h => (occupationBox hI).injective (funext fun i =>
      Fin.ext (congrFun h i))⟩
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have henergy (w : CavityWords I (m / 10)) : occupationEnergy ω (encode w) ≤ E / 10 := by
    change occupationEnergy ω (fun i => w.val i) ≤ E / 10
    rw [cavityWord_energy_eq]
    -- Multiplication by the positive grid spacing preserves the debit cutoff.
    have hindex : 10 * index w.val ≤ m := by have := w.property.2; omega
    have hreal : 10 * (index w.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hindex
    change (index w.val : ℝ) * spacing s ≤ (m : ℝ) * spacing s / 10
    linarith [mul_le_mul_of_nonneg_right hreal hs.le]
  have h := occupationEnergy_card_le ω (stationaryFrequency_pos D hs m) encode
    (mul_pos hb hE) (mul_pos hb hδ)
    (fun i => by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmin i i.property) hb.le)
    (E / 10) henergy
  have hpow : b * E * (E / 10) = b * E ^ 2 / 10 := by ring
  simpa only [Nat.card_eq_fintype_card, hpow, Fintype.card_coe] using h

/-- Every floor in the residual multiplicity loses less than one state. -/
theorem cavityResidual_floorLoss_mem_Ico (d : Mesh s) (I : Finset Bin) (l : ℕ) (hs : 0 ≤ spacing s) :
    unflooredCavityResidual d I l - (residual d I l : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  rw [residual_eq_floor]
  change unflooredCavityResidual d I l - (⌊unflooredCavityResidual d I l⌋₊ : ℝ) ∈ _
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (unflooredCavityResidual_nonneg d I l hs))
  · exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)

/-- Sum of the integer floor losses over the actual retained cavity
occupations, divided by the source dimension. -/
theorem stationaryCavity_floorLoss_le (D : Allocation d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    [Fintype (CavityWords (D.I m) (m / 10))] {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hmin : ∀ i ∈ D.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    let E := IdleLaw.mass s m
    (∑ w : CavityWords (D.I m) (m / 10),
      (unflooredCavityResidual d (D.I m) (m - index w.val) -
        (residual d (D.I m) (m - index w.val) : ℝ))) / (dimension d m : ℝ) ≤
      2 * Real.exp (-(d.rate - b / 10) * E ^ 2) * ((1 - Real.exp (-(b * δ)))⁻¹) ^ (D.I m).card := by
  let E := IdleLaw.mass s m
  let I := D.I m
  let P := ((1 - Real.exp (-(b * δ)))⁻¹) ^ I.card
  let S : ℝ := ∑ w : CavityWords I (m / 10),
    (unflooredCavityResidual d I (m - index w.val) - (residual d I (m - index w.val) : ℝ))
  have hcount : S ≤ Real.exp (b * E ^ 2 / 10) * P := calc
    S ≤ ∑ _ : CavityWords I (m / 10), (1 : ℝ) := Finset.sum_le_sum fun w _ =>
      (cavityResidual_floorLoss_mem_Ico d I (m - index w.val) hs.le).2.le
    _ = (Fintype.card (CavityWords I (m / 10)) : ℝ) := by simp
    _ ≤ _ := by simpa only [Nat.card_eq_fintype_card] using stationaryCavity_cutoff_card_le D hs hm hb hδ hmin
  have hD : dimension d m = ⌊Real.exp (d.rate * E ^ 2)⌋₊ := rfl
  have hrate : 0 < d.rate := d.allowed.2.2.2.2.1.1
  have hone : 1 ≤ Real.exp (d.rate * E ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hfloor : 1 ≤ dimension d m := by
    rw [hD]
    exact Nat.le_floor (by simpa using hone)
  have hD₁ : (1 : ℝ) ≤ dimension d m := by exact_mod_cast hfloor
  have hDlarge : Real.exp (d.rate * E ^ 2) / 2 ≤ (dimension d m : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp (d.rate * E ^ 2))
    rw [← hD] at h
    linarith
  have hP : 0 ≤ P := pow_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hδ.le))))) _
  change S / (dimension d m : ℝ) ≤ 2 * Real.exp (-(d.rate - b / 10) * E ^ 2) * P
  calc
    _ ≤ (Real.exp (b * E ^ 2 / 10) * P) / (dimension d m : ℝ) :=
      div_le_div_of_nonneg_right hcount (zero_le_one.trans hD₁)
    _ ≤ (Real.exp (b * E ^ 2 / 10) * P) / (Real.exp (d.rate * E ^ 2) / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hP) (by positivity) hDlarge
    _ = 2 * (Real.exp (b * E ^ 2 / 10) / Real.exp (d.rate * E ^ 2)) * P := by
      field_simp
    _ = _ := by
      rw [← Real.exp_sub]
      congr 3
      ring

end Stationary

end QG.Scalar.Microscopic
