import QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace

/-! The finite cavity population gives one common subprobability for the
canonical contact trace and its thermal approximation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic

open private CavityAxis cavityAxisLabel from QG.Scalar.BlackHoles.Microscopic.Residence.CavityContactTrace
open private wordOn wordOn_apply wordOnEquiv cavityFrequency cavityFrequency_pos from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} (g : Gates F d)

private theorem emitted_hasSum_one (m : ℕ) {I : Finset Bin} {ν : IdleLaw.Word}
    (hν : part ν I) (hpos : ∀ i ∈ I, 0 < IdleLaw.mass s m * IdleLaw.mass s i.2) :
    HasSum (fun α : IdleLaw.Word => ‖emitted s F m ν α‖ ^ 2) 1 := by
  have hs := hasSum_fintype (fun a : Transmitted I ν => ‖emitted s F m ν (transmittedWord a)‖ ^ 2)
  rw [emitted_norm_sq_sum s F m hν hpos] at hs
  refine (transmittedWord_injective.hasSum_iff (fun α hα => ?_)).mp hs
  have ha : ¬ α ≤ ν := by
    intro h
    apply hα
    let a : Transmitted I ν := fun i => ⟨α i.val, Nat.lt_succ_of_le (h i.val)⟩
    refine ⟨a, ?_⟩
    ext i
    by_cases hi : i ∈ I
    · rw [transmittedWord_apply a hi]
    · have hn := Finsupp.notMem_support_iff.mp (fun hh => hi (hν hh))
      have hαz := Nat.eq_zero_of_le_zero (hn ▸ h i)
      simp [transmittedWord, hi, hαz]
  simp [IdleLaw.emitted, ha]

private def cavityCount (m : ℕ) : ℝ :=
  ∑ ν : AdmittedCavityWord g.slots m, (residual d (g.slots.I m) (m - index ν.val) : ℝ)

private def cavityWord (m : ℕ) (α : IdleLaw.Word) : ℝ :=
  ∑ ν : AdmittedCavityWord g.slots m,
    (residual d (g.slots.I m) (m - index ν.val) : ℝ) * ‖emitted s F m ν.val α‖ ^ 2

private theorem cavityCount_le_dimension (m : ℕ) : cavityCount g m ≤ (dimension d m : ℝ) := by
  have h := Fintype.card_le_of_injective _ (cavityAxisLabel g.slots m).injective
  have hc : Fintype.card (CavityAxis g.slots m) =
      ∑ ν : AdmittedCavityWord g.slots m, residual d (g.slots.I m) (m - index ν.val) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [hc, Fintype.card_fin] at h
  unfold cavityCount
  exact_mod_cast h

private theorem cavityWord_hasSum (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    HasSum (cavityWord g m) (cavityCount g m) := by
  have h := hasSum_sum (s := (Finset.univ : Finset (AdmittedCavityWord g.slots m))) (fun ν _ =>
    (emitted_hasSum_one (F := F) m ν.property.1 (fun i hi =>
      mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs)
        (mul_pos (Nat.cast_pos.mpr ((g.slots.bands m i).mp hi).1) hs))).mul_left
      (residual d (g.slots.I m) (m - index ν.val) : ℝ))
  change HasSum (fun α => cavityWord g m α) (cavityCount g m)
  simpa only [cavityCount, cavityWord, mul_one] using h

private theorem cavityWord_nonneg (m : ℕ) (α : IdleLaw.Word) : 0 ≤ cavityWord g m α := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem dimension_pos (m : ℕ) : 0 < dimension d m := by
  change 0 < ⌊Real.exp (d.rate * IdleLaw.mass s m ^ 2)⌋₊
  exact (Nat.le_floor_iff (by positivity) (n := 1)).mpr
    (by simpa using Real.one_le_exp_iff.mpr (mul_nonneg d.allowed.2.2.2.2.1.1.le (sq_nonneg _)))

private theorem cavityWord_le_transition (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (hr : main d m ∨ lowRange d m) (α : IdleLaw.Word) :
    cavityWord g m α / (dimension d m : ℝ) ≤ transition g m α := by
  let n := (dimension d m : ℝ)
  let p (β : IdleLaw.Word) := cavityWord g m β / n
  let unused : ℝ := 1 - cavityCount g m / n
  have hn : 0 < n := Nat.cast_pos.mpr (dimension_pos m)
  have hu : 0 ≤ unused := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa using cavityCount_le_dimension g m))
  have hp : HasSum p (cavityCount g m / n) := (cavityWord_hasSum g hs hm).div_const n
  have hzero : HasSum (fun β : IdleLaw.Word => if β = 0 then unused else 0) unused := by
    exact hasSum_ite_eq (0 : IdleLaw.Word) unused
  have hfull := hp.add hzero
  have ht := (transition_hasSum_one g m (dimension_pos m)).sub hfull
  have ht' : HasSum (fun β => transition g m β - (p β + if β = 0 then unused else 0)) 0 := by
    convert ht using 1
    dsimp only [unused]
    ring
  have hnon (β : IdleLaw.Word) (hβ : β ≠ 0) : transition g m β = p β :=
    transition_eq_cavity_sum F g m hr β hβ
  have hz : transition g m 0 = p 0 + unused := by
    have h := ht'.tsum_eq
    rw [tsum_eq_single 0 (fun β hβ => by simp only [hnon β hβ, ite_eq_right hβ, add_zero, sub_self]),
      ite_eq_left rfl] at h
    exact sub_eq_zero.mp h
  change p α ≤ transition g m α
  by_cases hα : α = 0
  · subst α
    rw [hz]
    linarith
  · rw [hnon α hα]

/-- The common retained weight uses the original integer multiplicities
and the unfloored total dimension. It is always below the physical trace. -/
def retainedCavityWordMass (m : ℕ) (α : IdleLaw.Word) : ℝ :=
  cavityWord g m α / Real.exp (d.rate * IdleLaw.mass s m ^ 2)

theorem retainedCavityWordMass_le_transition (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (hr : main d m ∨ lowRange d m) (α : IdleLaw.Word) :
    retainedCavityWordMass g m α ≤ transition g m α := by
  refine (div_le_div_of_nonneg_left (cavityWord_nonneg g m α) (Nat.cast_pos.mpr (dimension_pos m)) ?_).trans
    (cavityWord_le_transition g hs hm hr α)
  exact Nat.floor_le (Real.exp_nonneg _)

private def admitEncode (m : ℕ) : AdmittedCavityWord g.slots m ↪ ((g.slots.I m) → ℕ) where
  toFun w i := w.val i.val
  inj' := by
    intro w v he
    apply Subtype.ext
    exact congrArg (fun z : {α : IdleLaw.Word // part α (g.slots.I m)} => z.val) ((wordOnEquiv (g.slots.I m)).symm.injective
      (show (wordOnEquiv (g.slots.I m)).symm ⟨w.val, w.property.1⟩ =
        (wordOnEquiv (g.slots.I m)).symm ⟨v.val, v.property.1⟩ from he))

private theorem wordOn_admitEncode {m : ℕ} (ν : AdmittedCavityWord g.slots m) :
    wordOn (g.slots.I m) (admitEncode g m ν) = ν.val :=
  congrArg Subtype.val ((wordOnEquiv (g.slots.I m)).apply_symm_apply ⟨ν.val, ν.property.1⟩)

private def occupationMass (m : ℕ) (ν : AdmittedCavityWord g.slots m) (u : ℝ) : ℝ :=
  (thermalOccupationProduct (cavityFrequency g.slots m) u (admitEncode g m ν)).toReal

private theorem occupationMass_measurable (m : ℕ) (ν : AdmittedCavityWord g.slots m) :
    Measurable (occupationMass g m ν) := by
  unfold occupationMass thermalOccupationProduct QG.Scalar.Records.geometricOccupationWeight
  refine (Finset.measurable_prod Finset.univ (fun i _ => ?_)).ennreal_toReal
  apply Measurable.ennreal_ofReal
  fun_prop

private theorem occupationMass_le_one (hs : 0 < spacing s) {m : ℕ}
    (ν : AdmittedCavityWord g.slots m) {u : ℝ} (hu : 0 < u) : occupationMass g m ν u ≤ 1 := by
  have h := ENNReal.le_tsum (f := thermalOccupationProduct (cavityFrequency g.slots m) u)
    (admitEncode g m ν)
  rw [thermalOccupationProduct_tsum_one _ (cavityFrequency_pos g.slots hs m) hu] at h
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one

private theorem occupationMass_integrableOn (hs : 0 < spacing s) {m : ℕ}
    (ν : AdmittedCavityWord g.slots m) :
    IntegrableOn (occupationMass g m ν) (Ioi 0) (cavityGaussianLaw d.rate (IdleLaw.mass s m)) := by
  let μ := cavityGaussianLaw d.rate (IdleLaw.mass s m)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * IdleLaw.mass s m) (Real.toNNReal (2 * d.rate))))
  apply Integrable.of_bound (occupationMass_measurable g m ν).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ occupationMass g m ν u from ENNReal.toReal_nonneg)]
  exact occupationMass_le_one g hs ν hu

private theorem conditional_integrable (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) (α : IdleLaw.Word) :
    Integrable (fun u => conditional g m u α) (cavityGaussianLaw d.rate (IdleLaw.mass s m)) := by
  let μ := cavityGaussianLaw d.rate (IdleLaw.mass s m)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * IdleLaw.mass s m) (Real.toNNReal (2 * d.rate))))
  apply Integrable.of_bound (conditional_measurable g m α).aestronglyMeasurable 1
  filter_upwards with u
  have hn := conditional_nonneg g hs hm u α
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  have h := ENNReal.le_tsum (f := fun β => ENNReal.ofReal (conditional g m u β)) α
  rw [conditional_ofReal_tsum_one g hs hm u] at h
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem retainedThermalWord_le_conditional (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) (α : IdleLaw.Word) :
    (∑ ν, occupationMass g m ν u * ‖emitted s F m ν.val α‖ ^ 2) ≤ conditional g m u α := by
  let I := g.slots.I m
  let e := admitEncode g m
  let f (b : I → ℕ) := thermalOccupationProduct (cavityFrequency g.slots m) u b *
    ENNReal.ofReal ‖emitted s F m (wordOn I b) α‖ ^ 2
  have hf (ν : AdmittedCavityWord g.slots m) :
      ENNReal.ofReal (occupationMass g m ν u * ‖emitted s F m ν.val α‖ ^ 2) = f (e ν) := by
    have ht : thermalOccupationProduct (cavityFrequency g.slots m) u (e ν) < ∞ := by
      unfold thermalOccupationProduct
      exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
    rw [occupationMass, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne,
      ENNReal.ofReal_pow (norm_nonneg _)]
    unfold f
    rw [show wordOn I (e ν) = ν.val from wordOn_admitEncode g ν]
  apply (ENNReal.ofReal_le_ofReal_iff (conditional_nonneg g hs hm u α)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun ν _ => mul_nonneg
    (show 0 ≤ occupationMass g m ν u from ENNReal.toReal_nonneg) (sq_nonneg _))]
  simp_rw [hf]
  rw [← Finset.sum_map, ← conditional_eq_thermal_thinning g hs hm hu α]
  exact ENNReal.sum_le_tsum _

private theorem occupationMass_integral (hs : 0 ≤ spacing s) {m : ℕ}
    (ν : AdmittedCavityWord g.slots m) :
    unflooredCavityResidual d (g.slots.I m) (m - index ν.val) /
      Real.exp (d.rate * IdleLaw.mass s m ^ 2) =
      ∫ u in Ioi 0, occupationMass g m ν u ∂cavityGaussianLaw d.rate (IdleLaw.mass s m) := by
  let w : CavityWords (g.slots.I m) m :=
    ⟨ν.val, ν.property.1, ν.property.2.trans (Nat.div_le_self _ _)⟩
  have h := unflooredCavityResidual_eq_gaussian d hs w
  rw [div_eq_iff (Real.exp_ne_zero _)]
  exact h.trans (mul_comm _ _)

/-- Every retained word's mass is also dominated by the original
Gaussian mixture, with the same physical thinning factors. -/
theorem retainedCavityWordMass_le_gaussian (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (α : IdleLaw.Word) : retainedCavityWordMass g m α ≤ gaussianWordMass g m α := by
  let μ := cavityGaussianLaw d.rate (IdleLaw.mass s m)
  let B (ν : AdmittedCavityWord g.slots m) := ‖emitted s F m ν.val α‖ ^ 2
  rw [retainedCavityWordMass, cavityWord, Finset.sum_div]
  calc
    _ ≤ ∑ ν, (∫ u in Ioi 0, occupationMass g m ν u ∂μ) * B ν := by
      apply Finset.sum_le_sum
      intro ν _
      rw [← occupationMass_integral g hs.le ν, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (sub_nonneg.mp (cavityResidual_floorLoss_mem_Ico d (g.slots.I m) _ hs.le).1) (Real.exp_nonneg _)) (sq_nonneg _)
    _ = ∫ u in Ioi 0, ∑ ν, occupationMass g m ν u * B ν ∂μ := by
      rw [integral_finsetSum _ (fun ν _ => (occupationMass_integrableOn g hs ν).mul_const _)]
      simp_rw [integral_mul_const]
      rfl
    _ ≤ ∫ u in Ioi 0, conditional g m u α ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun ν _ =>
        (occupationMass_integrableOn g hs ν).mul_const _)) (conditional_integrable g hs hm α).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact retainedThermalWord_le_conditional g hs hm hu α
    _ ≤ gaussianWordMass g m α :=
      setIntegral_le_integral (conditional_integrable g hs hm α) (ae_of_all _ fun u => conditional_nonneg g hs hm u α)

private theorem l1_le_of_common_mass {ι : Type*} {p q b : ι → ℝ}
    (hp : HasSum p 1) (hq : HasSum q 1) (hb : Summable b)
    (hbp : ∀ i, b i ≤ p i) (hbq : ∀ i, b i ≤ q i) :
    (∑' i, ENNReal.ofReal |p i - q i|) ≤ ENNReal.ofReal (2 * (1 - ∑' i, b i)) := by
  let r (i : ι) := (p i - b i) + (q i - b i)
  have hr (i : ι) : 0 ≤ r i := add_nonneg (sub_nonneg.mpr (hbp i)) (sub_nonneg.mpr (hbq i))
  have hx (i : ι) : |p i - q i| ≤ r i := (abs_le.mpr ⟨by dsimp [r]; linarith [hbp i], by dsimp [r]; linarith [hbq i]⟩)
  have h := (hp.sub hb.hasSum).add (hq.sub hb.hasSum)
  calc
    (∑' i, ENNReal.ofReal |p i - q i|) ≤ ∑' i, ENNReal.ofReal (r i) :=
      ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hx i)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hr h.summable, h.tsum_eq]
      ring

private theorem index_eq_cavity_sum {I : Finset Bin} {ν : IdleLaw.Word} (hν : part ν I) :
    index ν = ∑ i : I, i.val.2 * ν i.val := by
  unfold index Finsupp.sum
  rw [Finset.sum_subset hν (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
  exact (Finset.sum_coe_sort I (fun i : Bin => i.2 * ν i)).symm

private theorem mem_admitEncode_iff (m : ℕ) (a : (g.slots.I m) → ℕ) :
    a ∈ Finset.univ.map (admitEncode g m) ↔ (∑ i, i.val.2 * a i) ≤ m / 10 := by
  let I := g.slots.I m
  have hindex : index (wordOn I a) = ∑ i, i.val.2 * a i := by
    rw [index_eq_cavity_sum (show part (wordOn I a) I from (wordOnEquiv I a).property)]
    simp_rw [wordOn_apply]
    rfl
  rw [← hindex]
  constructor
  · intro h
    obtain ⟨ν, _, rfl⟩ := Finset.mem_map.mp h
    rw [wordOn_admitEncode]
    exact ν.property.2
  · intro h
    let ν : AdmittedCavityWord g.slots m := ⟨wordOn I a, (wordOnEquiv I a).property, h⟩
    exact Finset.mem_map.mpr ⟨ν, Finset.mem_univ _, funext (wordOn_apply a)⟩

private theorem occupationMass_sum_add_tail (hs : 0 < spacing s) {m : ℕ} {u : ℝ} (hu : 0 < u) :
    (∑ ν, occupationMass g m ν u) +
      (∑' a : (g.slots.I m) → ℕ, if m / 10 < ∑ i, i.val.2 * a i then
        thermalOccupationProduct (cavityFrequency g.slots m) u a else 0).toReal = 1 := by
  let I := g.slots.I m
  let f := thermalOccupationProduct (cavityFrequency g.slots m) u
  let S := Finset.univ.map (admitEncode g m)
  have ht : ∑' a, f a = 1 := thermalOccupationProduct_tsum_one _ (cavityFrequency_pos g.slots hs m) hu
  have h := ENNReal.sum_add_tsum_compl S f
  rw [ht, tsum_subtype] at h
  have htail : (S : Set (I → ℕ))ᶜ.indicator f = fun a =>
      if m / 10 < ∑ i, i.val.2 * a i then f a else 0 := by
    funext a
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, S]
    have h := mem_admitEncode_iff g m (show (g.slots.I m) → ℕ from a)
    by_cases ha : a ∈ Finset.univ.map (admitEncode g m)
    · rw [ite_eq_right (not_not.mpr ha), ite_eq_right (not_lt.mpr (h.mp ha))]
    · rw [ite_eq_left ha, ite_eq_left (lt_of_not_ge (mt h.mpr ha))]
  rw [htail] at h
  have hlt₁ : (∑ a ∈ S, f a) < ∞ := by
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    exact h ▸ le_self_add
  have hlt₂ : (∑' a : I → ℕ, if m / 10 < ∑ i, i.val.2 * a i then f a else 0) < ∞ := by
    apply lt_of_le_of_lt _ ENNReal.one_lt_top
    exact h ▸ le_add_self
  have hf (a : I → ℕ) : f a ≠ ∞ := by
    apply ne_of_lt
    exact (ENNReal.le_tsum (f := f) a).trans_lt (ht ▸ ENNReal.one_lt_top)
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hlt₁.ne hlt₂.ne, ENNReal.toReal_sum (fun a _ => hf a),
    Finset.sum_map, ENNReal.toReal_one] at he
  exact he

private theorem occupationMass_sum_le_one (hs : 0 < spacing s) {m : ℕ} {u : ℝ} (hu : 0 < u) :
    (∑ ν, occupationMass g m ν u) ≤ 1 := by
  linarith [occupationMass_sum_add_tail g hs (m := m) hu, ENNReal.toReal_nonneg
    (a := ∑' a : (g.slots.I m) → ℕ, if m / 10 < ∑ i, i.val.2 * a i then
      thermalOccupationProduct (cavityFrequency g.slots m) u a else 0)]

private theorem occupationMass_sum_ge (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : d.rate * IdleLaw.mass s m ≤ u) :
    1 - Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 20)) * (2 : ℝ) ^ (g.slots.I m).card ≤
      ∑ ν, occupationMass g m ν u := by
  have hp : 0 < u := (mul_pos d.allowed.2.2.2.2.1.1 (mul_pos (Nat.cast_pos.mpr hm) hs)).trans_le hu
  have h := stationaryCavity_debitTail_index_le g.slots hs hm hu
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  have hsum := occupationMass_sum_add_tail g hs (m := m) hp
  unfold cavityFrequency at hsum
  linarith

private theorem occupationMass_integral_missing_le (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    1 - (∑ ν, ∫ u in Ioi 0, occupationMass g m ν u ∂cavityGaussianLaw d.rate (IdleLaw.mass s m)) ≤
      2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4)) +
        Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 20)) * (2 : ℝ) ^ (g.slots.I m).card := by
  let E := IdleLaw.mass s m
  let μ := cavityGaussianLaw d.rate E
  let W := Ioo (d.rate * E) (3 * d.rate * E)
  let B := Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ (g.slots.I m).card
  let S u := ∑ ν, occupationMass g m ν u
  let C u := (Ioi (0 : ℝ)).indicator S u
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * E) (Real.toNNReal (2 * d.rate))))
  have hr := d.allowed.2.2.2.2.1.1
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hW : MeasurableSet W := measurableSet_Ioo
  have hS : IntegrableOn S (Ioi 0) μ := integrable_finsetSum _ (fun ν _ => occupationMass_integrableOn g hs ν)
  have hC : Integrable C μ := (integrable_indicator_iff measurableSet_Ioi).mpr hS
  have hf : Integrable (fun u => 1 - C u) μ := (integrable_const _).sub hC
  have hC₀ (u : ℝ) : 0 ≤ C u := Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => ENNReal.toReal_nonneg)) u
  have hinner : (∫ u in W, 1 - C u ∂μ) ≤ B := by
    calc
      _ ≤ ∫ _ in W, B ∂μ := by
        apply integral_mono_ae hf.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := μ) hW] with u hu
        have hpos : 0 < u := (mul_pos hr hE).trans hu.1
        rw [show C u = S u from Set.indicator_of_mem hpos _]
        have h := occupationMass_sum_ge g hs hm hu.1.le
        change 1 - B ≤ S u at h
        linarith
      _ ≤ B := by
        rw [setIntegral_const, smul_eq_mul]
        simpa using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := W)) (show 0 ≤ B by positivity)
  have houter : (∫ u in Wᶜ, 1 - C u ∂μ) ≤ 2 * Real.exp (-(d.rate * E ^ 2 / 4)) := by
    calc
      _ ≤ ∫ _ in Wᶜ, (1 : ℝ) ∂μ := by
        apply integral_mono_ae hf.integrableOn (integrable_const _)
        exact ae_of_all _ (fun u => sub_le_self _ (hC₀ u))
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        exact cavityGaussianLaw_window_tail hr hE.le
  have hfull : (∫ u, 1 - C u ∂μ) =
      1 - ∑ ν, ∫ u in Ioi 0, occupationMass g m ν u ∂μ := by
    rw [integral_sub (integrable_const _) hC, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    rw [← integral_finsetSum _ (fun ν _ => occupationMass_integrableOn g hs ν)]
    exact integral_indicator measurableSet_Ioi
  rw [← hfull, ← integral_add_compl hW hf]
  linarith

/-- The mass missing from both laws is bounded by the Gaussian window
loss, the physical debit tail, and the integer floor loss. -/
def cavityTraceBudget (m : ℕ) (b δ : ℝ) : ℝ :=
  let E := IdleLaw.mass s m
  let N := (g.slots.I m).card
  2 * Real.exp (-(d.rate * E ^ 2 / 4)) +
    Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ N +
    Real.exp (-(d.rate - b / 10) * E ^ 2) * ((1 - Real.exp (-(b * δ)))⁻¹) ^ N

private theorem retainedCavityWordMass_hasSum (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    HasSum (retainedCavityWordMass g m) (cavityCount g m / Real.exp (d.rate * IdleLaw.mass s m ^ 2)) :=
  (cavityWord_hasSum g hs hm).div_const _

private theorem retainedCavityWordMass_missing_le (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hmin : ∀ i ∈ g.slots.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    1 - cavityCount g m / Real.exp (d.rate * IdleLaw.mass s m ^ 2) ≤ cavityTraceBudget g m b δ := by
  let E := IdleLaw.mass s m
  let I := g.slots.I m
  let X := Real.exp (d.rate * E ^ 2)
  let Y (ν : AdmittedCavityWord g.slots m) := unflooredCavityResidual d I (m - index ν.val)
  let N (ν : AdmittedCavityWord g.slots m) := (residual d I (m - index ν.val) : ℝ)
  let P := ((1 - Real.exp (-(b * δ)))⁻¹) ^ I.card
  have hc : (1 - cavityCount g m / X) = (1 - ∑ ν, Y ν / X) + (∑ ν, (Y ν - N ν)) / X := by
    change 1 - (∑ ν, N ν) / X = (1 - ∑ ν, Y ν / X) + (∑ ν, (Y ν - N ν)) / X
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hrounded : (∑ ν, (Y ν - N ν)) / X ≤ Real.exp (-(d.rate - b / 10) * E ^ 2) * P := by
    calc
      _ ≤ (Fintype.card (AdmittedCavityWord g.slots m) : ℝ) / X := by
        apply div_le_div_of_nonneg_right _ (Real.exp_nonneg _)
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (AdmittedCavityWord g.slots m)))
          (fun ν _ => (cavityResidual_floorLoss_mem_Ico d I (m - index ν.val) hs.le).2.le)
      _ ≤ (Real.exp (b * E ^ 2 / 10) * P) / X := by
        apply div_le_div_of_nonneg_right _ (Real.exp_nonneg _)
        simpa only [Nat.card_eq_fintype_card] using stationaryCavity_cutoff_card_le g.slots hs hm hb hδ hmin
      _ = _ := by
        rw [mul_div_right_comm, show X = Real.exp (d.rate * E ^ 2) from rfl, ← Real.exp_sub]
        congr 2
        ring
  have hunfloored := occupationMass_integral_missing_le g hs hm
  simp_rw [← occupationMass_integral g hs.le] at hunfloored
  rw [hc]
  unfold cavityTraceBudget
  exact add_le_add hunfloored hrounded

/-- Total (L^1) error of the true integer cavity gate trace, uniformly
over its common right mixer, on every ordinary level with positive mass.
The estimate includes the coherent zero word. -/
theorem stationaryCavity_traceLaw (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (hr : main d m ∨ lowRange d m) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hmin : ∀ i ∈ g.slots.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    traceLaw g m (cavityTraceBudget g m b δ) := by
  have h := l1_le_of_common_mass (transition_hasSum_one g m (dimension_pos m))
    (gaussianWordMass_hasSum_one g hs hm) (retainedCavityWordMass_hasSum g hs hm).summable
    (retainedCavityWordMass_le_transition g hs hm hr) (retainedCavityWordMass_le_gaussian g hs hm)
  rw [(retainedCavityWordMass_hasSum g hs hm).tsum_eq] at h
  unfold traceLaw
  simp_rw [← gaussianWordMass_eq_canonical]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (retainedCavityWordMass_missing_le g hs hm hb hδ hmin) (by norm_num)))

end QG.Scalar.Microscopic
