import QG.Scalar.BlackHoles.Microscopic.Residence.CavityContactTrace
import QG.Scalar.BlackHoles.Microscopic.Residence.CavityGaussianWindow
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactProbability
import Mathlib.Data.Finsupp.Encodable

/-! The canonical conditional trace is the thinned product temperature law
on the same finite participating list as the reciprocal contact. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped Classical BigOperators ENNReal ComplexConjugate

namespace QG.Scalar.Microscopic

open private tsum_occupation_product tsum_ofReal_geometric_mul from QG.Scalar.BlackHoles.Microscopic.Residence.CavityDiscard

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private theorem countableModeIndex : Countable ModeIndex := by
  let encode : Species → Fin 3 := fun
    | .scalar => 0
    | .odd => 1
    | .polar => 2
  have he : Function.Injective encode := by
    intro i j h
    cases i <;> cases j <;> first | rfl | simp [encode] at h
  let e (i : ModeIndex) : Fin 3 × ((n : ℕ) × Fin (2 * n + 1)) :=
    (encode i.type, ⟨i.degree, i.component⟩)
  apply Function.Injective.countable (f := e)
  rintro ⟨i, l, m, hi⟩ ⟨j, k, n, hj⟩ h
  have hij : i = j := he (congrArg Prod.fst h)
  have hlk : l = k := congrArg (fun p => p.2.1) h
  subst j k
  have hmn : m = n := eq_of_heq ((Sigma.mk.inj (congrArg Prod.snd h)).2)
  subst n
  rfl

private def wordOn (I : Finset Bin) (a : I → ℕ) : IdleLaw.Word :=
  Finsupp.onFinset I (fun i => if hi : i ∈ I then a ⟨i, hi⟩ else 0) (by
    intro i hi
    by_contra hn
    exact hi (dite_eq_right hn))

private theorem wordOn_apply {I : Finset Bin} (a : I → ℕ) (i : I) : wordOn I a i.val = a i := by
  simp [wordOn, i.property]

private def wordOnEquiv (I : Finset Bin) : (I → ℕ) ≃ {α : IdleLaw.Word // part α I} where
  toFun a := ⟨wordOn I a, Finsupp.support_onFinset_subset⟩
  invFun α i := α.val i.val
  left_inv a := funext (wordOn_apply a)
  right_inv := by
    intro α
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ I
    · simp [wordOn, hi]
    · simp [wordOn, hi, Finsupp.notMem_support_iff.mp (fun h => hi (α.property h))]

private theorem transmission_eq_norm (F : Barrier) (i : ModeIndex) (z : ℝ) :
    ‖scattering F i z 1 0‖ ^ 2 = Γ F i.type i.degree z := by
  simp [scattering, BH.trans, Γ]

/-- The exact binomial thinning weights of the passive contact. Its
complex phases remain in the operator and cancel in this diagonal trace. -/
theorem emitted_norm_eq_thinning (F : Barrier) (m : ℕ) {I : Finset Bin} {ν α : IdleLaw.Word}
    (hν : part ν I) (hα : part α I) (hpos : ∀ i ∈ I, 0 < IdleLaw.mass s m * IdleLaw.mass s i.2) :
    ‖emitted s F m ν α‖ ^ 2 = ∏ i : I,
      occupationThinningKernel (Γ F i.val.1.type i.val.1.degree (IdleLaw.mass s m * IdleLaw.mass s i.val.2))
        (ν i.val) (α i.val) := by
  by_cases ha : α ≤ ν
  · let a : Transmitted I ν := fun i => ⟨α i.val, Nat.lt_succ_of_le (ha i.val)⟩
    have he : transmittedWord a = α := by
      ext j
      by_cases hj : j ∈ I
      · rw [transmittedWord_apply a hj]
      · simp [transmittedWord, hj, Finsupp.notMem_support_iff.mp fun h => hj (hα h)]
    nth_rw 1 [← he, emitted_transmittedWord s F m hν, Complex.norm_prod]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    let z := IdleLaw.mass s m * IdleLaw.mass s i.val.2
    have hT := transmission_eq_norm F i.val.1 z
    have hR : ‖scattering F i.val.1 z 0 0‖ ^ 2 = 1 - Γ F i.val.1.type i.val.1.degree z := by
      linarith [scattering_horizon_column F i.val.1 (hpos i.val i.property)]
    rw [norm_splitCoefficient_sq, hT, hR, occupationThinningKernel]
    dsimp [a]
    ring
  · have hn : ¬ ∀ i, α i ≤ ν i := ha
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hiI : i ∈ I := hα (Finsupp.mem_support_iff.mpr (by omega))
    rw [IdleLaw.emitted, ite_eq_right ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    symm
    apply Finset.prod_eq_zero (i := ⟨i, hiI⟩) (Finset.mem_univ _)
    simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt hi]

private def cavityFrequency (D : Allocation d) (m : ℕ) (i : D.I m) : ℝ := IdleLaw.mass s i.val.2

private def cavityTransmission (D : Allocation d) (F : Barrier) (m : ℕ) (i : D.I m) : ℝ :=
  Γ F i.val.1.type i.val.1.degree (IdleLaw.mass s m * cavityFrequency D m i)

private theorem cavityFrequency_pos (D : Allocation d) (hs : 0 < spacing s) (m : ℕ) (i : D.I m) :
    0 < cavityFrequency D m i :=
  mul_pos (Nat.cast_pos.mpr ((D.bands m i.val).mp i.property).1) hs

private theorem cavityTransmission_bounds (D : Allocation d) (F : Barrier) (hs : 0 < spacing s)
    {m : ℕ} (hm : 0 < m) (i : D.I m) : cavityTransmission D F m i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := QG.Scalar.Barriers.transmission_bounds F i.val.1.high
    (mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs) (cavityFrequency_pos D hs m i))
  exact ⟨h.1.le, h.2⟩

private def thermalParameter (ω T u : ℝ) : ℝ :=
  let n := T / (Real.exp (u * ω) - 1)
  n / (1 + n)

private theorem thermalParameter_bounds {ω T u : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (hu : 0 < u) :
    0 ≤ thermalParameter ω T u ∧ thermalParameter ω T u < 1 := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu hω))
  let n := T / (Real.exp (u * ω) - 1)
  have hn : 0 ≤ n := div_nonneg hT hd.le
  change 0 ≤ n / (1 + n) ∧ n / (1 + n) < 1
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem geometricOccupationWeight_thermalParameter {ω T u : ℝ}
    (hω : 0 < ω) (hT : 0 ≤ T) (hu : 0 < u) (a : ℕ) :
    geometricOccupationWeight (thermalParameter ω T u) a =
      (thermalParameter ω T u) ^ a / (1 + T / (Real.exp (u * ω) - 1)) := by
  let n := T / (Real.exp (u * ω) - 1)
  have hn : 0 ≤ n := div_nonneg hT (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu hω))).le
  change (1 - n / (1 + n)) * (n / (1 + n)) ^ a = (n / (1 + n)) ^ a / (1 + n)
  have h : 1 - n / (1 + n) = (1 + n)⁻¹ := by
    field_simp; ring
  rw [h]
  ring

private theorem conditional_eq_geometric (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) {α : IdleLaw.Word} (hα : part α (g.slots.I m)) :
    conditional g m u α = ∏ i : g.slots.I m,
      geometricOccupationWeight (thermalParameter (cavityFrequency g.slots m i)
        (cavityTransmission g.slots F m i) u) (α i.val) := by
  rw [conditional]
  simp only [ite_eq_right hu.not_ge, ite_eq_left hα, ← Finset.prod_coe_sort (g.slots.I m)]
  apply Finset.prod_congr rfl
  intro i _
  exact (geometricOccupationWeight_thermalParameter (cavityFrequency_pos g.slots hs m i)
    (cavityTransmission_bounds g.slots F hs hm i).1 hu _).symm

private theorem occupationThinningKernel_le_one {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1) (n k : ℕ) :
    occupationThinningKernel T n k ≤ 1 := by
  have hs : Summable (occupationThinningKernel T n) := by
    apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt (show n < j by omega)]
  simpa only [Finset.sum_singleton, occupationThinningKernel_sum] using
    hs.sum_le_tsum {k} (fun j _ => occupationThinningKernel_nonneg hT₀ hT₁ n j)

private theorem thermal_bin_thinning_ennreal {ω T u : ℝ} (hω : 0 < ω) (hu : 0 < u)
    (ht : T ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    (∑' b, ENNReal.ofReal (geometricOccupationWeight (Real.exp (-u * ω)) b *
      occupationThinningKernel T b a)) =
    ENNReal.ofReal (geometricOccupationWeight (thermalParameter ω T u) a) := by
  let p := geometricOccupationWeight (Real.exp (-u * ω))
  have hq₀ : 0 ≤ Real.exp (-u * ω) := Real.exp_nonneg _
  have hq₁ : Real.exp (-u * ω) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hω)
  have hp (b : ℕ) : 0 ≤ p b := mul_nonneg (sub_nonneg.mpr hq₁.le) (pow_nonneg hq₀ b)
  have h (b : ℕ) : 0 ≤ p b * occupationThinningKernel T b a :=
    mul_nonneg (hp b) (occupationThinningKernel_nonneg ht.1 ht.2 b a)
  have hsum := (summable_geometricOccupationWeight hq₀ hq₁).of_nonneg_of_le h
    (fun b => mul_le_of_le_one_right (hp b) (occupationThinningKernel_le_one ht.1 ht.2 b a))
  rw [← ENNReal.ofReal_tsum_of_nonneg h hsum]
  congr 1
  change thinnedOccupationWeight T p a = _
  rw [geometricOccupationWeight_thermalParameter hω ht.1 hu]
  simpa only [p, neg_mul, thermalParameter] using thermal_bin_thinning (mul_pos hu hω) ht.1 ht.2 a

/-- Full pushforward of the untruncated thermal product through the
physical contact amplitudes, with the same outgoing word on both sides. -/
theorem conditional_eq_thermal_thinning (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) (α : IdleLaw.Word) :
    (∑' b : (g.slots.I m) → ℕ, thermalOccupationProduct (cavityFrequency g.slots m) u b *
      ENNReal.ofReal ‖emitted s F m (wordOn (g.slots.I m) b) α‖ ^ 2) =
      ENNReal.ofReal (conditional g m u α) := by
  let I := g.slots.I m
  let ω := cavityFrequency g.slots m
  let T := cavityTransmission g.slots F m
  have hT := cavityTransmission_bounds g.slots F hs hm
  by_cases hα : part α I
  · have he (b : I → ℕ) :
        thermalOccupationProduct ω u b * ENNReal.ofReal ‖emitted s F m (wordOn I b) α‖ ^ 2 =
          ∏ i : I, ENNReal.ofReal
            (geometricOccupationWeight (Real.exp (-u * ω i)) (b i) * occupationThinningKernel (T i) (b i) (α i.val)) := by
      rw [← ENNReal.ofReal_pow (norm_nonneg _), emitted_norm_eq_thinning F m
        (show part (wordOn I b) I from Finsupp.support_onFinset_subset) hα
        (fun i hi => mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs) (cavityFrequency_pos g.slots hs m ⟨i, hi⟩))]
      simp only [wordOn_apply]
      change thermalOccupationProduct ω u b * ENNReal.ofReal
        (∏ i : I, occupationThinningKernel (T i) (b i) (α i.val)) = _
      rw [ENNReal.ofReal_prod_of_nonneg (fun (i : I) _ => occupationThinningKernel_nonneg (hT i).1 (hT i).2 _ _),
        thermalOccupationProduct, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hp : 0 ≤ geometricOccupationWeight (Real.exp (-u * ω i)) (b i) :=
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (cavityFrequency_pos g.slots hs m i).le)))
          (pow_nonneg (Real.exp_nonneg _) _)
      exact (ENNReal.ofReal_mul hp).symm
    rw [tsum_congr he]
    rw [tsum_occupation_product (fun (i : I) k => ENNReal.ofReal
      (geometricOccupationWeight (Real.exp (-u * ω i)) k * occupationThinningKernel (T i) k (α i.val))),
      conditional_eq_geometric g hs hm hu hα]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      have h := thermalParameter_bounds (cavityFrequency_pos g.slots hs m i) (hT i).1 hu
      exact mul_nonneg (sub_nonneg.mpr h.2.le) (pow_nonneg h.1 _))]
    exact Finset.prod_congr rfl fun i _ => thermal_bin_thinning_ennreal
      (cavityFrequency_pos g.slots hs m i) hu (hT i) _
  · have he (b : I → ℕ) : emitted s F m (wordOn I b) α = 0 := by
      rw [IdleLaw.emitted, ite_eq_right]
      intro hle
      apply hα
      intro i hi
      exact Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr (fun hz =>
        Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (hz ▸ hle i))))
    simp [he, conditional, hu.not_ge, hα, I]

/-- The exact canonical conditional word law has unit mass at each
inverse temperature. Nonpositive temperatures assign mass to vacuum. -/
theorem conditional_ofReal_tsum_one (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    (∑' α, ENNReal.ofReal (conditional g m u α)) = 1 := by
  by_cases hu : 0 < u
  · let I := g.slots.I m
    let q (i : I) := thermalParameter (cavityFrequency g.slots m i) (cavityTransmission g.slots F m i) u
    have hq (i : I) := thermalParameter_bounds (cavityFrequency_pos g.slots hs m i)
      (cavityTransmission_bounds g.slots F hs hm i).1 hu
    have hzero (α : IdleLaw.Word) (hα : ¬ part α I) : conditional g m u α = 0 := by
      simp [conditional, hu.not_ge, hα, I]
    have hh : (∑' α : {α : IdleLaw.Word // part α I}, ENNReal.ofReal (conditional g m u α.val)) =
        ∑' α, ENNReal.ofReal (conditional g m u α) := by
      refine (tsum_subtype {α : IdleLaw.Word | part α I}
        (fun α => ENNReal.ofReal (conditional g m u α))).trans ?_
      apply tsum_congr
      intro α
      by_cases hα : part α I <;> simp [Set.indicator, hα, hzero]
    rw [← hh, ← (wordOnEquiv I).tsum_eq]
    simp_rw [conditional_eq_geometric g hs hm hu (wordOnEquiv I _).property]
    simp only [wordOnEquiv, Equiv.coe_fn_mk, wordOn_apply]
    rw [show (fun a : I → ℕ => ENNReal.ofReal (∏ i : I, geometricOccupationWeight (q i) (a i))) =
        (fun a => ∏ i : I, ENNReal.ofReal (geometricOccupationWeight (q i) (a i))) by
      funext a
      exact ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hq i).2.le) (pow_nonneg (hq i).1 _))]
    rw [tsum_occupation_product (fun (i : I) (k : ℕ) => ENNReal.ofReal (geometricOccupationWeight (q i) k))]
    apply Finset.prod_eq_one
    intro i _
    simp only [geometricOccupationWeight]
    rw [tsum_ofReal_geometric_mul (sub_nonneg.mpr (hq i).2.le) (hq i).1 (hq i).2,
      div_self (sub_ne_zero.mpr (hq i).2.ne'), ENNReal.ofReal_one]
  · rw [tsum_eq_single 0]
    · simp [conditional, le_of_not_gt hu]
    · intro α hα
      simp [conditional, le_of_not_gt hu, hα]

theorem conditional_measurable (g : Gates F d) (m : ℕ) (α : IdleLaw.Word) :
    Measurable (fun u => conditional g m u α) := by
  unfold conditional
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  by_cases hα : part α (g.slots.I m)
  · simp only [ite_eq_left hα]
    fun_prop
  · simpa only [ite_eq_right hα] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))

theorem conditional_nonneg (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (u : ℝ) (α : IdleLaw.Word) : 0 ≤ conditional g m u α := by
  by_cases hu : 0 < u
  · by_cases hα : part α (g.slots.I m)
    · rw [conditional_eq_geometric g hs hm hu hα]
      apply Finset.prod_nonneg
      intro i _
      have h := thermalParameter_bounds (cavityFrequency_pos g.slots hs m i)
        (cavityTransmission_bounds g.slots F hs hm i).1 hu
      exact mul_nonneg (sub_nonneg.mpr h.2.le) (pow_nonneg h.1 _)
    · simp [conditional, hu.not_ge, hα]
  · unfold conditional
    rw [ite_eq_left (le_of_not_gt hu)]
    split <;> norm_num

/-- The word probability after averaging over the full Gaussian,
including its nonpositive-temperature vacuum assignment. -/
def gaussianWordMass (g : Gates F d) (m : ℕ) (α : IdleLaw.Word) : ℝ :=
  ∫ u, conditional g m u α ∂cavityGaussianLaw d.rate (IdleLaw.mass s m)

theorem gaussianWordMass_eq_canonical (g : Gates F d) (m : ℕ) (α : IdleLaw.Word) :
    gaussianWordMass g m α = ∫ u, conditional g m u α *
      Real.exp (-(u - 2 * d.rate * IdleLaw.mass s m) ^ 2 / (4 * d.rate)) / Real.sqrt (4 * Real.pi * d.rate) := by
  rw [gaussianWordMass, integral_cavityGaussianLaw d.allowed.2.2.2.2.1.1]
  congr 1
  funext u
  unfold cavityGaussianDensity
  ring

theorem gaussianWordMass_hasSum_one (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) :
    HasSum (gaussianWordMass g m) 1 := by
  let : Countable ModeIndex := countableModeIndex
  let μ := cavityGaussianLaw d.rate (IdleLaw.mass s m)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * IdleLaw.mass s m) (Real.toNNReal (2 * d.rate))))
  let q (α : IdleLaw.Word) (u : ℝ) := ENNReal.ofReal (conditional g m u α)
  let Q (α : IdleLaw.Word) := ∫⁻ u, q α u ∂μ
  have hq (α : IdleLaw.Word) : Measurable (q α) := (conditional_measurable g m α).ennreal_ofReal
  have hsum : (∑' α, Q α) = 1 := by
    unfold Q
    rw [← lintegral_tsum (fun α => (hq α).aemeasurable)]
    simp only [q, conditional_ofReal_tsum_one g hs hm, lintegral_const, measure_univ, mul_one]
  have htop (α : IdleLaw.Word) : Q α ≠ ∞ := by
    exact (lt_of_le_of_lt (ENNReal.le_tsum α) (hsum.symm ▸ ENNReal.one_lt_top)).ne
  have hreal (α : IdleLaw.Word) : (Q α).toReal = gaussianWordMass g m α := by
    dsimp only [Q]
    rw [← integral_toReal (hq α).aemeasurable (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [q, ENNReal.toReal_ofReal (conditional_nonneg g hs hm _ _), gaussianWordMass, μ]
  have htsum : (∑' α, (Q α).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq htop, hsum, ENNReal.toReal_one]
  have h := (ENNReal.summable_toReal (hsum.symm ▸ ENNReal.one_ne_top)).hasSum
  rw [htsum] at h
  exact h.congr_fun fun α => (hreal α).symm

end QG.Scalar.Microscopic
