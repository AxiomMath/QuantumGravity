import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

/-! The exact `sqrt 3` occupation amplification for the fourth-root weight. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

set_option maxHeartbeats 1000000

open private screenExpOccupation_scale from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent

variable {K : Hilbert} {hbar : ℝ}

/-- The one-particle weight `max(1, exp(k/4))` in Volume III. -/
def enclosureFourthWeight (k : ℝ) : ℂ := (max 1 (Real.exp (k / 4)) : ℝ)

private theorem enclosureFourthWeight_measurable : Measurable enclosureFourthWeight := by
  unfold enclosureFourthWeight
  fun_prop

/-- The positive fourth-root form domain lies in the maximal domain of
the weight bounded below by one used for the number estimate. -/
theorem enclosureFourthWeight_domain (KR : Spectrum areaEnclosureScreenHilbert)
    {a q : dialScreen} (hq : Graph (KR.mult (enclosureExpSymbol (1 / 4))) a q) :
    a ∈ (KR.mult enclosureFourthWeight).domain := by
  let := KR.finite a
  rw [KR.domain _ enclosureFourthWeight_measurable]
  apply ((integrable_const (1 : ℝ)).add
    ((KR.domain _ (enclosureExpSymbol_measurable _) a).mp hq.choose)).mono'
  · exact (enclosureFourthWeight_measurable.norm.pow_const 2).aestronglyMeasurable
  · apply ae_of_all
    intro k
    simp only [enclosureFourthWeight, enclosureExpSymbol, Complex.norm_real,
      Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _)),
      Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    rw [show (1 / 4 : ℝ) * k = k / 4 by ring]
    rcases le_total (1 : ℝ) (Real.exp (k / 4)) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, one_pow]
      linarith only [sq_nonneg (Real.exp (k / 4))]

private theorem numberCut_wave (F : Fock K hbar) (n m : ℕ) (v : K.E) :
    F.wave m (F.number.P ({(n : ℝ)} : Set ℝ) v) =ᵐ[volume]
      if m = n then F.wave m v else 0 := by
  filter_upwards [F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m v] with k hk
  rw [hk, mem_singleton_iff, Nat.cast_inj]
  split_ifs <;> rfl

/-- The sum of the squared norms of the exact ordinary occupation
projections is the squared physical Fock norm. -/
theorem ordinary_occupation_norm_hasSum (F : Fock K hbar) (v : K.E) :
    HasSum (fun n : ℕ => ‖F.number.P ({(n : ℝ)} : Set ℝ) v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := (F.inner v v).map Complex.reCLM Complex.reCLM.continuous
  rw [show Complex.reCLM ⟪v,v⟫_ℂ = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at h
  apply h.congr_fun
  intro n
  let w := F.number.P ({(n : ℝ)} : Set ℝ) v
  symm
  change (sectorInner (F.wave n v) (F.wave n v)).re = ‖w‖ ^ 2
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, ← (F.inner w w).tsum_eq]
  rw [tsum_eq_single n]
  · have hn := numberCut_wave F n n v
    simp only [ite_true] at hn
    rw [sectorInner_congr hn hn]
    rfl
  · intro m hm
    have he := numberCut_wave F n m v
    rw [ite_eq_right hm] at he
    rw [sectorInner_congr he he]
    simp [sectorInner]

/-- Each actual occupation gains `(sqrt 3)^n` after applying the
one-particle scalar to every coherent leg. -/
theorem coherentNumberAmplification_occupation (F : Fock K hbar)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (r : ι → dialScreen) (n : ℕ) :
    F.number.P ({(n : ℝ)} : Set ℝ)
      (∑ i ∈ s, c i • screenExp F ((Real.sqrt 3 : ℂ) • r i)) =
    (Real.sqrt 3 : ℂ) ^ n • ∑ i ∈ s, c i • screenExpOccupation F n (r i) := by
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change c i • screenExpOccupation F n ((Real.sqrt 3 : ℂ) • r i) = _
  rw [screenExpOccupation_scale, smul_comm]

/-- For the actual finite Weyl combination, the literal weighted
coherent column has squared norm given by `∑ 3^n b_n²`. -/
theorem coherentFourthWeight_number_budget (F : Fock K hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (a r : ι → dialScreen)
    (h : ∀ i ∈ s, Graph (KR.mult enclosureFourthWeight) (a i) (r i)) :
    let v := ∑ i ∈ s, c i • screenExp F (a i)
    let w := ∑ i ∈ s, c i • screenExp F ((Real.sqrt 3 : ℂ) • r i)
    (v,w) ∈ coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ∧
      HasSum (fun n : ℕ => (3 : ℝ)^n * ‖∑ i ∈ s, c i • screenExpOccupation F n (r i)‖ ^ 2) (‖w‖ ^ 2) := by
  intro v w
  refine ⟨coherentWeightGraph_sum F _ s c a _ (fun i hi =>
    graphSmul enclosureFourthWeight_measurable (h i hi) (Real.sqrt 3 : ℂ)), ?_⟩
  apply (ordinary_occupation_norm_hasSum F w).congr_fun
  intro n
  symm
  change ‖F.number.P ({(n : ℝ)} : Set ℝ)
    (∑ i ∈ s, c i • screenExp F ((Real.sqrt 3 : ℂ) • r i))‖ ^ 2 = _
  rw [coherentNumberAmplification_occupation, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, Nat.mul_comm n 2,
    pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end QG.Scalar.Laboratory.Enlargement
