import QG.Boson.Diagonal
import QG.Scalar.Fields.Occupation.NumberRow

/-! The common number-row spectral law, its multipliers and the resulting isometry. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

private abbrev NumberDatum (c : Constants) :=
  {p : ℕ × ℝ // ∃ k : Shell p.1, Guard.A c k = p.2}

private def numberDatum (c : Constants) (n : ℕ) (k : Shell n) : NumberDatum c :=
  ⟨(n, Guard.A c k), ⟨k, rfl⟩⟩

private theorem numberDatum_represented (c : Constants) (p : NumberDatum c) :
    ∃ (n : ℕ) (k : Shell n), p = numberDatum c n k := by
  obtain ⟨⟨n, a⟩, k, hk⟩ := p
  exact ⟨n, k, Subtype.ext (Prod.ext rfl hk.symm)⟩

private def numberObservable (c : Constants) : ShellObservable (NumberDatum c) where
  value := numberDatum c
  measurable n := Measurable.subtype_mk (measurable_const.prodMk (measurable_guardA c n))
  perm n σ k := by
    apply Subtype.ext
    change (n, Guard.A c (k ∘ σ)) = (n, Guard.A c k)
    congr 1
    exact Equiv.sum_comp σ fun i => rounded (frequency c (k i))

private def numberSymbol (c : Constants) (b : Guard.Steps) (j : ℕ) (p : NumberDatum c) : ℂ :=
  numberRowProfile b p.1.1 p.1.2 j

private theorem numberSymbol_value (c : Constants) (b : Guard.Steps) (j : ℕ) (n : ℕ)
    (k : Shell n) :
    numberSymbol c b j (numberDatum c n k) = (Guard.numberRow c b k j : ℂ) := by
  rw [numberRow_eq_profile]
  rfl

private theorem numberSymbol_norm (c : Constants) (b : Guard.Steps) (j : ℕ) (p : NumberDatum c) :
    ‖numberSymbol c b j p‖ ≤ 1 := by
  obtain ⟨n, k, rfl⟩ := numberDatum_represented c p
  rw [numberSymbol_value, Complex.norm_real, Real.norm_eq_abs]
  exact numberRow_abs_le_one c b k j

private theorem numberSymbol_borel (c : Constants) (b : Guard.Steps) (j : ℕ) :
    IsBoundedBorel (numberSymbol c b j) := by
  refine ⟨?_, 1, numberSymbol_norm c b j⟩
  have hr (n : ℕ) : Measurable (fun a : ℝ => (n : ℝ) / (1 + a) ^ 6) :=
    measurable_const.div ((measurable_const.add measurable_id).pow_const 6)
  have hn : Measurable b.number := (b.support.2.2.2.2.2.2.1 0).continuous.measurable
  have ha (n : ℕ) : Measurable (fun a : ℝ => Real.pi * b.number (n / (1 + a)^6) / 2) :=
    (measurable_const.mul (hn.comp (hr n))).div_const 2
  have hm (n : ℕ) : Measurable (fun a : ℝ => numberRowProfile b n a j) := by
    cases j with
    | zero => exact Real.continuous_cos.measurable.comp (ha n)
    | succ j => exact (Real.continuous_sin.measurable.comp (ha n)).mul measurable_const
  have hpair : Measurable (fun p : ℕ × ℝ => (numberRowProfile b p.1 p.2 j : ℂ)) :=
    measurable_from_prod_countable_right fun n => (hm n).complex_ofReal
  exact hpair.comp measurable_subtype_coe

private theorem numberSymbol_square (c : Constants) (b : Guard.Steps) (p : NumberDatum c) :
    HasSum (fun j => ‖numberSymbol c b j p‖ ^ 2) 1 := by
  obtain ⟨n, k, rfl⟩ := numberDatum_represented c p
  simpa only [numberSymbol_value, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (Canonical.BH.numberRow_square c b k)

variable {H : Hilbert} (c : Constants) (b : Guard.Steps) (S : Sectors H)

/-- The actual bounded number-row multiplier on the symmetric Fock space. -/
def numberMultiplier (j : ℕ) : Op H :=
  ((numberObservable c).spectral S).bounded (numberSymbol c b j)

theorem numberMultiplier_wave (j n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (numberMultiplier c b S j v) k =
      Guard.numberRow c b k j • S.wave n v k := by
  filter_upwards [(numberObservable c).spectral_bounded S (numberSymbol_borel c b j) n v]
    with k hk
  rw [show (numberObservable c).value n k = numberDatum c n k from rfl, numberSymbol_value] at hk
  exact hk

theorem numberMultiplier_norm_le_one (j : ℕ) : ‖numberMultiplier c b S j‖ ≤ 1 :=
  boundedNorm _ (numberSymbol_borel c b j) zero_le_one (numberSymbol_norm c b j)

theorem numberMultiplier_selfAdjoint (j : ℕ) : IsSelfAdjoint (numberMultiplier c b S j) := by
  change (numberMultiplier c b S j).adjoint = numberMultiplier c b S j
  unfold numberMultiplier
  rw [boundedAdj _ (numberSymbol_borel c b j)]
  congr 1
  funext p
  simp [numberSymbol]

theorem numberMultiplier_square_sum (v : H.E) :
    HasSum (fun j => ‖numberMultiplier c b S j v‖ ^ 2) (‖v‖ ^ 2) := by
  let A := (numberObservable c).spectral S
  let μ := A.law v
  let : IsFiniteMeasure μ := A.finite v
  have hrow (j : ℕ) : ENNReal.ofReal (‖numberMultiplier c b S j v‖ ^ 2) =
      ∫⁻ p, ENNReal.ofReal (‖numberSymbol c b j p‖ ^ 2) ∂μ := by
    have hbb := numberSymbol_borel c b j
    have hg : Graph (A.mult (numberSymbol c b j)) v (numberMultiplier c b S j v) := by
      rw [A.agrees _ hbb]
      exact ⟨Submodule.mem_top, rfl⟩
    rw [graphNorm A hbb.1 hg]
    exact ofReal_integral_eq_lintegral_ofReal ((A.domain _ hbb.1 v).mp hg.choose)
      (ae_of_all _ fun _ => sq_nonneg _)
  have hpoint (p : NumberDatum c) : (∑' j, ENNReal.ofReal (‖numberSymbol c b j p‖ ^ 2)) = 1 := by
    have hp := numberSymbol_square c b p
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq,
      ENNReal.ofReal_one]
  have htotal : (∑' j, ENNReal.ofReal (‖numberMultiplier c b S j v‖ ^ 2)) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
    calc
      _ = ∑' j, ∫⁻ p, ENNReal.ofReal (‖numberSymbol c b j p‖ ^ 2) ∂μ := tsum_congr hrow
      _ = ∫⁻ p, ∑' j, ENNReal.ofReal (‖numberSymbol c b j p‖ ^ 2) ∂μ :=
        (lintegral_tsum fun j => ((numberSymbol_borel c b j).1.norm.pow_const 2).ennreal_ofReal.aemeasurable).symm
      _ = μ Set.univ := by simp only [hpoint, lintegral_const, one_mul]
      _ = ENNReal.ofReal (‖v‖ ^ 2) := by
        rw [← lawMass A v, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hfin : (∑' j, ENNReal.ofReal (‖numberMultiplier c b S j v‖ ^ 2)) ≠ ∞ :=
    htotal.trans_ne ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), htotal] at h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

/-- The number multipliers jointly embed the Fock space isometrically into the square-summable sequence of rows. -/
def numberIsometry : H.E →ₗᵢ[ℂ] Idle H ℕ :=
  let col (v : H.E) : Idle H ℕ := ⟨fun j => numberMultiplier c b S j v,
    memℓp_gen (by simpa using (numberMultiplier_square_sum c b S v).summable)⟩
  { toFun := col
    map_add' := fun v w => lp.ext (funext fun j => map_add (numberMultiplier c b S j) v w)
    map_smul' := fun a v => lp.ext (funext fun j => map_smul (numberMultiplier c b S j) a v)
    norm_map' := fun v => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have h := lp.norm_rpow_eq_tsum (by norm_num) (col v)
      norm_num at h
      exact h.trans (numberMultiplier_square_sum c b S v).tsum_eq }

theorem numberIsometry_apply (v : H.E) (j : ℕ) :
    numberIsometry c b S v j = numberMultiplier c b S j v :=
  rfl

private def countRegion (c : Constants) : Set (NumberDatum c) :=
  {p | (p.1.1 : ℝ) ≤ 2 * (1 + p.1.2)^6}

private theorem measurable_countRegion (c : Constants) : MeasurableSet (countRegion c) := by
  have hn : Measurable (fun p : NumberDatum c => (p.1.1 : ℝ)) :=
    measurable_from_nat.comp (measurable_fst.comp measurable_subtype_coe)
  have ha : Measurable (fun p : NumberDatum c => p.1.2) :=
    measurable_snd.comp measurable_subtype_coe
  exact measurableSet_le hn (measurable_const.mul ((measurable_const.add ha).pow_const 6))

/-- The exact number-support projection, using the inclusive guard threshold. -/
def numberCountProjection : Op H :=
  ((numberObservable c).spectral S).P (countRegion c)

theorem numberCountProjection_wave (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (numberCountProjection c S v) k =
      if Guard.inCount c k then S.wave n v k else 0 :=
  (numberObservable c).spectral_event S (countRegion c) (measurable_countRegion c) n v

theorem numberCountProjection_spec :
    IsSelfAdjoint (numberCountProjection c S) ∧
      numberCountProjection c S * numberCountProjection c S = numberCountProjection c S := by
  let A := (numberObservable c).spectral S
  change IsSelfAdjoint (A.P (countRegion c)) ∧
    A.P (countRegion c) * A.P (countRegion c) = A.P (countRegion c)
  have hm := measurable_countRegion c
  refine ⟨A.symm _ hm, ?_⟩
  rw [← A.inter _ _ hm hm, Set.inter_self]

private theorem countRegion_symbol_zero (p : NumberDatum c) (hp : p ∉ countRegion c) :
    numberSymbol c b 0 p = 0 := by
  obtain ⟨n, k, rfl⟩ := numberDatum_represented c p
  change ¬ Guard.inCount c k at hp
  rw [numberSymbol_value, Canonical.BH.first_vanish c b k hp, Complex.ofReal_zero]

theorem numberCountProjection_first :
    numberCountProjection c S * numberMultiplier c b S 0 = numberMultiplier c b S 0 ∧
      numberMultiplier c b S 0 * numberCountProjection c S = numberMultiplier c b S 0 := by
  let A := (numberObservable c).spectral S
  let f := numberSymbol c b 0
  let g := ind (countRegion c)
  have hf := numberSymbol_borel c b 0
  have hg := indBB (measurable_countRegion c)
  have he : g * f = f := by
    funext p
    change (countRegion c).indicator (1 : NumberDatum c → ℂ) p * numberSymbol c b 0 p =
      numberSymbol c b 0 p
    by_cases hp : p ∈ countRegion c
    · simp [hp]
    · simp [hp, countRegion_symbol_zero c b p hp]
  have he' : f * g = f := (mul_comm f g).trans he
  have hproj : A.bounded g = numberCountProjection c S :=
    boundedInd A (measurable_countRegion c)
  constructor <;> ext v
  · change numberCountProjection c S (A.bounded f v) = A.bounded f v
    rw [← hproj, boundedMul A hg hf, he]
  · change A.bounded f (numberCountProjection c S v) = A.bounded f v
    rw [← hproj, boundedMul A hf hg, he']

/-- The concrete first row is positive below the count threshold and vanishes at the threshold. -/
theorem guardSteps_first_ne_zero_iff {n : ℕ} (k : Shell n) :
    Guard.numberRow c guardSteps k 0 ≠ 0 ↔ (n : ℝ) < 2 * (1 + Guard.A c k)^6 := by
  refine ⟨fun h => lt_of_not_ge fun hn =>
    h (Canonical.BH.numberRow_high c guardSteps k hn).1, fun hn => ?_⟩
  let d := (1 + Guard.A c k)^6
  let t := ((n : ℝ) / d - 1) / (2 - 1)
  have ha : 0 ≤ Guard.A c k := by
    unfold Guard.A sumEnergy
    exact Finset.sum_nonneg fun i _ => rounded_nonneg (by unfold frequency Constants.length; positivity)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : t < 1 := by
    dsimp [t]
    norm_num
    linarith [(div_lt_iff₀ hd).mpr hn]
  have hnonneg := mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg t)
  have hlt := mul_lt_mul_of_pos_left (Real.smoothTransition.lt_one_of_lt_one ht) Real.pi_pos
  apply ne_of_gt
  change 0 < Real.cos (Real.pi * Real.smoothTransition t / 2)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

end QG.Scalar.Fields
