import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrdinaryDyad
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFinitePrice
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag
import QG.Witness.SpectralStock

/-! The actual good and bad dyad prices are bounded by the whole
unrestricted lower-price form, with the bounded initial bins retained. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Witness

private theorem oneDateSlowPrice_ge_two {s : ℝ} (hs : 0 ≤ s) :
    2 ≤ oneDateSlowPrice s := by
  have hC := Real.exp_pos (Real.exp 1)
  have h := Real.log_le_log hC (show Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) + s by linarith)
  rw [Real.log_exp] at h
  have hLog := Real.log_le_log (Real.exp_pos 1) h
  rw [Real.log_exp] at hLog
  unfold oneDateSlowPrice
  linarith

private theorem log_sub_log_le_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne', sub_div, div_self ha.ne'] at *
  exact h

/-- The discounted ordinary cost is increasing even with the original
slow logarithmic divisor. -/
theorem oneDateOrdinaryCost_mono {s d : ℝ} (hs : 1 ≤ s) (hd : s ≤ d) :
    s / oneDateSlowPrice s ≤ d / oneDateSlowPrice d := by
  let k := Real.exp (Real.exp 1)
  let a := k + s
  let b := k + d
  have hk : 0 < k := Real.exp_pos _
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hlog : 1 ≤ Real.log a := by
    have h := Real.log_le_log hk (show k ≤ a by dsimp [a]; linarith)
    change Real.log (Real.exp (Real.exp 1)) ≤ _ at h
    rw [Real.log_exp] at h
    have hOne : (1 : ℝ) ≤ Real.exp 1 := by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    exact hOne.trans h
  have hlog₂ := Real.log_le_log ha hab
  have h1 := log_sub_log_le_ratio (lt_of_lt_of_le zero_lt_one hlog) hlog₂
  have h2 := log_sub_log_le_ratio ha hab
  have hDiff : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr hlog₂
  have h3 : (Real.log b - Real.log a)/Real.log a ≤ Real.log b - Real.log a :=
    div_le_self hDiff hlog
  have h4 : (b-a)/a ≤ (d-s)/s := by
    rw [show b-a = d-s by simp [a,b]]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hd) (by linarith) (by dsimp [a]; linarith)
  have hdiff : oneDateSlowPrice d - oneDateSlowPrice s ≤ (d-s)/s := by
    change (2 + Real.log (Real.log b)) - (2 + Real.log (Real.log a)) ≤ _
    linarith only [h1.trans (h3.trans (h2.trans h4))]
  have hprod := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ s by linarith)
  have hmul : s * ((d-s)/s) = d-s := by field_simp
  rw [hmul] at hprod
  have h2s := oneDateSlowPrice_ge_two (show 0 ≤ s by linarith)
  have h2d := oneDateSlowPrice_ge_two (show 0 ≤ d by linarith)
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ oneDateSlowPrice s - 1 by linarith)]

namespace OneDateOrdinaryGuard

/-- The lower charge from the unrestricted touched history, expressed on
the same ordinary size-and-count spectrum as the dyad partition. -/
def lowerCharge (G : OneDateOrdinaryGuard) (z : ℝ × ℝ) : ℝ :=
  let d := max 0 z.1
  min d (d ^ (3/5 : ℝ)) + if z ∈ G.good then 0 else d / oneDateSlowPrice d

theorem lowerCharge_nonneg (G : OneDateOrdinaryGuard) (z : ℝ × ℝ) :
    0 ≤ G.lowerCharge z := by
  have hd : 0 ≤ max (0:ℝ) z.1 := le_max_left _ _
  have h := oneDateSlowPrice_ge_two hd
  unfold lowerCharge
  split <;> positivity

theorem lowerCharge_measurable (G : OneDateOrdinaryGuard) :
    Measurable G.lowerCharge := by
  unfold lowerCharge
  refine Measurable.add (by fun_prop) ?_
  have hScale : Measurable (G.scale ∘ (Prod.fst : ℝ × ℝ → ℝ)) := by
    unfold OneDateOrdinaryGuard.scale
    fun_prop
  have hGood : MeasurableSet G.good :=
    (hScale measurableSet_Iic).union (measurable_snd measurableSet_Iic)
  exact Measurable.ite hGood measurable_const (by unfold oneDateSlowPrice; fun_prop)

/-- Every literal dyad is charged by the original lower form, up to
one uniform factor and the initial-bin allowance of one. -/
theorem componentCost_le_lowerCharge (G : OneDateOrdinaryGuard)
    {good first : Bool} {cap s : ℝ} {z : ℝ × ℝ}
    (hs : 1 ≤ s) (hfirst : first = true → s = 1) (hz₀ : 0 ≤ z.1)
    (hz : z ∈ G.event good first cap s) :
    oneDateComponentCost good s ≤ (1 + G.κ ^ (8/5 : ℝ)) * (1 + G.lowerCharge z) := by
  have hκ : 0 ≤ G.κ ^ (8/5 : ℝ) := Real.rpow_nonneg G.κ_pos.le _
  have hc : 1 ≤ 1 + G.κ ^ (8/5 : ℝ) := by linarith
  have hZ := G.lowerCharge_nonneg z
  have hbase : 1 ≤ (1 + G.κ ^ (8/5 : ℝ)) * (1 + G.lowerCharge z) :=
    (le_mul_of_one_le_right (by linarith) (by linarith)).trans' hc
  cases first with
  | true =>
    have hs1 := hfirst rfl
    cases good with
    | true => simpa [oneDateComponentCost, hs1] using hbase
    | false =>
      change s / oneDateSlowPrice s ≤ _
      have hslow := oneDateSlowPrice_ge_two (show 0 ≤ s by linarith)
      rw [hs1]
      exact (div_le_self (by norm_num) (by linarith [hs1 ▸ hslow])).trans hbase
  | false =>
    cases good with
    | false =>
      have hz' : z ∉ G.good ∧ z.1 ∈ Ico s (2*s) := hz
      have hD : 0 ≤ z.1 := by linarith [hz'.2.1]
      have hM := oneDateOrdinaryCost_mono hs hz'.2.1
      have hr : z.1 / oneDateSlowPrice z.1 ≤ G.lowerCharge z := by
        simp only [lowerCharge, max_eq_right hD, ite_eq_right hz'.1]
        exact le_add_of_nonneg_left (le_min hD (Real.rpow_nonneg hD _))
      change s / oneDateSlowPrice s ≤ _
      exact (hM.trans hr).trans ((le_add_of_nonneg_left zero_le_one : G.lowerCharge z ≤ 1 + G.lowerCharge z).trans
        (le_mul_of_one_le_left (by linarith) hc))
    | true =>
      have hz' : z ∈ G.good ∧ G.scale z.1 ∈ Ico s (2*s) := hz
      let d := max (0:ℝ) z.1
      have hd : 0 ≤ d := le_max_left _ _
      have hpow : z.1 ^ (3/5 : ℝ) ≤ d ^ (3/5 : ℝ) :=
        Real.rpow_le_rpow hz₀ (le_max_right _ _) (by norm_num)
      have hpowMin : d ^ (3/5 : ℝ) ≤ 1 + min d (d ^ (3/5 : ℝ)) := by
        by_cases h1 : 1 ≤ d
        · rw [min_eq_right (Real.rpow_le_self_of_one_le h1 (by norm_num : (3/5 : ℝ) ≤ 1))]
          linarith
        · have hle := Real.rpow_le_one hd (le_of_not_ge h1) (by norm_num : 0 ≤ (3/5 : ℝ))
          exact hle.trans (le_add_of_nonneg_right (le_min hd (Real.rpow_nonneg hd _)))
      change s ≤ _
      calc
        s ≤ G.scale z.1 := hz'.2.1
        _ ≤ G.κ ^ (8/5 : ℝ) * d ^ (3/5 : ℝ) := mul_le_mul_of_nonneg_left hpow hκ
        _ ≤ (1 + G.κ ^ (8/5 : ℝ)) * (1 + min d (d ^ (3/5 : ℝ))) :=
          mul_le_mul (by linarith) hpowMin (Real.rpow_nonneg hd _) (by linarith)
        _ = _ := by simp [lowerCharge, hz'.1, d]

open private dyadRead_identity dyadRead_eq_read from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

private theorem dyadMass_eq_stateLaw (G : OneDateOrdinaryGuard) (ρ : State H)
    (good first : Bool) (cap s : ℝ) :
    dyadMass ρ (G.dyad F good first cap s) =
      (stateLaw ρ (G.observable.spectral (faceFockSectors F))).real (G.event good first cap s) := by
  let S := G.observable.spectral (faceFockSectors F)
  let A := G.event good first cap s
  have hA := G.measurable_event good first cap s
  have hAdj : (S.P A).adjoint = S.P A := (S.symm A hA).star_eq
  apply Complex.ofReal_injective
  change (dyadMass ρ (S.P A) : ℂ) = ((stateLaw ρ S).real A : ℂ)
  rw [← dyadRead_identity, dyadRead_eq_read, hAdj, mul_one, ← S.inter A A hA hA,
    inter_self, readProjection ρ S hA]

private theorem size_nonnegative_ae (G : OneDateOrdinaryGuard) (ρ : State H) :
    ∀ᵐ z ∂stateLaw ρ (G.observable.spectral (faceFockSectors F)), 0 ≤ z.1 := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iio 0
  have hA : MeasurableSet A := measurable_fst measurableSet_Iio
  have hEmpty (i : WaveIndex) : G.observable.label i ⁻¹' A = ∅ := by
    ext k
    change (OneDateOrdinaryGuard.size k < 0) ↔ k ∈ (∅ : Set (Shell i.1))
    simp only [Set.mem_empty_iff_false, iff_false, not_lt]
    exact Finset.sum_nonneg fun j _ => norm_nonneg (k j)
  rw [ae_iff]
  change stateLaw ρ (G.observable.spectral (faceFockSectors F)) {z | ¬ 0 ≤ z.1} = 0
  simp only [not_le]
  change stateLaw ρ (G.observable.spectral (faceFockSectors F)) A = 0
  rw [stateLaw, Measure.sum_apply _ hA]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [G.observable.spectral_law, Measure.sum_apply _ hA]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  rw [Measure.map_apply (G.observable.label_measurable i) hA, hEmpty, measure_empty]

/-- The sum of the actual dyad charges consumes one whole lower-form
estimate on the original stock. The probabilities are the squared
norms of the original projected columns, including both initial bins.
The bound applies to every disjoint finite set of literal dyads. -/
theorem dyadCost_sum_le_wholeLowerCharge (G : OneDateOrdinaryGuard) (ρ : State H)
    {ι : Type} (J : Finset ι) (good first : ι → Bool) (cap scale : ι → ℝ)
    (hscale : ∀ i ∈ J, 1 ≤ scale i)
    (hfirst : ∀ i ∈ J, first i = true → scale i = 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Disjoint (G.event (good i) (first i) (cap i) (scale i))
        (G.event (good j) (first j) (cap j) (scale j)))
    {M : ℝ} (hM : 0 ≤ M)
    (hMean : (∫⁻ z, ENNReal.ofReal (G.lowerCharge z)
      ∂stateLaw ρ (G.observable.spectral (faceFockSectors F))) ≤ ENNReal.ofReal M) :
    (∑ i ∈ J, dyadMass ρ (G.dyad F (good i) (first i) (cap i) (scale i)) *
      oneDateComponentCost (good i) (scale i)) ≤
        (1 + G.κ ^ (8/5 : ℝ)) * (1 + M) := by
  let μ := stateLaw ρ (G.observable.spectral (faceFockSectors F))
  let A i := G.event (good i) (first i) (cap i) (scale i)
  let b i := oneDateComponentCost (good i) (scale i)
  let w := 1 + G.κ ^ (8/5 : ℝ)
  have hw : 0 ≤ w := add_nonneg zero_le_one (Real.rpow_nonneg G.κ_pos.le _)
  have hA (i : ι) : MeasurableSet (A i) := G.measurable_event ..
  have hb (i : ι) (hi : i ∈ J) : 0 ≤ b i := by
    have hs : 0 ≤ scale i := zero_le_one.trans (hscale i hi)
    have hSlow := oneDateSlowPrice_ge_two hs
    unfold b oneDateComponentCost
    split <;> positivity
  let charge (i : ι) : ℝ × ℝ → ℝ≥0∞ := (A i).indicator fun _ => ENNReal.ofReal (b i)
  have hMeas (i : ι) : Measurable (charge i) := measurable_const.indicator (hA i)
  have hPoint : ∀ᵐ z ∂μ, (∑ i ∈ J, charge i z) ≤ ENNReal.ofReal (w * (1 + G.lowerCharge z)) := by
    filter_upwards [G.size_nonnegative_ae F ρ] with z hz
    by_cases h : ∃ i ∈ J, z ∈ A i
    · obtain ⟨i, hi, hzi⟩ := h
      have hOther (j : ι) (hj : j ∈ J) (hji : j ≠ i) : charge j z = 0 :=
        indicator_of_notMem (fun hzj => Set.disjoint_left.mp (hsep j hj i hi hji) hzj hzi) _
      rw [Finset.sum_eq_single i hOther (fun hn => (hn hi).elim)]
      change (A i).indicator (fun _ => ENNReal.ofReal (b i)) z ≤ _
      rw [indicator_of_mem hzi]
      exact ENNReal.ofReal_le_ofReal (G.componentCost_le_lowerCharge (hscale i hi) (hfirst i hi) hz hzi)
    · have hZero (i : ι) (hi : i ∈ J) : charge i z = 0 :=
        indicator_of_notMem (fun hzi => h ⟨i, hi, hzi⟩) _
      rw [Finset.sum_eq_zero hZero]
      exact zero_le
  have hInt : (∫⁻ z, ENNReal.ofReal (w * (1 + G.lowerCharge z)) ∂μ) ≤
      ENNReal.ofReal (w * (1 + M)) := by
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (G.lowerCharge z)) :=
      ENNReal.measurable_ofReal.comp G.lowerCharge_measurable
    have hm' : Measurable (fun z : ℝ × ℝ => 1 + ENNReal.ofReal (G.lowerCharge z)) :=
      measurable_const.add hm
    simp_rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_add zero_le_one (G.lowerCharge_nonneg _),
      ENNReal.ofReal_one]
    rw [lintegral_const_mul _ hm',
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hMean 1) zero_le
  let p i := dyadMass ρ (G.dyad F (good i) (first i) (cap i) (scale i))
  change (∑ i ∈ J, p i * b i) ≤ w * (1 + M)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hw (by linarith))]
  have hSum : ENNReal.ofReal (∑ i ∈ J, p i * b i) =
      ∑ i ∈ J, ENNReal.ofReal (p i * b i) :=
    ENNReal.ofReal_sum_of_nonneg fun i hi =>
      mul_nonneg (show 0 ≤ p i from tsum_nonneg fun _ => sq_nonneg _) (hb i hi)
  rw [hSum]
  calc
    _ = ∑ i ∈ J, ∫⁻ z, charge i z ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi
      change ENNReal.ofReal (dyadMass ρ (G.dyad F (good i) (first i) (cap i) (scale i)) * b i) = _
      rw [dyadMass_eq_stateLaw, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal (measure_ne_top μ _), mul_comm]
      exact (lintegral_indicator_const (hA i) _).symm
    _ = ∫⁻ z, ∑ i ∈ J, charge i z ∂μ := (lintegral_finsetSum _ (fun i _ => hMeas i)).symm
    _ ≤ _ := (lintegral_mono_ae hPoint).trans hInt

/-- The lower-price form as a real spectrum of the original Fock space.
Its value on each shell reads the same ordinary size and exception test. -/
def lowerObservable (G : OneDateOrdinaryGuard) : ShellObservable ℝ where
  value n k := G.lowerCharge (G.observable.value n k)
  measurable n := G.lowerCharge_measurable.comp (G.observable.measurable n)
  perm n σ k := congrArg G.lowerCharge (G.observable.perm n σ k)

def lowerSpectrum (G : OneDateOrdinaryGuard) : Spectrum H :=
  G.lowerObservable.spectral (faceFockSectors F)

theorem stateLaw_lowerSpectrum (G : OneDateOrdinaryGuard) (ρ : State H) :
    stateLaw ρ (G.lowerSpectrum F) =
      (stateLaw ρ (G.observable.spectral (faceFockSectors F))).map G.lowerCharge := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply G.lowerCharge_measurable hs, stateLaw, stateLaw,
    Measure.sum_apply _ hs, Measure.sum_apply _ (G.lowerCharge_measurable hs)]
  apply tsum_congr
  intro j
  rw [lowerSpectrum, G.lowerObservable.spectral_law, G.observable.spectral_law,
    Measure.sum_apply _ hs, Measure.sum_apply _ (G.lowerCharge_measurable hs)]
  apply tsum_congr
  intro i
  rw [Measure.map_apply (G.lowerObservable.label_measurable i) hs,
    Measure.map_apply (G.observable.label_measurable i) (G.lowerCharge_measurable hs)]
  rfl

theorem lowerSpectrum_mean_eq (G : OneDateOrdinaryGuard) (ρ : State H) :
    ρ.mean (G.lowerSpectrum F) = ∫⁻ z, ENNReal.ofReal (G.lowerCharge z)
      ∂stateLaw ρ (G.observable.spectral (faceFockSectors F)) := by
  rw [trueMean, G.stateLaw_lowerSpectrum F ρ, lintegral_map ENNReal.measurable_ofReal G.lowerCharge_measurable]

/-- A form comparison from the registered physical energy to the ordinary
lower spectrum supplies the linear whole-mean price charged by the
reference-information bound. The dyads still use the uncompressed stock. -/
theorem dyadCost_sum_le_of_meanBound (G : OneDateOrdinaryGuard) (ρ : State H)
    {ι : Type} (J : Finset ι) (good first : ι → Bool) (cap scale : ι → ℝ)
    (hscale : ∀ i ∈ J, 1 ≤ scale i)
    (hfirst : ∀ i ∈ J, first i = true → scale i = 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Disjoint (G.event (good i) (first i) (cap i) (scale i))
        (G.event (good j) (first j) (cap j) (scale j)))
    {K m : ℝ} (hm : 1 ≤ m) (hMean : MeanBound ρ (G.lowerSpectrum F) (K * m)) :
    (∑ i ∈ J, dyadMass ρ (G.dyad F (good i) (first i) (cap i) (scale i)) *
      oneDateComponentCost (good i) (scale i)) ≤
        ((1 + G.κ ^ (8/5 : ℝ)) * (1 + K)) * m := by
  have h := G.dyadCost_sum_le_wholeLowerCharge F ρ J good first cap scale hscale hfirst hsep
    hMean.2 (by rw [← G.lowerSpectrum_mean_eq F ρ]; exact hMean.1)
  apply h.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity [Real.rpow_nonneg G.κ_pos.le (8/5 : ℝ)])

end OneDateOrdinaryGuard
end QG.Scalar.Laboratory
