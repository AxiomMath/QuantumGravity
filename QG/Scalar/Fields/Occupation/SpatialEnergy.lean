import QG.ScalarModel.BlackHoles.RegularEnergy
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Recognition.Energy

/-! The free form domain and its bound under rounded-energy commuting contractions. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

theorem freeTotal_div_mass (c : Constants) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 / c.mass = sumEnergy c k id := by
  have hmul : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [freeTotal_time, sumEnergy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change c.hbar * ‖k i‖ / c.mass = c.length * ‖k i‖
  rw [← hmul]
  field_simp [(mass_pos c).ne']

/-- The rounded-energy diagonal has nonnegative spectrum. -/
theorem roundedSpectrum_nonnegative (c : Constants) (S : Sectors H) :
    Spectrum.nonnegative ((roundedObservable c).spectral S) := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hz : S.wave n (0 : H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
  filter_upwards [(roundedObservable c).spectral_event S _ measurableSet_Iio n v, hz] with k hk hk0
  have h : 0 ≤ Guard.A c k := by
    change 0 ≤ ∑ i, rounded (frequency c (k i))
    exact Finset.sum_nonneg fun i _ =>
      rounded_nonneg (mul_nonneg (Real.sqrt_nonneg (c.G * c.hbar)) (norm_nonneg (k i)))
  rw [zero_apply, hk0]
  exact hk.trans (ite_eq_right (show (roundedObservable c).value n k ∉ Set.Iio 0 from not_lt.mpr h))

private def energyMoment (A : Spectrum H) (m : ℝ) (v : H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (e / m) ∂A.law v

private theorem energyMoment_lt_top (A : Spectrum H) (hA : A.nonnegative)
    {m : ℝ} (hm : 0 < m) (v : H.E) : energyMoment A m v < ⊤ ↔ v ∈ A.root.domain := by
  have hmeas : Measurable fun e : ℝ => e / m := measurable_id.div_const m
  have hnonneg : ∀ᵐ e ∂A.law v, 0 ≤ e / m :=
    (positiveAE hA v).mono fun _ h => div_nonneg h hm.le
  rw [rootDom hA, energyMoment, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnonneg]
  exact ⟨fun h => by simpa only [div_mul_cancel₀ _ hm.ne'] using h.mul_const m,
    fun h => h.div_const m⟩

private theorem energyMoment_of_mem (A : Spectrum H) (hA : A.nonnegative)
    {m : ℝ} (hm : 0 < m) {v : H.E} (hv : v ∈ A.root.domain) :
    energyMoment A m v = ENNReal.ofReal (rawMean A v / m) := by
  rw [energyMoment, ← ofReal_integral_eq_lintegral_ofReal ((rootDom hA v).mp hv |>.div_const m)
    ((positiveAE hA v).mono fun _ h => div_nonneg h hm.le), integral_div]
  rfl

private def shellMoment (S : Sectors H) (v : H.E) (f : ∀ n, Shell n → ℝ) : ℝ≥0∞ :=
  ∑' i : WaveIndex, ∫⁻ k, ENNReal.ofReal (f i.1 k) ∂weight (waveMeasure i) (S.coordinate i v)

private theorem spectral_shellMoment {X : Type} [MeasurableSpace X] (a : ShellObservable X)
    (S : Sectors H) (v : H.E) {f : X → ℝ} (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂(a.spectral S).law v) =
      shellMoment S v (fun n k => f (a.value n k)) := by
  rw [a.spectral_law, lintegral_sum_measure, shellMoment]
  apply tsum_congr
  intro i
  exact lintegral_map hf.ennreal_ofReal (a.label_measurable i)

private theorem shellMoment_mono (S : Sectors H) (v : H.E) {f g : ∀ n, Shell n → ℝ}
    (h : ∀ n k, f n k ≤ g n k) : shellMoment S v f ≤ shellMoment S v g :=
  ENNReal.tsum_le_tsum fun i => lintegral_mono fun k => ENNReal.ofReal_le_ofReal (h i.1 k)

private theorem shellMoment_mul (S : Sectors H) (v : H.E) {f : ∀ n, Shell n → ℝ}
    (hf : ∀ n, Measurable (f n)) {a : ℝ} (ha : 0 ≤ a) :
    shellMoment S v (fun n k => a * f n k) = ENNReal.ofReal a * shellMoment S v f := by
  unfold shellMoment
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  simp_rw [ENNReal.ofReal_mul ha]
  exact lintegral_const_mul _ (hf i.1).ennreal_ofReal

private theorem rounded_moment (c : Constants) (S : Sectors H) (v : H.E) :
    energyMoment ((roundedObservable c).spectral S) 1 v = shellMoment S v (fun _ k => Guard.A c k) := by
  simpa only [energyMoment, roundedObservable, div_one, id_eq] using
    spectral_shellMoment (roundedObservable c) S v measurable_id

private theorem freeEnergy_lintegral (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : x.H.E) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ e, ENNReal.ofReal (f (e / c.mass)) ∂x.F.energy.law v) =
      shellMoment S v (fun _ k => f (sumEnergy c k id)) := by
  rw [hF]
  change (∫⁻ e, ENNReal.ofReal (f (e / c.mass))
    ∂(((ShellObservable.charge c.hbar).spectral S).law v).map Prod.fst) = _
  have hm : Measurable (fun e : ℝ => ENNReal.ofReal (f (e / c.mass))) :=
    (hf.comp (measurable_id.div_const c.mass)).ennreal_ofReal
  rw [lintegral_map hm measurable_fst]
  refine (spectral_shellMoment (ShellObservable.charge c.hbar) S v
    (hf.comp (measurable_fst.div_const c.mass))).trans ?_
  congr 1
  funext n k
  exact congrArg f (freeTotal_div_mass c k)

private theorem free_moment (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    energyMoment x.F.energy c.mass v = shellMoment S v (fun _ k => sumEnergy c k id) :=
  freeEnergy_lintegral S hF v measurable_id

private theorem rounding_constants : (65 / 64 : ℝ) ^ 16 * (64 / 65 : ℝ) ^ 16 = 1 := by
  rw [← mul_pow]
  norm_num

private theorem energyMoment_bounds (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    let A : Spectrum x.H := (roundedObservable c).spectral S
    energyMoment A 1 v ≤ energyMoment x.F.energy c.mass v ∧
      energyMoment x.F.energy c.mass v ≤ ENNReal.ofReal ((65 / 64 : ℝ) ^ 16) * energyMoment A 1 v := by
  dsimp only
  rw [rounded_moment, free_moment S hF]
  refine ⟨shellMoment_mono S v (fun _ k => (guardA_bounds c k).2.1), ?_⟩
  rw [← shellMoment_mul S v (measurable_guardA c) (by positivity)]
  apply shellMoment_mono
  intro n k
  calc
    sumEnergy c k id = (65 / 64 : ℝ) ^ 16 * ((64 / 65 : ℝ) ^ 16 * sumEnergy c k id) := by
      rw [← mul_assoc, rounding_constants, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (guardA_bounds c k).1 (by positivity)

private theorem freeSpectrum_nonnegative (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    x.F.energy.nonnegative := by
  rw [hF]
  exact (freeOrbit (S.fock c.hbar) c.quantum).positive

/-- The free and rounded energies have the same quadratic-form domain. -/
theorem rounded_root_domain (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    x.F.energy.root.domain = (Spectrum.root ((roundedObservable c).spectral S)).domain := by
  ext v
  rw [← energyMoment_lt_top _ (freeSpectrum_nonnegative S hF) (mass_pos c),
    ← energyMoment_lt_top _ (roundedSpectrum_nonnegative c S) one_pos]
  have hb := energyMoment_bounds S hF v
  exact ⟨fun hv => hb.1.trans_lt hv,
    fun hv => hb.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)⟩

/-- On the common form domain the raw rounded mean lies between the
    two prescribed multiples of the mass-normalized free energy. -/
theorem rounded_freePrice_bounds (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {v : x.H.E} (hv : v ∈ x.F.energy.root.domain) :
    (64 / 65 : ℝ) ^ 16 * freePrice x v ≤ rawMean ((roundedObservable c).spectral S) v ∧
      rawMean ((roundedObservable c).spectral S) v ≤ freePrice x v := by
  let A : Spectrum x.H := (roundedObservable c).spectral S
  have hA := roundedSpectrum_nonnegative c S
  have hf := freeSpectrum_nonnegative S hF
  have hvA : v ∈ A.root.domain := (rounded_root_domain S hF) ▸ hv
  have hnonneg : 0 ≤ rawMean A v := integral_nonneg_of_ae (positiveAE hA v)
  have hFnonneg : 0 ≤ freePrice x v :=
    div_nonneg (integral_nonneg_of_ae (positiveAE hf v)) (mass_pos c).le
  have hb := energyMoment_bounds S hF v
  change energyMoment A 1 v ≤ energyMoment x.F.energy c.mass v ∧
    energyMoment x.F.energy c.mass v ≤ ENNReal.ofReal ((65 / 64 : ℝ) ^ 16) * energyMoment A 1 v at hb
  rw [energyMoment_of_mem A hA one_pos hvA, energyMoment_of_mem _ hf (mass_pos c) hv,
    div_one, ← ENNReal.ofReal_mul (by positivity)] at hb
  have hupper : freePrice x v ≤ (65 / 64 : ℝ) ^ 16 * rawMean A v :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hnonneg)).mp hb.2
  refine ⟨?_, (ENNReal.ofReal_le_ofReal_iff hFnonneg).mp hb.1⟩
  calc
    _ ≤ (64 / 65 : ℝ) ^ 16 * ((65 / 64 : ℝ) ^ 16 * rawMean A v) := by
      exact mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm ((64 / 65 : ℝ) ^ 16), rounding_constants, one_mul]

private theorem spectral_law_le_of_commuting_contraction (A : Spectrum H)
    (G : Op H) (hG : ‖G‖ ≤ 1) (hc : ∀ B, MeasurableSet B → Commute G (A.P B))
    (v : H.E) : A.law (G v) ≤ A.law v := by
  let := A.finite (G v)
  let := A.finite v
  refine Measure.le_iff.mpr fun B hB => (ENNReal.toReal_le_toReal
    (measure_ne_top (A.law (G v)) B) (measure_ne_top (A.law v) B)).mp ?_
  change (A.law (G v)).real B ≤ (A.law v).real B
  rw [A.mass _ _ hB, A.mass _ _ hB]
  have he : A.P B (G v) = G (A.P B v) := DFunLike.congr_fun (hc B hB).eq.symm v
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using G.le_of_opNorm_le hG (A.P B v)) 2

/-- A contraction commuting with the rounded spectral projections preserves
    the free form domain with a uniform bound on the free energy. -/
theorem commuting_contraction_freePrice (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (G : Op x.H) (hG : ‖G‖ ≤ 1)
    (hc : ∀ B, MeasurableSet B → Commute G (((roundedObservable c).spectral S).P B))
    {v : x.H.E} (hv : v ∈ x.F.energy.root.domain) :
    G v ∈ x.F.energy.root.domain ∧ freePrice x (G v) ≤ (65 / 64 : ℝ) ^ 16 * freePrice x v := by
  let A : Spectrum x.H := (roundedObservable c).spectral S
  have hA := roundedSpectrum_nonnegative c S
  have hdom := rounded_root_domain S hF
  have hvA : v ∈ A.root.domain := hdom ▸ hv
  have hl := spectral_law_le_of_commuting_contraction A G hG hc v
  have hi := (rootDom hA v).mp hvA
  have hyA := (rootDom hA (G v)).mpr (hi.mono_measure hl)
  have hy : G v ∈ x.F.energy.root.domain := hdom.symm ▸ hyA
  have hraw : rawMean A (G v) ≤ rawMean A v := integral_mono_measure hl (positiveAE hA v) hi
  refine ⟨hy, ?_⟩
  calc
    freePrice x (G v) = (65 / 64 : ℝ) ^ 16 * ((64 / 65 : ℝ) ^ 16 * freePrice x (G v)) := by
      rw [← mul_assoc, rounding_constants, one_mul]
    _ ≤ (65 / 64 : ℝ) ^ 16 * rawMean A (G v) :=
      mul_le_mul_of_nonneg_left (rounded_freePrice_bounds S hF hy).1 (by positivity)
    _ ≤ (65 / 64 : ℝ) ^ 16 * rawMean A v := mul_le_mul_of_nonneg_left hraw (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (rounded_freePrice_bounds S hF hv).2 (by positivity)

/-- The actual nonnegative difference of the free and rounded shell energies. -/
def roundingGapObservable (c : Constants) : ShellObservable ℝ where
  value _ k := sumEnergy c k id - Guard.A c k
  measurable n := (show Measurable (fun k : Shell n => sumEnergy c k id) by
    unfold sumEnergy frequency
    fun_prop).sub (measurable_guardA c n)
  perm n σ k := congrArg₂ (· - ·) (Equiv.sum_comp σ fun i => frequency c (k i))
    ((roundedObservable c).perm n σ k)

theorem roundingGap_nonnegative (c : Constants) (S : Sectors H) :
    Spectrum.nonnegative ((roundingGapObservable c).spectral S) := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hz : S.wave n (0 : H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) v
  filter_upwards [(roundingGapObservable c).spectral_event S _ measurableSet_Iio n v,
    hz] with k hk hk0
  rw [zero_apply, hk0]
  exact hk.trans (ite_eq_right (not_lt.mpr (guard_rounding_gap c k).1))

private theorem shellMoment_add (S : Sectors H) (v : H.E) {f g : ∀ n, Shell n → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hf₀ : ∀ n k, 0 ≤ f n k) (hg₀ : ∀ n k, 0 ≤ g n k) :
    shellMoment S v (fun n k => f n k + g n k) = shellMoment S v f + shellMoment S v g := by
  unfold shellMoment
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  simp_rw [ENNReal.ofReal_add (hf₀ i.1 _) (hg₀ i.1 _)]
  exact lintegral_add_left (hf i.1).ennreal_ofReal _

private theorem roundingGap_moment (S : Sectors H) (v : H.E) :
    energyMoment ((roundingGapObservable c).spectral S) 1 v =
      shellMoment S v (roundingGapObservable c).value := by
  simpa only [energyMoment, div_one, id_eq] using
    spectral_shellMoment (roundingGapObservable c) S v measurable_id

/-- On the free form domain, the diagonal gap's mean is the difference
of the mass-normalized free mean and the rounded mean. -/
theorem roundingGap_mean (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {v : x.H.E} (hv : v ∈ x.F.energy.root.domain) :
    v ∈ (Spectrum.root ((roundingGapObservable c).spectral S)).domain ∧
      rawMean ((roundingGapObservable c).spectral S) v =
        freePrice x v - rawMean ((roundedObservable c).spectral S) v := by
  let A : Spectrum x.H := (roundedObservable c).spectral S
  let E : Spectrum x.H := (roundingGapObservable c).spectral S
  have h := shellMoment_add S v (f := (roundedObservable c).value)
    (g := (roundingGapObservable c).value) (roundedObservable c).measurable
    (fun n k => by
      change 0 ≤ ∑ i : Fin n, rounded (frequency c (k i))
      exact Finset.sum_nonneg fun i _ => rounded_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i))))
    (fun _ k => (guard_rounding_gap c k).1)
  have eqm : energyMoment x.F.energy c.mass v = energyMoment A 1 v + energyMoment E 1 v := by
    rw [free_moment S hF, rounded_moment, roundingGap_moment]
    change _ = shellMoment S v (roundedObservable c).value + _
    rw [← h]
    congr 1
    funext n k
    change _ = Guard.A c k + (sumEnergy c k id - Guard.A c k)
    ring
  have hf := (energyMoment_lt_top _ (freeSpectrum_nonnegative S hF) (mass_pos c) v).mpr hv
  have he : v ∈ E.root.domain := (energyMoment_lt_top E (roundingGap_nonnegative c S) one_pos v).mp
    ((le_add_of_nonneg_left bot_le).trans_lt (eqm ▸ hf))
  have ha : v ∈ A.root.domain := (rounded_root_domain S hF) ▸ hv
  refine ⟨he, ?_⟩
  rw [energyMoment_of_mem _ (freeSpectrum_nonnegative S hF) (mass_pos c) hv,
    energyMoment_of_mem A (roundedSpectrum_nonnegative c S) one_pos ha,
    energyMoment_of_mem E (roundingGap_nonnegative c S) one_pos he, div_one, div_one] at eqm
  have ha₀ : 0 ≤ rawMean A v := integral_nonneg_of_ae (positiveAE (roundedSpectrum_nonnegative c S) v)
  have he₀ : 0 ≤ rawMean E v := integral_nonneg_of_ae (positiveAE (roundingGap_nonnegative c S) v)
  rw [← ENNReal.ofReal_add ha₀ he₀] at eqm
  have hfree : 0 ≤ freePrice x v :=
    div_nonneg (integral_nonneg_of_ae (positiveAE (freeSpectrum_nonnegative S hF) v)) (mass_pos c).le
  have heq := congrArg ENNReal.toReal eqm
  change (ENNReal.ofReal (freePrice x v)).toReal =
    (ENNReal.ofReal (rawMean A v + rawMean E v)).toReal at heq
  rw [ENNReal.toReal_ofReal hfree, ENNReal.toReal_ofReal (add_nonneg ha₀ he₀)] at heq
  change rawMean E v = freePrice x v - rawMean A v
  linarith only [heq]

private theorem weighted_support (S : Sectors H) (v : H.E) (i : WaveIndex)
    {p : Shell i.1 → Prop} (h : ∀ᵐ k ∂volume, ¬ p k → S.wave i.1 v k = 0) :
    ∀ᵐ k ∂weight (waveMeasure i) (S.coordinate i v), p k := by
  rw [Recognition.weight, ae_withDensity_iff' (sqInt (Lp.memLp _)).aemeasurable.ennreal_ofReal]
  filter_upwards [h, S.coordinate_ae i v] with k hp hcoord hw
  by_contra hnot
  have hz : S.coordinate i v k = 0 := hcoord.trans (congrFun (hp hnot) i.2)
  simp [hz] at hw

/-- The free law is supported where the mass-normalized free shell label is,
provided the wave vanishes outside that measurable range. -/
theorem freeEnergy_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (v : x.H.E)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hv : ∀ n, ∀ᵐ k ∂volume, sumEnergy c k id ∉ B → S.wave n v k = 0) :
    ∀ᵐ e ∂x.F.energy.law v, e / c.mass ∈ B := by
  rw [hF]
  change ∀ᵐ e ∂(((ShellObservable.charge c.hbar).spectral S).law v).map Prod.fst, e / c.mass ∈ B
  have hme : MeasurableSet {e : ℝ | e / c.mass ∈ B} := (measurable_id.div_const c.mass) hB
  rw [ae_map_iff measurable_fst.aemeasurable hme,
    (ShellObservable.charge c.hbar).spectral_law, Measure.ae_sum_iff]
  intro i
  have hme' : MeasurableSet {p : Four | p.1 / c.mass ∈ B} := (measurable_fst.div_const c.mass) hB
  rw [ae_map_iff ((ShellObservable.charge c.hbar).label_measurable i).aemeasurable hme']
  apply (weighted_support S v i (hv i.1)).mono
  intro k hk
  change (freeTotal c.hbar k).1 / c.mass ∈ B
  rwa [freeTotal_div_mass]

/-- On the retained support, the rounding form is small relative to
the normalized free-energy moment of order 127/128. -/
theorem roundingGap_power_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : x.H.E) {base : ℝ} (hb : 0 < base)
    (hv : ∀ n, ∀ᵐ k ∂volume, ¬ (base ≤ Guard.A c k ∧
      1 + Guard.B c k ≤ Guard.A c k ^ (3/4 : ℝ)) → S.wave n v k = 0) :
    (∫⁻ e, ENNReal.ofReal e ∂((roundingGapObservable c).spectral S).law v) ≤
      ENNReal.ofReal (2 * base ^ (-1 / 128 : ℝ)) *
        ∫⁻ e, ENNReal.ofReal ((e / c.mass) ^ (127 / 128 : ℝ)) ∂x.F.energy.law v := by
  rw [show (∫⁻ e, ENNReal.ofReal e ∂((roundingGapObservable c).spectral S).law v) =
    energyMoment ((roundingGapObservable c).spectral S) 1 v by simp [energyMoment],
    roundingGap_moment, freeEnergy_lintegral S hF v (f := fun e => e ^ (127 / 128 : ℝ))
      (measurable_id.pow_const (127 / 128 : ℝ)),
    ← shellMoment_mul S v (fun n => ((show Measurable (fun k : Shell n => sumEnergy c k id) by
      unfold sumEnergy frequency; fun_prop).pow_const _)) (by positivity)]
  unfold shellMoment
  apply ENNReal.tsum_le_tsum
  intro i
  apply lintegral_mono_ae
  refine (weighted_support S v i (hv i.1)).mono fun k hk => ENNReal.ofReal_le_ofReal ?_
  have ha : 0 < Guard.A c k := hb.trans_le hk.1
  calc
    _ ≤ 2 * Guard.A c k ^ (63 / 64 : ℝ) := guard_rounding_gap_of_ratio c hk.2
    _ = 2 * (Guard.A c k ^ (-1 / 128 : ℝ) * Guard.A c k ^ (127 / 128 : ℝ)) := by
      rw [← Real.rpow_add ha]
      norm_num
    _ ≤ (2 * base ^ (-1 / 128 : ℝ)) * sumEnergy c k id ^ (127 / 128 : ℝ) := by
      rw [← mul_assoc]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb hk.1 (by norm_num : (-1 / 128 : ℝ) ≤ 0)) (by norm_num)
      · exact Real.rpow_le_rpow ha.le (guardA_bounds c k).2.1
          (by norm_num : (0 : ℝ) ≤ 127 / 128)
      · exact Real.rpow_nonneg ha.le _
      · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hb.le _)


end QG.Scalar.Fields
