import QG.Scalar.BlackHoles.Microscopic.Partners.Walk
import QG.Boson.Actions
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Geometry.Constraints.Sphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Positive-frequency modes of the stationary contact on the canonical Fock carrier. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null

variable {s : IdleLaw.Setting} (d : Mesh s)

private def width : ℝ := 2 * Real.pi / period d

private theorem eps_pos : 0 < d.ε := d.allowed.2.2.2.2.2.1.1

private theorem eps_lt : d.ε < 1 / 4 := d.allowed.2.2.2.2.2.1.2

private theorem spacing_mul_period (hs : 0 < spacing s) :
    spacing s * period d = 2 * Real.pi * (1 + d.ε) := by
  have hb : s.2.1 * length₂ s ≠ 0 := by
    intro h
    have hz : spacing s = 0 := by simp [spacing, h]
    linarith
  unfold spacing period
  rw [show (1 + d.ε) * s.2.1 * length₂ s = (1 + d.ε) * (s.2.1 * length₂ s) by ring]
  let b := s.2.1 * length₂ s
  change 2 * Real.pi / b * ((1 + d.ε) * b) = _
  rw [← mul_assoc, mul_comm (2 * Real.pi / b), mul_assoc,
    div_mul_cancel₀ _ hb, mul_comm (1 + d.ε)]

private theorem period_pos (hs : 0 < spacing s) : 0 < period d := by
  have h : 0 < spacing s * period d := by
    rw [spacing_mul_period d hs]
    have := eps_pos d
    positivity
  exact pos_of_mul_pos_right h hs.le

private theorem width_pos (hs : 0 < spacing s) : 0 < width d :=
  div_pos (by positivity) (period_pos d hs)

private theorem width_mul_period (hs : 0 < spacing s) : width d * period d = 2 * Real.pi := by
  exact div_mul_cancel₀ _ (period_pos d hs).ne'

private theorem width_mul_eps (hs : 0 < spacing s) :
    width d * (1 + d.ε) = spacing s := by
  apply mul_right_cancel₀ (period_pos d hs).ne'
  rw [spacing_mul_period d hs, mul_right_comm, width_mul_period d hs]

private theorem profile_zero (u : ℝ) (hu : u ∉ Ioo (-(1 + d.ε) / 2) ((1 + d.ε) / 2)) :
    d.port u = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hu (d.profile.2.2.1 h))

private theorem port_support (j : ℕ) (n : ℤ) :
    tsupport (port d j n) ⊆
      (fun h => (h - IdleLaw.mass s j) / width d) ⁻¹' tsupport d.port := by
  apply closure_minimal _ (isClosed_closure.preimage (by fun_prop))
  intro h hh
  apply Set.mem_preimage.mpr
  apply subset_tsupport
  intro hz
  apply hh
  change ((d.port ((h - IdleLaw.mass s j) / width d) : ℂ) / Real.sqrt (width d)) * _ = 0
  simp [hz]

private theorem port_in_cell (hs : 0 < spacing s) (j : ℕ) (n : ℤ) {h : ℝ}
    (hh : h ∈ tsupport (port d j n)) :
    h ∈ Ioo (IdleLaw.mass s j - spacing s / 2) (IdleLaw.mass s j + spacing s / 2) := by
  have hu := d.profile.2.2.1 (port_support d j n hh)
  change -(1 + d.ε) / 2 < (h - IdleLaw.mass s j) / width d ∧
    (h - IdleLaw.mass s j) / width d < (1 + d.ε) / 2 at hu
  have hl := (lt_div_iff₀ (width_pos d hs)).mp hu.1
  have hr := (div_lt_iff₀ (width_pos d hs)).mp hu.2
  rw [show -(1 + d.ε) / 2 * width d = -(width d * (1 + d.ε)) / 2 by ring,
    width_mul_eps d hs] at hl
  rw [show (1 + d.ε) / 2 * width d = (width d * (1 + d.ε)) / 2 by ring,
    width_mul_eps d hs] at hr
  exact ⟨by linarith, by linarith⟩

/-- A positive grid index yields a smooth compactly supported positive-frequency wave. -/
theorem visitPort_positiveBand (hs : 0 < spacing s) {j : ℕ} (hj : 0 < j) (n : ℤ) :
    positiveBand (port d j n) := by
  refine ⟨fun m => ?_, ?_, fun h hh => ?_⟩
  · have hrad : ContDiff ℝ m (fun h : ℝ => (h - IdleLaw.mass s j) / width d) := by fun_prop
    have hshape := Complex.ofRealCLM.contDiff.comp ((d.profile.1 m).comp hrad)
    have hr : ContDiff ℝ m (fun h : ℝ => -(n : ℝ) * period d * (h - IdleLaw.mass s j)) := by fun_prop
    have hphase : ContDiff ℝ m (fun h => cis (-(n : ℝ) * period d * (h - IdleLaw.mass s j))) :=
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp hr)).cexp
    exact (hshape.div_const _).mul hphase
  · apply (isCompact_Icc (a := IdleLaw.mass s j - spacing s / 2)
      (b := IdleLaw.mass s j + spacing s / 2)).of_isClosed_subset isClosed_closure
    exact fun h hh => Ioo_subset_Icc_self (port_in_cell d hs j n hh)
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hm : spacing s ≤ IdleLaw.mass s j := by simpa [IdleLaw.mass] using mul_le_mul_of_nonneg_right hj' hs.le
    have hh' := (port_in_cell d hs j n hh).1
    change 0 < h
    linarith

private theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_conj' (a : ℝ) : conj (cis a) = cis (-a) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

private theorem cis_two_pi_int (n : ℤ) : cis (2 * Real.pi * n) = 1 := by
  rw [cis, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

private def character (a : ℤ) (t : ℝ) : ℂ := cis (2 * Real.pi * a * t)

private theorem character_sub_one (a : ℤ) (t : ℝ) : character a (t - 1) = character a t := by
  unfold character
  rw [mul_sub, mul_one, sub_eq_add_neg, cis_add', ← mul_neg, ← Int.cast_neg,
    cis_two_pi_int, mul_one]

private theorem character_integral (a : ℤ) :
    (∫ t in (0 : ℝ)..1, character a t) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [character, cis]
  · have hc : Complex.I * (2 * Real.pi * a : ℝ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr ha)))
    rw [ite_eq_right ha]
    calc
      _ = ∫ t in (0 : ℝ)..1, Complex.exp ((Complex.I * (2 * Real.pi * a : ℝ)) * t) := by
        congr 1
        funext t
        simp [character, cis, mul_assoc]
      _ = _ := by
        rw [integral_exp_mul_complex hc]
        simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        change (cis (2 * Real.pi * a) - 1) / _ = 0
        rw [cis_two_pi_int, sub_self, zero_div]

private def weightedCharacter (a : ℤ) (t : ℝ) : ℂ :=
  (d.port t ^ 2 : ℝ) * character a t

private theorem weightedCharacter_continuous (a : ℤ) : Continuous (weightedCharacter d a) := by
  have hd := (d.profile.1 0).continuous
  unfold weightedCharacter character cis
  fun_prop

private theorem weightedCharacter_periodized (a : ℤ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    weightedCharacter d a t + weightedCharacter d a (t - 1) = character a t := by
  have hsum := d.profile.2.2.2 t
  have hε := eps_lt d
  have hz (k : ℤ) (hk : k ∉ ({0, -1} : Finset ℤ)) : d.port (t + k) ^ 2 = 0 := by
    have hk₀ : k ≠ 0 := by intro he; apply hk; simp [he]
    have hk₁ : k ≠ -1 := by intro he; apply hk; simp [he]
    have ht₀ := ht.1
    have ht₁ := ht.2
    have hout : t + (k : ℝ) ∉ Ioo (-(1 + d.ε) / 2) ((1 + d.ε) / 2) := by
      intro h
      rcases (show k ≤ -2 ∨ 1 ≤ k by omega) with hk | hk
      · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk
        linarith [h.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [h.2]
    rw [profile_zero d _ hout, zero_pow (by decide)]
  have h := (hsum.tsum_eq.symm.trans (tsum_eq_sum hz))
  norm_num [Finset.sum_insert] at h
  rw [← sub_eq_add_neg] at h
  unfold weightedCharacter
  rw [character_sub_one, ← add_mul, ← Complex.ofReal_add, ← h, Complex.ofReal_one, one_mul]

private theorem weightedCharacter_integral (a : ℤ) :
    (∫ t, weightedCharacter d a t) = if a = 0 then 1 else 0 := by
  have hε := eps_lt d
  have hz (t : ℝ) (ht : t ∉ Ioc (-1 : ℝ) 1) : weightedCharacter d a t = 0 := by
    have hsub : Ioo (-(1 + d.ε) / 2) ((1 + d.ε) / 2) ⊆ Ioc (-1 : ℝ) 1 :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp [weightedCharacter, profile_zero d t (fun h => ht (hsub h))]
  calc
    (∫ t, weightedCharacter d a t) = ∫ t in Ioc (-1 : ℝ) 1, weightedCharacter d a t := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact .of_forall fun t => by by_cases ht : t ∈ Ioc (-1 : ℝ) 1 <;> simp [ht, hz]
    _ = (∫ t in (-1 : ℝ)..0, weightedCharacter d a t) +
        ∫ t in (0 : ℝ)..1, weightedCharacter d a t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((weightedCharacter_continuous d a).intervalIntegrable (μ := volume) (-1) 0)
        ((weightedCharacter_continuous d a).intervalIntegrable (μ := volume) 0 1)
      rw [hadd, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ = ∫ t in (0 : ℝ)..1, character a t := by
      have hmove : (∫ t in (-1 : ℝ)..0, weightedCharacter d a t) =
          ∫ t in (0 : ℝ)..1, weightedCharacter d a (t - 1) := by
        simp [sub_eq_add_neg, intervalIntegral.integral_comp_add_right]
      have hcont : Continuous (fun t : ℝ => weightedCharacter d a (t - 1)) :=
        (weightedCharacter_continuous d a).comp (by fun_prop)
      rw [hmove, ← intervalIntegral.integral_add (hcont.intervalIntegrable (μ := volume) 0 1)
        ((weightedCharacter_continuous d a).intervalIntegrable (μ := volume) 0 1)]
      simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        (add_comm _ _).trans (weightedCharacter_periodized d a ht)
    _ = _ := character_integral a

private theorem profile_pair (hs : 0 < spacing s) (j : ℕ) (m n : ℤ) (h : ℝ) :
    conj (port d j m h) * port d j n h =
      (width d : ℂ)⁻¹ * weightedCharacter d (m - n) ((h - IdleLaw.mass s j) / width d) := by
  let x := h - IdleLaw.mass s j
  let f := d.port (x / width d)
  let w := Real.sqrt (width d)
  change conj ((f : ℂ) / w * cis (-(m : ℝ) * period d * x)) *
    ((f : ℂ) / w * cis (-(n : ℝ) * period d * x)) = _
  have hw₂ : (w : ℂ) ^ 2 = (width d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (width_pos d hs).le]
  have hp : cis (-(-(m : ℝ) * period d * x)) * cis (-(n : ℝ) * period d * x) =
      character (m - n) (x / width d) := by
    rw [← cis_add']
    unfold character
    congr 1
    push_cast
    rw [← width_mul_period d hs]
    field_simp [(width_pos d hs).ne']; ring
  simp only [map_mul, map_div₀, Complex.conj_ofReal, cis_conj']
  rw [show (f : ℂ) / w * cis (-(-(m : ℝ) * period d * x)) *
      ((f : ℂ) / w * cis (-(n : ℝ) * period d * x)) =
      ((f : ℂ) / w)^2 * (cis (-(-(m : ℝ) * period d * x)) * cis (-(n : ℝ) * period d * x))
      by ring, hp, div_pow, hw₂]
  simp only [weightedCharacter, ← Complex.ofReal_pow, f, x]
  ring

/-- The radial Gram on a positive bin is the exact integer Kronecker delta. -/
theorem visitPort_same_bin (hs : 0 < spacing s) {j : ℕ} (hj : 0 < j) (m n : ℤ) :
    waveGram (port d j m) (port d j n) = if m = n then 1 else 0 := by
  have hpos := visitPort_positiveBand d hs hj m
  have hz (h : ℝ) (hh : h ∉ Ioi (0 : ℝ)) : port d j m h = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => hh (hpos.2.2 he))
  unfold waveGram
  rw [← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ h, conj (port d j m h) * port d j n h := by
      apply integral_congr_ae
      exact .of_forall fun h => by by_cases hh : h ∈ Ioi (0 : ℝ) <;> simp [hh, hz]
    _ = (width d : ℂ)⁻¹ * (∫ h, weightedCharacter d (m - n) ((h - IdleLaw.mass s j) / width d)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall (profile_pair d hs j m n))
    _ = _ := by
      simp_rw [sub_eq_add_neg _ (IdleLaw.mass s j)]
      rw [integral_add_right_eq_self (fun h : ℝ => weightedCharacter d (m - n) (h / width d)),
        Measure.integral_comp_div, abs_of_pos (width_pos d hs), weightedCharacter_integral]
      change (width d : ℂ)⁻¹ * ((width d : ℂ) * (if m - n = 0 then 1 else 0)) = _
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (width_pos d hs).ne'),
        one_mul]
      simp only [sub_eq_zero]

private theorem center_of_port_support (hs : 0 < spacing s) {j : ℕ} {n : ℤ} {h : ℝ}
    (hh : h ∈ tsupport (port d j n)) :
    IdleLaw.center s h = IdleLaw.mass s j := by
  have hc := port_in_cell d hs j n hh
  have hj : h / spacing s + 1/2 ∈ Ico (j : ℝ) (j + 1 : ℝ) := by
    constructor
    · have h₁ : ((j : ℝ) - 1/2) < h / spacing s := (lt_div_iff₀ hs).mpr (by
        simpa only [sub_mul, one_div, inv_mul_eq_div, IdleLaw.mass] using hc.1)
      linarith
    · have h₁ : h / spacing s < (j : ℝ) + 1/2 := (div_lt_iff₀ hs).mpr (by
        simpa only [add_mul, one_div, inv_mul_eq_div, IdleLaw.mass] using hc.2)
      linarith
  rw [IdleLaw.center, Nat.floor_eq_on_Ico j _ hj]

/-- Distinct grid cells have disjoint positive-frequency supports. -/
theorem visitPort_disjoint (hs : 0 < spacing s) {j k : ℕ} (hj : j ≠ k) (m n : ℤ) :
    Disjoint (tsupport (port d j m)) (tsupport (port d k n)) := by
  rw [Set.disjoint_left]
  intro h hm hn
  have he := (center_of_port_support d hs hm).symm.trans (center_of_port_support d hs hn)
  have he' : (j : ℝ) = k := mul_right_cancel₀ hs.ne' he
  exact hj (by exact_mod_cast he')

/-- The canonical centered phase advances the integer slot by one on the actual port. -/
theorem visitPort_shift (hs : 0 < spacing s) (j : ℕ) (n : ℤ) (h : ℝ) :
    cis (-period d * (h - IdleLaw.center s h)) * port d j n h = port d j (n + 1) h := by
  by_cases hu : d.port ((h - IdleLaw.mass s j) / width d) = 0
  · change d.port ((h - IdleLaw.mass s j) / (2 * Real.pi / period d)) = 0 at hu
    simp [port, hu]
  have hc : IdleLaw.center s h = IdleLaw.mass s j := by
    have hmem : h ∈ tsupport (port d j n) := by
      apply subset_tsupport
      change (d.port ((h - IdleLaw.mass s j) / width d) : ℂ) / Real.sqrt (width d) *
        cis (-(n : ℝ) * period d * (h - IdleLaw.mass s j)) ≠ 0
      exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hu)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (width_pos d hs))))
        (Complex.exp_ne_zero _)
    exact center_of_port_support d hs hmem
  simp only [port, hc]
  rw [mul_left_comm, ← cis_add']
  congr 2
  push_cast
  ring

private theorem visit_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

/-- All positive-frequency grid waves are valid amplitudes on the original carrier. -/
theorem visitWave_valid (hs : 0 < spacing s) (c : Constants) (H : Harmonics)
    (i : Bin) (hi : 0 < i.2) (n : ℤ) :
    Amplitude (IdleLaw.wave c H d i n) :=
  QG.Boson.dilate_valid (visit_length_pos c) (QG.Scalar.Evaporation.positiveBand_mode_valid H i.1
    (visitPort_positiveBand d hs hi n))

/-- The multiplier from `Walk.step` advances the same physical grid waves. -/
theorem visitWave_shift (hs : 0 < spacing s) (c : Constants) (H : Harmonics) (i : Bin) (n : ℤ) :
    (fun k => cis (-period d * (frequency c k - IdleLaw.center s (frequency c k))) • IdleLaw.wave c H d i n k) =
      IdleLaw.wave c H d i (n + 1) := by
  funext k a
  have hfreq : ‖c.length • k‖ = frequency c k := by
    simp [frequency, norm_smul, abs_of_pos (visit_length_pos c)]
  simp only [Pi.smul_apply, smul_eq_mul, IdleLaw.wave, dilate, mode, hfreq]
  rw [← visitPort_shift d hs i.2 n (frequency c k)]
  ring


private theorem mode_eq_iff (i j : ModeIndex) :
    i = j ↔ i.type = j.type ∧ i.degree = j.degree ∧ i.component.val = j.component.val := by
  constructor
  · rintro rfl
    simp
  · rcases i with ⟨a, l, p, ha⟩
    rcases j with ⟨b, u, q, hb⟩
    rintro ⟨hab, hlu, hpq⟩
    dsimp at hab hlu hpq
    subst b u
    cases Fin.ext hpq
    rfl

private def angularGram (H : Harmonics) (i j : ModeIndex) (n : Space3) : ℝ :=
  ∑ a, angularFiber H i n a * angularFiber H j n a

private theorem angularGram_integral (H : Harmonics) (i j : ModeIndex) :
    (∫ n : Angle, angularGram H i j n.val ∂solid) = if i = j then 1 else 0 := by
  by_cases hi : i.type = .scalar <;> by_cases hj : j.type = .scalar
  · simpa only [angularGram, angularFiber, hi, hj, ite_true, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_unique, Harmonics.atMode, true_and,
      mode_eq_iff] using H.orthogonal i.degree j.degree i.component j.component
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [angularGram, angularFiber, hi, hj, Fintype.sum_sum_type, hne]
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [angularGram, angularFiber, hi, hj, Fintype.sum_sum_type, hne]
  · simpa only [angularGram, angularFiber, hi, hj, ite_false, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, dot3,
      mode_eq_iff] using QG.Scalar.Barriers.tensorHarmonic_orthogonal H i j hi hj

private theorem polar_integral_complex {f : Space3 → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), (r ^ 2 : ℝ) • ∫ n : Angle, f (r • n.val) ∂solid := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  let F := fun z : Angle × Ioi (0 : ℝ) => f (z.2.val • z.1.val)
  have hi : Integrable F (solid.prod (Measure.volumeIoiPow 2)) := by
    have hsub := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hf.integrableOn
    exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := f ∘ Subtype.val)).mpr hsub
  have he : (∫ z, F z ∂solid.prod (Measure.volumeIoiPow 2)) = ∫ x, f x := by
    have heq := hm.integral_comp' (fun x => f x.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at heq
    exact heq
  rw [← he, integral_prod_symm _ hi]
  unfold F
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • ∫ n : Angle, f (r • n.val) ∂solid)]
  simp [NNReal.smul_def, max_eq_left (sq_nonneg _)]

private theorem physical_mode_pair (H : Harmonics) (i j : ModeIndex) {f g : Wave}
    (hf : positiveBand f) (hg : positiveBand g) :
    pairAmp (mode H i f) (mode H j g) = waveGram f g * (if i = j then 1 else 0) := by
  let p (k : Space3) := ∑ a, conj (mode H i f k a) * mode H j g k a
  have hp : Integrable p := QG.Boson.amplitude_integrable (QG.Scalar.Evaporation.positiveBand_mode_valid H i hf)
    (QG.Scalar.Evaporation.positiveBand_mode_valid H j hg)
  unfold pairAmp
  change (∫ k, p k) = _
  rw [polar_integral_complex hp]
  trans ∫ r in Ioi (0 : ℝ), (conj (f r) * g r) * (if i = j then 1 else 0)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    have hnorm (n : Angle) : ‖r • n.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr',
        mem_sphere_zero_iff_norm.mp n.property, mul_one]
    have hp' (n : Angle) :
        p (r • n.val) = (conj (f r) * g r / (r : ℂ)^2) * (angularGram H i j n.val : ℂ) := by
      simp only [p, angularGram, mode, hnorm, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul,
        map_div₀, map_mul, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp_rw [hp']
    rw [integral_const_mul, integral_complex_ofReal, angularGram_integral]
    change ((r^2 : ℝ) : ℂ) * (_ * ((if i = j then 1 else 0 : ℝ) : ℂ)) = _
    push_cast
    split_ifs <;> simp_all only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero]
    field_simp [Complex.ofReal_ne_zero.mpr hr'.ne']
  · rw [integral_mul_const]
    rfl

/-- All positive bins and integer slots are orthonormal on the canonical Fock carrier. -/
theorem visitWave_orthonormal (hs : 0 < spacing s) (c : Constants) (H : Harmonics)
    (i j : Bin) (hi : 0 < i.2) (hj : 0 < j.2) (m n : ℤ) :
    pairAmp (IdleLaw.wave c H d i m) (IdleLaw.wave c H d j n) =
      if i = j ∧ m = n then 1 else 0 := by
  rw [IdleLaw.wave, IdleLaw.wave, QG.Boson.dilate_pair (visit_length_pos c),
    physical_mode_pair H i.1 j.1 (visitPort_positiveBand d hs hi m) (visitPort_positiveBand d hs hj n)]
  by_cases hb : i.2 = j.2
  · rw [← hb, visitPort_same_bin d hs hi]
    have hij : i = j ↔ i.1 = j.1 := ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h hb⟩
    by_cases ha : i.1 = j.1 <;> by_cases ht : m = n <;> simp [hij, ha, ht]
  · have hg : waveGram (port d i.2 m) (port d j.2 n) = 0 := by
      apply integral_eq_zero_of_ae
      refine .of_forall fun h => ?_
      by_cases hm : port d i.2 m h = 0
      · simp [hm]
      · have hn : port d j.2 n h = 0 := by
          by_contra hn
          exact Set.disjoint_left.mp (visitPort_disjoint d hs hb m n)
            (subset_tsupport _ hm) (subset_tsupport _ hn)
        simp [hn]
    have hne : i ≠ j := fun h => hb (congrArg Prod.snd h)
    simp [hg, hne]


private def centeredPhase (c : Constants) (t : ℝ) (k : Space3) : ℂ :=
  cis (-t * (frequency c k - IdleLaw.center s (frequency c k)))

private def centeredWave (c : Constants) (t : ℝ) (f : Amp) : Amp :=
  fun k => centeredPhase (s := s) c t k • f k

private theorem centeredPhase_measurable (c : Constants) (t : ℝ) :
    Measurable (centeredPhase (s := s) c t) := by
  have hf : Measurable (frequency c) := by unfold frequency; fun_prop
  have hcenter : Measurable (IdleLaw.center s) := by
    have h : Measurable (fun x : ℝ => ⌊x / spacing s + 1/2⌋₊) :=
      Nat.measurable_floor.comp (by fun_prop)
    have hm : Measurable (IdleLaw.mass s) := measurable_of_countable _
    exact hm.comp h
  have hr : Measurable (fun k => -t * (frequency c k - IdleLaw.center s (frequency c k))) :=
    measurable_const.mul (hf.sub (hcenter.comp hf))
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr))

private theorem centeredPhase_norm (c : Constants) (t : ℝ) (k : Space3) :
    ‖centeredPhase (s := s) c t k‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem centeredWave_valid (c : Constants) (t : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (centeredWave (s := s) c t f) := by
  refine ⟨fun a => (hf.1 a).congr_norm ?_ ?_, ?_⟩
  · exact (centeredPhase_measurable (s := s) c t).aestronglyMeasurable.mul
      (hf.1 a).aestronglyMeasurable
  · exact .of_forall fun k => by
      simp [centeredWave, centeredPhase_norm]
  · exact hf.2.mono fun k hk => QG.Boson.screen_smul _ hk

private theorem centeredWave_pair (c : Constants) (t : ℝ) (f g : Amp) :
    pairAmp (centeredWave (s := s) c t f) (centeredWave (s := s) c t g) = pairAmp f g := by
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun a _ => ?_
  simp only [centeredWave, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, Complex.conj_mul', centeredPhase_norm]
  simp

private theorem centeredWave_inverse (c : Constants) (t : ℝ) (f : Amp) :
    centeredWave (s := s) c t (centeredWave (s := s) c (-t) f) = f := by
  funext k
  simp only [centeredWave, smul_smul, centeredPhase, ← cis_add']
  rw [show -t * (frequency c k - IdleLaw.center s (frequency c k)) +
    -(-t) * (frequency c k - IdleLaw.center s (frequency c k)) = 0 by ring]
  simp [cis]

private theorem visit_exponential_pair {K : Hilbert} {hbar : ℝ} (F : Fock K hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (F.inner _ _).unique
  exact (QG.Boson.exponential_sum f g).congr_fun fun n =>
    QG.Boson.sectorInner_congr (F.exponential f hf n) (F.exponential g hg n)

private theorem visitFree_exists {c : Constants} (x : Realized c) :
    ∃ S : Unitary x.H x.H, ∀ f, Amplitude f →
      S (x.F.expVec f) = x.F.expVec (centeredWave (s := s) c (period d) f) := by
  let old := fun f : QG.Boson.ValidAmp => x.F.expVec f
  let moved := fun f : QG.Boson.ValidAmp => x.F.expVec (centeredWave (s := s) c (period d) f)
  have hold : QG.Recognition.Total old := by
    rw [QG.Recognition.totalSpan, QG.Boson.coherent_range]
    exact x.F.total
  have hmove : QG.Recognition.Total moved := by
    rw [QG.Recognition.totalSpan]
    apply x.F.total.mono
    apply Submodule.span_mono
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨centeredWave (s := s) c (-period d) f, centeredWave_valid c _ hf⟩,
      congrArg x.F.expVec (centeredWave_inverse (s := s) c (period d) f)⟩
  have hg : Matrix.gram ℂ old = Matrix.gram ℂ moved := by
    ext ⟨f, hf⟩ ⟨g, hg⟩
    simp only [Matrix.gram_apply, old, moved, visit_exponential_pair x.F hf hg,
      visit_exponential_pair x.F (centeredWave_valid c _ hf) (centeredWave_valid c _ hg),
      centeredWave_pair]
  obtain ⟨S, hS⟩ := QG.Recognition.totalEquiv hold hmove hg
  exact ⟨S, fun f hf => hS ⟨f,hf⟩⟩

/-- The centered-frequency step on the full Fock space, prescribed on every coherent vector. -/
def visitFree {c : Constants} (x : Realized c) : Unitary x.H x.H :=
  (visitFree_exists d x).choose

/-- Full-field action in the form required by the stationary walk. -/
theorem visitFree_expVec {c : Constants} (x : Realized c) (f : Amp) (hf : Amplitude f) :
    visitFree d x (x.F.expVec f) =
      x.F.expVec (fun k =>
        cis (-period d * (frequency c k - IdleLaw.center s (frequency c k))) • f k) :=
  (visitFree_exists d x).choose_spec f hf

/-- The full-field step translates the physical coherent grid packet by one. -/
theorem visitFree_shift {c : Constants} (x : Realized c) (hs : 0 < spacing s)
    (H : Harmonics) (i : Bin) (hi : 0 < i.2) (n : ℤ) :
    visitFree d x (x.F.expVec (IdleLaw.wave c H d i n)) =
      x.F.expVec (IdleLaw.wave c H d i (n + 1)) := by
  rw [visitFree_expVec d x _ (visitWave_valid d hs c H i hi n), visitWave_shift d hs]

/-- The same centered-frequency multiplier on physical amplitudes. -/
abbrev visitFreeAmplitude {c : Constants} (f : Amp) : Amp := centeredWave (s := s) c (period d) f

theorem visitFreeAmplitude_valid {c : Constants} {f : Amp} (hf : Amplitude f) :
    Amplitude (visitFreeAmplitude (c := c) d f) := centeredWave_valid c (period d) hf

theorem visitFreeAmplitude_pair {c : Constants} (hs : 0 < spacing s) (H : Harmonics)
    (i : Bin) (n : ℤ) (f : Amp) :
    pairAmp (IdleLaw.wave c H d i (n + 1)) (visitFreeAmplitude (c := c) d f) =
      pairAmp (IdleLaw.wave c H d i n) f := by
  rw [← visitWave_shift d hs c H i n]
  exact centeredWave_pair c (period d) _ _

end QG.Scalar.Microscopic
