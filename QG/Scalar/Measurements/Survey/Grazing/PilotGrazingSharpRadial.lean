import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakEstimate

/-! Iterated compact amplification of the radial envelope at the grazing scale. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory Metric QG.ScalarModel QG.Boson QG.Scalar.Laboratory.NativePilotAdmission
open QG.Approximation (conjugate)
open scoped SchwartzMap ComplexConjugate

open private radialCoordinate radialCoordinate_apply radialCoordinate_continuous radialEnvelope
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialCompact
open private envelopeLp_norm_sq from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulatedMoment
open private modulatedSchwartz modulatedSchwartz_apply
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
open private radial_test_separate radial_modulated_self radial_modulated_cross radial_mate_near
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakEstimate
open private radialTest_memLp from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd
open private spectrumRepair_norm_sq from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 2200000

private abbrev Envelope := 𝓢(Space3, ℂ)

private theorem sharp_radial_test_bound {U : Set Envelope} (hU : IsCompact U) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ l : ℝ, 1 ≤ l → ∀ hl : 0 < l, ∀ y p : Space3, ‖y‖ ≤ R →
    ∀ e ∈ U, normAmp (pilotGrazingRadialTest (modulatedSchwartz hl y p e)) ≤ C * l⁻¹ := by
  let K : Set (Space3 × ℝ × Envelope) := closedBall 0 R ×ˢ (Icc 0 1 ×ˢ U)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod hU)
  let F (a b : Axis) (q : Space3 × ℝ × Envelope) : Envelope :=
    radialCoordinate a q.1 q.2.1 (radialCoordinate b q.1 q.2.1 q.2.2)
  let Q (q : Space3 × ℝ × Envelope) : ℝ :=
    ∑ a : Axis, ∑ b : Axis, ‖(F a b q).toLp 2 volume‖^2
  have hQ : Continuous Q := by
    dsimp only [Q]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    have hF : Continuous (F a b) :=
      radialCoordinate_continuous continuous_fst continuous_snd.fst
        (radialCoordinate_continuous continuous_fst continuous_snd.fst continuous_snd.snd b) a
    exact ((SchwartzMap.continuous_toLp (p := 2) (μ := (volume : Measure Space3))).comp hF).norm.pow 2
  obtain ⟨B, hB⟩ := hK.bddAbove_image hQ.continuousOn
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun l hl hl₀ y p hy e he => ?_⟩
  let q := (y, l⁻¹, e)
  have hlInv : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hq : q ∈ K := ⟨mem_closedBall_zero_iff.mpr hy,
    ⟨⟨hlInv, inv_le_one_of_one_le₀ hl⟩, he⟩⟩
  let φ := modulatedSchwartz hl₀ y p e
  let T (a b : Axis) := grazingSchwartzX a (grazingSchwartzX b φ)
  have hDensity (a b : Axis) (x : Space3) : ‖T a b x‖^2 = ‖F a b q (l • (x-y))‖^2 := by
    have hx : y + l⁻¹ • (l • (x-y)) = x := by
      rw [smul_smul, inv_mul_cancel₀ hl₀.ne', one_smul]
      abel
    have hProfile : T a b x =
        grazingCarrierPhase (l^2 • p) (x-y) * F a b q (l • (x-y)) := by
      simp only [T, F, q, φ, grazingSchwartzX_apply, modulatedSchwartz_apply, pilotGrazingModulate,
        radialCoordinate_apply, hx, grazingCoordinate]
      ring
    rw [hProfile, norm_mul, phase_norm, one_mul]
  have hMoment (a b : Axis) : (∫ k, ‖grazingComplexFourier (T a b) k‖^2) =
      (l⁻¹)^3 * ‖(F a b q).toLp 2 volume‖^2 := by
    calc
      _ = ∫ x, ‖T a b x‖^2 := by
        simp_rw [grazingComplexFourier_eq_faceFlat]
        simpa only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
          Complex.ofReal_inj] using faceFlatComplexFourier_parseval (T a b) (T a b)
      _ = _ := by
        simp_rw [hDensity]
        rw [integral_sub_right_eq_self (fun x => ‖F a b q (l • x)‖^2) y,
          Measure.integral_comp_smul_of_nonneg volume (fun X => ‖F a b q X‖^2) l (hR := hl₀.le),
          finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, ← envelopeLp_norm_sq]
  have hInt (d : Component) : Integrable (fun k => ‖pilotGrazingRadialTest φ k d‖^2) volume :=
    (radialTest_memLp φ d).integrable_norm_pow (by decide)
  have hExact : normAmp (pilotGrazingRadialTest φ)^2 = (l⁻¹)^3 * Q q := by
    rw [spectrumRepair_norm_sq]
    unfold ScalarModel.sq
    rw [integral_finsetSum _ (fun d _ => hInt d), Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [pilotGrazingRadialTest, Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow (by decide :
      (2 : ℕ) ≠ 0), integral_zero, Finset.sum_const_zero, add_zero]
    change (∑ a : Axis, ∑ b : Axis, ∫ k, ‖grazingComplexFourier (T a b) k‖^2) = _
    simp_rw [hMoment, Q, Finset.mul_sum]
  change normAmp (pilotGrazingRadialTest φ) ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hlInv)
  rw [hExact, mul_pow, Real.sq_sqrt hC]
  calc
    _ ≤ (l⁻¹)^2 * Q q := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hlInv (inv_le_one_of_one_le₀ hl) (by decide))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    _ ≤ (l⁻¹)^2 * C := mul_le_mul_of_nonneg_left
      ((hB ⟨q, hq, rfl⟩).trans (le_max_right _ _)) (sq_nonneg _)
    _ = _ := mul_comm _ _

private theorem sharp_pow_decay {t : ℝ} (ht : 1 ≤ t) {a b : ℕ} (h : a + 1 ≤ b) :
    t^a * (t⁻¹)^b ≤ t⁻¹ := by
  have ht₀ := zero_lt_one.trans_le ht
  calc
    _ ≤ t^a * (t⁻¹)^(a+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (inv_nonneg.mpr ht₀.le) (inv_le_one_of_one_le₀ ht) h) (by positivity)
    _ = t⁻¹ := by rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht₀.ne', one_pow, one_mul]

private theorem sharp_radial_absorb {t l B L C D u : ℝ} {a j : ℕ} (ha : a ≤ 356) (hj : j < a+48)
    (ht : 1 ≤ t) (hl : t^36 ≤ l) (hB : l ≤ B * t^36)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D) (htCD : L*C*B^2 + D ≤ t)
    (h : t^128 * (t^j * ((l⁻¹)^3 * u)) ≤
      L*(t⁻¹)^a * (C*l⁻¹) + t^128 * (D*(l⁻¹)^40)) :
    t^8 * (t^j)^2 * u ≤ 1 := by
  have ht₀ := zero_lt_one.trans_le ht
  have hl₀ : 0 < l := (pow_pos ht₀ 36).trans_le hl
  let A := t^(j+8) * l^3 * (t⁻¹)^128
  have hSelf : A * (t^128 * (t^j * ((l⁻¹)^3 * u))) = t^8 * (t^j)^2 * u := by
    dsimp only [A]
    simp only [pow_add, inv_pow]
    field_simp [ht₀.ne', hl₀.ne']
  have hFirst : A * (L*(t⁻¹)^a * (C*l⁻¹)) ≤ L*C*B^2*t⁻¹ := by
    calc
      _ = L*C*l^2*(t^(j+8)*(t⁻¹)^(128+a)) := by
        dsimp only [A]
        rw [pow_add (t⁻¹) 128 a]
        simp only [inv_pow]
        field_simp [ht₀.ne', hl₀.ne']
      _ ≤ L*C*(B*t^36)^2*(t^(j+8)*(t⁻¹)^(128+a)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀.le hB 2)
          (mul_nonneg hL hC)) (by positivity)
      _ = L*C*B^2*(t^(j+80)*(t⁻¹)^(128+a)) := by
        rw [mul_pow, ← pow_mul, show 36*2 = 72 by decide,
          show j+80 = 72+(j+8) by omega, pow_add t 72]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sharp_pow_decay ht (by omega)) (by positivity)
  have hSecond : A * (t^128 * (D*(l⁻¹)^40)) ≤ D*t⁻¹ := by
    have hPow : (l⁻¹)^37 ≤ (t⁻¹)^1332 := by
      calc
        _ ≤ ((t^36)⁻¹)^37 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hl₀.le) (inv_anti₀ (pow_pos ht₀ _) hl) _
        _ = _ := by rw [← inv_pow, ← pow_mul]
    calc
      _ = D*(t^(j+8)*(l⁻¹)^37) := by
        dsimp only [A]
        simp only [inv_pow]
        field_simp [ht₀.ne', hl₀.ne']
      _ ≤ D*(t^(j+8)*(t⁻¹)^1332) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) hD
      _ ≤ _ := mul_le_mul_of_nonneg_left (sharp_pow_decay ht (by omega)) hD
  calc
    _ = A * (t^128 * (t^j * ((l⁻¹)^3 * u))) := hSelf.symm
    _ ≤ A * (L*(t⁻¹)^a * (C*l⁻¹) + t^128 * (D*(l⁻¹)^40)) :=
      mul_le_mul_of_nonneg_left h (by dsimp only [A]; positivity)
    _ ≤ (L*C*B^2 + D)*t⁻¹ := by rw [mul_add, add_mul]; exact add_le_add hFirst hSecond
    _ ≤ t*t⁻¹ := mul_le_mul_of_nonneg_right htCD (by positivity)
    _ = 1 := mul_inv_cancel₀ ht₀.ne'

private theorem sharp_modulated_self {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l)
    (y p : Space3) (e : Envelope) (j : ℕ) :
    ‖∫ x, conj (pilotGrazingModulate l y p e x) *
      modulatedSchwartz hl y p ((t:ℂ)^j • e) x‖ =
      t^j * ((l⁻¹)^3 * ∫ X, ‖e X‖^2) := by
  have hScale (x : Space3) : modulatedSchwartz hl y p ((t:ℂ)^j • e) x =
      (t:ℂ)^j * modulatedSchwartz hl y p e x := by
    simp only [modulatedSchwartz_apply, pilotGrazingModulate, smul_apply, smul_eq_mul]
    ring
  simp_rw [hScale, mul_left_comm _ ((t:ℂ)^j)]
  rw [integral_const_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    radial_modulated_self hl]

private theorem sharp_amplified_mass {t : ℝ} (ht : 0 ≤ t) (e : Envelope) (j : ℕ) :
    (∫ x, ‖((t:ℂ)^j • e) x‖^2) = (t^j)^2 * ∫ x, ‖e x‖^2 := by
  simp_rw [smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    mul_pow, integral_const_mul]

private def SharpRadialTest (t l : ℝ) (hl : 0 < l) (L : ℝ) (a : ℕ) (y p : Space3)
    (e : Bool → Envelope) : Prop :=
  ∀ (s : Bool) (g : Envelope),
    t^128 * ‖∫ x, conj (pilotGrazingModulate l y p (e s) x) * modulatedSchwartz hl y p g x‖ ≤
      L*(t⁻¹)^a * normAmp (pilotGrazingRadialTest (modulatedSchwartz hl y p g)) +
        t^128 * ‖∫ x, pilotGrazingModulate l y p (e (!s)) x * pilotGrazingModulate l y p g x‖

private theorem sharp_amplify {A : Set Envelope} (hA : IsCompact A) (R B L : ℝ) (hL : 0 ≤ L)
    (a : ℕ) (ha : a ≤ 356) (j : ℕ) (hj : j ≤ a+48) :
    ∃ E : Set Envelope, IsCompact E ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (l : ℝ) (hl : 0 < l), t^36 ≤ l → l ≤ B*t^36 →
      ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ →
      ∀ e : Bool → Envelope, (∀ s, e s ∈ A) → SharpRadialTest t l hl L a y p e →
      ∀ s : Bool, (t:ℂ)^j • e s ∈ E := by
  induction j with
  | zero =>
    refine ⟨A, hA, Filter.Eventually.of_forall fun t l hl _ _ y p _ _ e he _ s => ?_⟩
    simpa only [pow_zero, one_smul] using he s
  | succ j ih =>
    obtain ⟨E, hE, hPrev⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨V, hV, interpolate⟩ := pilotGrazingEnvelopeInterpolate hE
    obtain ⟨C, hC, test⟩ := sharp_radial_test_bound hE R
    obtain ⟨D, hD, cross⟩ := pilotGrazingModulatedOverlap (hA.union hE) 40
    refine ⟨V, hV, ?_⟩
    filter_upwards [hPrev, eventually_ge_atTop (max 1 (L*C*B^2+D))] with t ht hLarge
    intro l hl hLo hHi y p hy hp e he hWeak s
    have ht₁ : 1 ≤ t := (le_max_left _ _).trans hLarge
    have ht₀ : 0 ≤ t := zero_le_one.trans ht₁
    have hl₁ : 1 ≤ l := (one_le_pow₀ ht₁).trans hLo
    let g := (t:ℂ)^j • e s
    have hg : g ∈ E := ht l hl hLo hHi y p hy hp e he hWeak s
    have htest := test l hl₁ hl y p hy g hg
    have hcross := cross l hl₁ y p hp (e (!s)) (Or.inl (he _)) g (Or.inr hg)
    have h := (hWeak s g).trans (add_le_add
      (mul_le_mul_of_nonneg_left htest (by positivity))
      (mul_le_mul_of_nonneg_left hcross (by positivity)))
    change t^128 * ‖∫ x, conj (pilotGrazingModulate l y p (e s) x) *
      modulatedSchwartz hl y p ((t:ℂ)^j • e s) x‖ ≤ _ at h
    rw [sharp_modulated_self ht₀ hl] at h
    have hSmall : t^8 * (∫ x, ‖g x‖^2) ≤ 1 := by
      change t^8 * (∫ x, ‖((t:ℂ)^j • e s) x‖^2) ≤ 1
      rw [sharp_amplified_mass ht₀, ← mul_assoc]
      exact sharp_radial_absorb ha (Nat.lt_of_succ_le hj) ht₁ hLo hHi hL hC
        (zero_le_one.trans hD) ((le_max_right _ _).trans hLarge) h
    have hMem := interpolate t ht₁ g hg hSmall
    simpa only [g, pow_succ', smul_smul] using hMem

/-- A weak radial error of order `t⁻ᵃ` controls the `(a+48)`-th amplification of both sign envelopes. -/
theorem pilotGrazingRadialAt {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R B L : ℝ)
    (a : ℕ) (ha : a ≤ 356) :
    ∃ E : Set 𝓢(Space3, ℂ), IsCompact E ∧
    ∀ᶠ t : ℝ in atTop, ∀ (N : ℕ), (N:ℝ) = t^32 →
    ∀ {K : ℝ}, t^36 ≤ Real.sqrt K → Real.sqrt K ≤ B*t^36 →
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    (∀ s k, Screen k (m s k)) →
    ∀ f : Amp, Amplitude f → PilotGrazingWeakOdd f →
    normAmp (f - (m false + realMate (m true))) ≤ L*(t⁻¹)^a →
    ∀ s : Bool, ∃ h ∈ E, ∀ X : Space3, let x := y + (Real.sqrt K)⁻¹ • X
      (t:ℂ)^(a+48) * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H s i j X) = h X := by
  obtain ⟨A, hA, realize⟩ := radialEnvelope hU R
  let L' := max 0 L
  obtain ⟨E, hE, amplify⟩ := sharp_amplify hA R B L' (le_max_left _ _) a ha (a+48) le_rfl
  refine ⟨E, hE, ?_⟩
  filter_upwards [amplify, eventually_ge_atTop (1 : ℝ)] with t ht ht₁
  intro N hN K hLo hHi y p hy hp H hH m hScreen f hf ho hNear
  let l := Real.sqrt K
  have hl₁ : 1 ≤ l := (one_le_pow₀ ht₁).trans hLo
  have hl₀ := zero_lt_one.trans_le hl₁
  have hK : 0 < K := Real.sqrt_pos.mp hl₀
  choose e he hEq using fun s => realize l hl₁ y hy (H s) (hH s)
  have data (s : Bool) := pilotGrazingRadialPair N 4 hK y p (H s) (hScreen s)
  have pair (s : Bool) := (data s).2 (e s) (hEq s)
  have hNear' : normAmp (f - (m false + realMate (m true))) ≤ L'*(t⁻¹)^a :=
    hNear.trans (mul_le_mul_of_nonneg_right (le_max_right 0 L) (by positivity))
  have hOne (s sMate : Bool) (v : Amp) (hv : Amplitude v) (hOdd : PilotGrazingWeakOdd v)
      (hFit : normAmp (v - (m s + realMate (m sMate))) ≤ L'*(t⁻¹)^a) (g : Envelope) :
      t^128 * ‖∫ x, conj (pilotGrazingModulate l y p (e s) x) * modulatedSchwartz hl₀ y p g x‖ ≤
        L'*(t⁻¹)^a * normAmp (pilotGrazingRadialTest (modulatedSchwartz hl₀ y p g)) +
          t^128 * ‖∫ x, pilotGrazingModulate l y p (e sMate) x * pilotGrazingModulate l y p g x‖ := by
    let φ := modulatedSchwartz hl₀ y p g
    have h := radial_test_separate hv hOdd (data s).1 (data sMate).1 φ
    simp only [pair, norm_mul, norm_pow, Complex.norm_natCast, hN, ← pow_mul,
      radial_modulated_cross hl₀, φ, l] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right hFit (by dsimp only [normAmp]; positivity)) le_rfl)
  have hWeak : SharpRadialTest t l hl₀ L' a y p e := by
    intro s g
    cases s
    · exact hOne false true f hf ho hNear' g
    · apply hOne true false (realMate f) (mate_valid hf) ho.mate _ g
      rwa [radial_mate_near]
  intro s
  have hMem := ht l hl₀ hLo hHi y p hy hp e he hWeak s
  refine ⟨(t:ℂ)^(a+48) • e s, hMem, fun X => ?_⟩
  rw [smul_apply, smul_eq_mul, hEq s X]

/-- A small weak radial error controls the (404)-th amplification of both sign envelopes. -/
theorem pilotGrazingSharpRadial {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R B L : ℝ) :
    ∃ E : Set 𝓢(Space3, ℂ), IsCompact E ∧
    ∀ᶠ t : ℝ in atTop, ∀ (N : ℕ), (N:ℝ) = t^32 →
    ∀ {K : ℝ}, t^36 ≤ Real.sqrt K → Real.sqrt K ≤ B*t^36 →
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N 4 K y p (H s)
    (∀ s k, Screen k (m s k)) →
    ∀ f : Amp, Amplitude f → PilotGrazingWeakOdd f →
    normAmp (f - (m false + realMate (m true))) ≤ L*(t⁻¹)^356 →
    ∀ s : Bool, ∃ h ∈ E, ∀ X : Space3, let x := y + (Real.sqrt K)⁻¹ • X
      (t:ℂ)^404 * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H s i j X) = h X :=
  pilotGrazingRadialAt hU R B L 356 le_rfl

end QG.Scalar.Measurements.Stations
