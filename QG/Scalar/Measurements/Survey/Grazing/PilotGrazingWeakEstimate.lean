import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulatedMoment
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulatedOverlap
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialPair
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd

/-! A weak radial identity for the sum separates the two carrier signs. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory ScalarModel Boson QG.Scalar.Laboratory.NativePilotAdmission
open QG.Approximation (conjugate conjugate_apply)
open scoped SchwartzMap ComplexConjugate InnerProductSpace

open private radialTest_inner radialTest_memLp radialTest_mate
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd
open private spectrumRepair_norm_sq from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private radialEnvelope from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialCompact
open private modulatedSchwartz modulatedSchwartz_apply
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem radial_test_bound {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ l : ℝ, 1 ≤ l → ∀ y p : Space3, ‖y‖ ≤ R →
    ∀ e ∈ U, ∀ φ : 𝓢(Space3, ℂ), (∀ x, φ x = pilotGrazingModulate l y p e x) →
      normAmp (pilotGrazingRadialTest φ) ≤ C := by
  obtain ⟨M,hM,bound⟩ := pilotGrazingModulatedMoment hU R
  refine ⟨Real.sqrt (∑ _ : Component, M),Real.sqrt_nonneg _,?_⟩
  intro l hl y p hy e he φ hφ
  have hi (d : Component) :
      Integrable (fun k => ‖pilotGrazingRadialTest φ k d‖^2) volume :=
    (radialTest_memLp φ d).integrable_norm_pow (by decide)
  apply Real.le_sqrt_of_sq_le
  rw [spectrumRepair_norm_sq]
  unfold ScalarModel.sq
  rw [integral_finsetSum _ (fun d _ => hi d)]
  refine Finset.sum_le_sum fun d _ => ?_
  rcases d with ⟨a,b⟩ | ⟨⟩
  · exact bound l hl y p hy e he φ hφ a b
  · simpa [pilotGrazingRadialTest] using (zero_le_one.trans hM)

private theorem radial_test_separate {f a b : Amp}
    (hf : Amplitude f) (ho : PilotGrazingWeakOdd f)
    (ha : Amplitude a) (hb : Amplitude b) (φ : 𝓢(Space3, ℂ)) :
    ‖pairAmp a (pilotGrazingRadialTest φ)‖ ≤
      normAmp (f - (a + realMate b)) * normAmp (pilotGrazingRadialTest φ) +
        ‖pairAmp b (pilotGrazingRadialTest (conjugate φ))‖ := by
  have hm := mate_valid hb
  have h := ho.bound hf (amplitude_add ha hm) φ
  have he : pairAmp (a + realMate b) (pilotGrazingRadialTest φ) =
      pairAmp a (pilotGrazingRadialTest φ) +
        conj (pairAmp b (pilotGrazingRadialTest (conjugate φ))) := by
    have hb' : conj (pairAmp b (pilotGrazingRadialTest (conjugate φ))) =
        pairAmp (realMate b) (pilotGrazingRadialTest φ) := by
      rw [← mate_pair, radialTest_mate, mate_involutive]
    obtain ⟨g,_,pair⟩ := radialTest_inner φ
    rw [hb',pair _ (amplitude_add ha hm), pair _ ha, pair _ hm,
      ampLp_add ha hm, inner_add_left]
  refine le_trans ?_ (add_le_add_left h _)
  rw [he, ← RCLike.norm_conj (pairAmp b _)]
  let a' := pairAmp a (pilotGrazingRadialTest φ)
  let b' := conj (pairAmp b (pilotGrazingRadialTest (conjugate φ)))
  simpa only [add_sub_cancel_right] using norm_sub_le (a'+b') b'

private theorem radial_modulated_self {l : ℝ} (hl : 0 < l) (y p : Space3)
    (e : 𝓢(Space3, ℂ)) :
    ‖∫ x, conj (pilotGrazingModulate l y p e x) * modulatedSchwartz hl y p e x‖ =
      (l⁻¹)^3 * ∫ X, ‖e X‖^2 := by
  simp only [modulatedSchwartz_apply, Complex.conj_mul', ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.norm_real, pilotGrazingModulate, norm_mul, phase_norm, one_mul]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    integral_sub_right_eq_self (fun x => ‖e (l • x)‖^2) y,
    Measure.integral_comp_smul_of_nonneg volume (fun x => ‖e x‖^2) l (hR := hl.le),
    finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]

private theorem radial_modulated_cross {l : ℝ} (hl : 0 < l) (y p : Space3)
    (e g : 𝓢(Space3, ℂ)) :
    ‖∫ x, conj (pilotGrazingModulate l y p g x) *
        conjugate (modulatedSchwartz hl y p e) x‖ =
      ‖∫ x, pilotGrazingModulate l y p g x * pilotGrazingModulate l y p e x‖ := by
  simp only [conjugate_apply, modulatedSchwartz_apply, ← map_mul, integral_conj, RCLike.norm_conj]

private theorem radial_absorb {n l C D u : ℝ} {q d : ℕ}
    (hn : 1 ≤ n) (hl : n ≤ l) (hC₀ : 0 ≤ C) (hD : 0 ≤ D) (hCD : C+D ≤ n)
    (h : n^q * u ≤ (n⁻¹)^(d+2*q+1) * C + n^q * (D*(l⁻¹)^(d+2*q+1))) :
    n^(2*q) * u ≤ (n⁻¹)^d := by
  have hn₀ := zero_lt_one.trans_le hn
  have hl₀ := hn₀.trans_le hl
  have hC : (n⁻¹)^(d+2*q+1) * C ≤ n^q * (C*(n⁻¹)^(d+2*q+1)) := by
    rw [mul_comm _ C]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  calc
    n^(2*q)*u = n^q * (n^q*u) := by rw [two_mul, pow_add, mul_assoc]
    _ ≤ n^q * (n^q * (C*(n⁻¹)^(d+2*q+1)) + n^q * (D*(n⁻¹)^(d+2*q+1))) := by
      apply mul_le_mul_of_nonneg_left (h.trans (add_le_add hC ?_)) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hn₀ hl) _) hD
    _ = n^(2*q) * ((C+D)*(n⁻¹)^(d+2*q+1)) := by
      rw [← mul_add, ← add_mul, ← mul_assoc, ← pow_add, two_mul]
    _ ≤ n^(2*q) * (n*(n⁻¹)^(d+2*q+1)) := by gcongr
    _ = (n⁻¹)^d := by
      rw [← mul_assoc, ← pow_succ, add_assoc d, pow_add n⁻¹, mul_left_comm, ← mul_pow,
        mul_inv_cancel₀ hn₀.ne', one_pow, mul_one]

private theorem radial_mate_near (f a b : Amp) :
    normAmp (realMate f - (b + realMate a)) = normAmp (f - (a + realMate b)) := by
  have he : realMate (f - (a + realMate b)) = realMate f - (b + realMate a) := by
    rw [add_comm b]
    funext k j
    simp only [realMate, Pi.sub_apply, Pi.add_apply, map_sub, map_add, neg_neg, starRingEnd_self_apply]
  rw [← he, normAmp, mate_pair, Complex.conj_re]
  rfl

/-- Test each wave against its own radial contraction. The opposite
sign contributes only a rapidly decaying Fourier coefficient. -/
theorem pilotGrazingWeakEstimate {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (R : ℝ) (q d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    (∀ s k, Screen k (m s k)) →
    ∀ f : Amp, Amplitude f → PilotGrazingWeakOdd f →
    normAmp (f - (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^(d+2*q+1) →
    ∀ s, (∫ k, ‖∑ i : Axis, ∑ j : Axis,
      grazingD i (grazingD j (fun v => m s v (tt i j))) k‖^2) ≤ ((N:ℝ)⁻¹)^d := by
  obtain ⟨E,hE,realize⟩ := radialEnvelope hU R
  obtain ⟨C,hC,test⟩ := radial_test_bound hE R
  obtain ⟨D,hD,cross⟩ := pilotGrazingModulatedOverlap hE (d+2*q+1)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C+D)] with N hN hCD
  intro K hK y p hy hp H hH m screen f hf ho hnear
  have hN₁ : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hK₀ : 0 < K := (sq_pos_of_pos hN₀).trans_le hK
  let l := Real.sqrt K
  have hScale : (N:ℝ) ≤ l := (Real.sqrt_sq hN₀.le).symm.trans_le (Real.sqrt_le_sqrt hK)
  have hl := hN₁.trans hScale
  have hl₀ := hN₀.trans_le hScale
  choose e he heq using fun s => realize l hl y hy (H s) (hH s)
  have data (s : Bool) := pilotGrazingRadialPair N q hK₀ y p (H s) (screen s)
  have pair (s : Bool) := (data s).2 (e s) (heq s)
  have one (s a : Bool) {u : Amp} (hu : Amplitude u) (hOdd : PilotGrazingWeakOdd u)
      (hfit : normAmp (u - (m s + realMate (m a))) ≤ ((N:ℝ)⁻¹)^(d+2*q+1)) :
      (∫ k, ‖∑ i : Axis, ∑ j : Axis,
        grazingD i (grazingD j (fun v => m s v (tt i j))) k‖^2) ≤ ((N:ℝ)⁻¹)^d := by
    let φ := modulatedSchwartz hl₀ y p (e s)
    have htest := test l hl y p hy (e s) (he s) φ (modulatedSchwartz_apply hl₀ y p (e s))
    have hcross := cross l hl y p hp (e a) (he a) (e s) (he s)
    have hbound := radial_test_separate hu hOdd (data s).1 (data a).1 φ
    rw [pair s, pair a, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      radial_modulated_self hl₀, radial_modulated_cross hl₀] at hbound
    have hmass := hbound.trans (add_le_add
      (mul_le_mul hfit htest (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hcross (pow_nonneg (Nat.cast_nonneg N) q)))
    obtain ⟨_,_,_,hEq⟩ := pilotGrazingSpectrum_radial hN q hK₀ y p (H s) (screen s)
    refine hEq.trans_le ?_
    rw [mul_assoc]
    apply radial_absorb (d := d) hN₁ hScale hC (zero_le_one.trans hD) hCD
    simp only [heq, l] at hmass
    exact hmass
  intro s
  cases s
  · exact one false true hf ho hnear
  · apply one true false (mate_valid hf) ho.mate
    rwa [radial_mate_near]

end QG.Scalar.Measurements.Stations
