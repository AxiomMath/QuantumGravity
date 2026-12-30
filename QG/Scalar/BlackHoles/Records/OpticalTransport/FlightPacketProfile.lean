import QG.Scalar.BlackHoles.Records.OpticalTransport.Detuned
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

/-! Exact support, normalization and Fourier profile of the outgoing packet. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem packet_gap (hR : 0 < R) : 0 < gap d R := div_pos d.positive.2.1 hR

private theorem packet_price_bounds (hR : 0 < R) (u : t.Port) :
    gap d R ≤ price t u ∧ price t u ≤ bandwidth R := by
  have hj := (t.whole.1 (Set.mem_univ (t.index u))).2
  have h₁ : (1 : ℝ) ≤ t.freq u := by exact_mod_cast hj.1
  have h₂ : (t.freq u : ℝ) ≤ ⌊(Real.log R)^2/d.δ⌋₊ := by exact_mod_cast hj.2
  have h₃ : (t.freq u : ℝ) ≤ (Real.log R)^2/d.δ :=
    h₂.trans (Nat.floor_le (div_nonneg (sq_nonneg _) d.positive.2.1.le))
  refine ⟨?_, ?_⟩
  · simpa only [price, massLevel, one_mul] using mul_le_mul_of_nonneg_right h₁ (packet_gap hR).le
  · unfold price massLevel gap bandwidth
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hR]
    exact (le_div_iff₀ d.positive.2.1).mp h₃

private theorem packet_band_interval (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    tsupport (packet L u q) ⊆ Icc (price t u - gap d R / 2) (price t u + gap d R / 2) := by
  apply closure_minimal _ isClosed_Icc
  intro k hk
  have hb : L.packet ((k - price t u) / gap d R) ≠ 0 := by
    intro hz
    exact hk (by simp [packet, hz])
  have hb' := L.shape.2.1 (subset_tsupport _ hb)
  change (-1 : ℝ) / 2 < (k - price t u) / gap d R ∧ (k - price t u) / gap d R < 1 / 2 at hb'
  have hl := (lt_div_iff₀ (packet_gap hR)).mp hb'.1
  have hu := (div_lt_iff₀ (packet_gap hR)).mp hb'.2
  exact ⟨by linarith, by linarith⟩

/-- The outgoing packet is smooth and supported strictly inside the
positive-frequency plateau, for every port and lab date. -/
theorem packet_positiveBand (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    positiveBand (packet L u q) := by
  have hs := packet_band_interval L hR u q
  refine ⟨fun n => ?_, isCompact_Icc.of_isClosed_subset isClosed_closure hs, ?_⟩
  · have hreal : ContDiff ℝ n Complex.ofReal := Complex.ofRealCLM.contDiff
    have hcis : ContDiff ℝ n cis := (contDiff_const.mul hreal).cexp
    exact ((hreal.comp ((L.shape.1.1 n).comp (by fun_prop))).div_const _).mul
      (hcis.comp (by fun_prop))
  · intro k hk
    have hl := (hs hk).1
    have hp := (packet_price_bounds hR u).1
    change 0 < k
    linarith [packet_gap (d := d) hR]

theorem packet_slit_eq (L : Route t) (hR : 0 < R) (u : t.Port) (q k : ℝ) :
    (L.slit.η k : ℂ) * packet L u q k = packet L u q k := by
  by_cases hk : k ∈ tsupport (packet L u q)
  · have hs := packet_band_interval L hR u q hk
    have hp := packet_price_bounds hR u
    have hg := packet_gap (d := d) hR
    have he := L.slit.band.2.2.1 k ⟨by linarith [hs.1, hp.1], by linarith [hs.2, hp.1, hp.2]⟩
    rw [he, Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hk, mul_zero]

/-- Exact unit norm in the original positive-frequency Gram convention. -/
theorem packet_unitWave (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) : unitWave (packet L u q) := by
  let G := gap d R
  let p := price t u
  let f := packet L u q
  let b := fun s : ℝ => L.packet s ^ 2
  have hG : 0 < G := packet_gap hR
  refine ⟨packet_positiveBand L hR u q, ?_⟩
  have hpoint (k : ℝ) : conj (f k) * f k = ((b ((k - p) / G) / G : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    simp only [f, p, G, b, packet, norm_mul, norm_div, cis, Complex.norm_exp_I_mul_ofReal,
      mul_one, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow]
    congr 1
    rw [div_pow, sq_abs, sq_abs, Real.sq_sqrt hG.le]
  have hz (k : ℝ) (hk : k ∉ Ioi (0 : ℝ)) : conj (f k) * f k = 0 := by
    have he : f k = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hk ((packet_positiveBand L hR u q).2.2 hs))
    rw [he, mul_zero]
  change (∫ k in Ioi (0 : ℝ), conj (f k) * f k) = 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [hpoint, integral_complex_ofReal, integral_div]
  have htranslate : (∫ k : ℝ, b ((k - p) / G)) = ∫ k : ℝ, b (k / G) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun k => b (k / G)) (-p)
  have hc : (∫ k : ℝ, b (k / G)) = G • ∫ k, b k := by
    simpa only [div_eq_mul_inv, mul_comm, abs_of_pos hG] using Measure.integral_comp_inv_mul_left b G
  rw [htranslate, hc, smul_eq_mul, show (∫ k, b k) = 1 from L.shape.1.2.2.1,
    mul_one, div_self hG.ne', Complex.ofReal_one]

/-- The outgoing packet in the distance coordinate. Its center moves at
unit speed, and its phase retains the full carrier price. -/
theorem packet_Bplus (L : Route t) (hR : 0 < R) (u : t.Port) (q z : ℝ) :
    Bplus (packet L u q) z =
      (Real.sqrt (gap d R) : ℂ) * cis (price t u * (z - Lw d R)) *
        Bplus (fun a => (L.packet a : ℂ)) (gap d R * (z - Lw d R - (q - portTime t u))) := by
  let G := gap d R
  let p := price t u
  let X := z - Lw d R - (q - portTime t u)
  let b : Wave := fun a => cis ((G * X) * a) * L.packet a
  let c : ℂ := cis (p * (z - Lw d R)) / (Real.sqrt G : ℂ)
  have hG : 0 < G := packet_gap hR
  have hpt (k : ℝ) : cis (z*k) * packet L u q k = c * b ((k - p) / G) := by
    unfold packet c b
    have ha : (G * X) * ((k - p) / G) + p * (z - Lw d R) =
        z * k + (-k * Lw d R - (k - p) * (q - portTime t u)) := by
      field_simp [hG.ne']
      dsimp only [X, p, G]
      ring
    have hc (a b : ℝ) : cis (a + b) = cis a * cis b := by
      simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    have he := congrArg cis ha
    rw [hc, hc] at he
    change cis (z*k) * ((↑(L.packet ((k - p) / G))) / ↑(Real.sqrt G) *
      cis (-k * Lw d R - (k - p) * (q - portTime t u))) =
      (cis (p * (z - Lw d R)) / ↑(Real.sqrt G)) *
        (cis (G * X * ((k - p) / G)) * ↑(L.packet ((k - p) / G)))
    linear_combination ((L.packet ((k - p) / G) : ℂ) / ↑(Real.sqrt G)) * -he
  have htranslate : (∫ k : ℝ, b ((k - p) / G)) = ∫ k : ℝ, b (k / G) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun k => b (k / G)) (-p)
  unfold Bplus
  simp only [hpt]
  rw [integral_const_mul, htranslate]
  have hc : (∫ k : ℝ, b (k / G)) = G • ∫ k, b k := by
    simpa only [div_eq_mul_inv, mul_comm, abs_of_pos hG] using
      (Measure.integral_comp_inv_mul_left b G)
  rw [hc, Complex.real_smul]
  change c * (↑G * ∫ k, b k) / _ = (↑(Real.sqrt G) : ℂ) * cis _ * ((∫ k, b k) / _)
  have hs : (Real.sqrt G : ℂ) ^ 2 = (G : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hG.le]
  have hne : (Real.sqrt G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hG).ne'
  unfold c
  field_simp [hne]
  rw [show (z - Lw d R) * price t u = p * (z - Lw d R) from mul_comm _ _]
  linear_combination (∫ k, b k) * cis (p * (z - Lw d R)) * -hs

end QG.Scalar.Records
