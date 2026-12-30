import QG.Canonical.BlackHoles.RelayBank
import QG.Boson.Coherent
import QG.Boson.Coordinates
import QG.Boson.AmpSpace
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy

/-! Comparison of physical pure occupation columns on different radial waves. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson

variable {c : Constants} {x : Realized c} {H : Harmonics} {j : ModeIndex}

private theorem occupation_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

/-- The pure physical wave is obtained by taking the number projection of
its coherent vector and restoring the factorial normalization. -/
theorem nWave_exists (x : Realized c) (H : Harmonics) (j : ModeIndex) {f : Wave}
    (hf : positiveBand f) (n : ℕ) : ∃ v, nWave x H j f n v := by
  let a := dilate c.length (mode H j f)
  have ha : Amplitude a := dilate_valid (occupation_length_pos c)
    (QG.Scalar.Evaporation.positiveBand_mode_valid H j hf)
  let P := x.F.number.P {(n : ℝ)}
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let z : ℂ := Real.sqrt n.factorial
  refine ⟨x.J (z • P (x.F.expVec a)), ?_⟩
  have hO : ordinary x (x.J (z • P (x.F.expVec a))) = z • P (x.F.expVec a) :=
    x.J.symm_apply_apply _
  unfold nWave
  rw [hO]
  constructor
  · intro m hm
    have hcast : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hm
    filter_upwards [S.wave_smul m z (P (x.F.expVec a)),
      x.F.count {(n : ℝ)} (measurableSet_singleton _) m (x.F.expVec a)] with k hk hc
    change x.F.wave m (z • P (x.F.expVec a)) k = 0
    change x.F.wave m (z • P (x.F.expVec a)) k = z • x.F.wave m (P (x.F.expVec a)) k at hk
    rw [hk]
    change x.F.wave m (P (x.F.expVec a)) k = _ at hc
    simp only [Set.mem_singleton_iff, ite_eq_right hcast] at hc
    rw [hc, smul_zero]
  · have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [z]; positivity)
    filter_upwards [S.wave_smul n z (P (x.F.expVec a)),
      x.F.count {(n : ℝ)} (measurableSet_singleton _) n (x.F.expVec a),
      x.F.exponential a ha n] with k hk hc he
    intro σ
    change x.F.wave n (z • P (x.F.expVec a)) k = z • x.F.wave n (P (x.F.expVec a)) k at hk
    change x.F.wave n (P (x.F.expVec a)) k = _ at hc
    simp only [Set.mem_singleton_iff, ite_true] at hc
    rw [hk, hc, he, exponential_factor]
    change z * (z⁻¹ * productSector (fun _ => a) k σ) = _
    rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    rfl


/-- The inner product of the actual physical occupation columns is the
power of the original radial Gram entry. -/
theorem nWave_inner {f g : Wave} {n : ℕ} {u v : x.H.E}
    (hu : nWave x H j f n u) (hv : nWave x H j g n v) :
    ⟪u,v⟫_ℂ = (waveGram f g) ^ n := by
  calc
    ⟪u,v⟫_ℂ = ⟪ordinary x u,ordinary x v⟫_ℂ := (x.J.symm.inner_map_map u v).symm
    _ = _ := ?_
  rw [← (x.F.inner (ordinary x u) (ordinary x v)).tsum_eq, tsum_eq_single n]
  · rw [sectorInner_congr (show x.F.wave n (ordinary x u) =ᵐ[volume]
        productSector (fun _ => dilate c.length (mode H j f)) by
          filter_upwards [hu.2] with k hk using funext hk)
      (show x.F.wave n (ordinary x v) =ᵐ[volume]
        productSector (fun _ => dilate c.length (mode H j g)) by
          filter_upwards [hv.2] with k hk using funext hk), product_inner]
    simp only [dilate_pair (occupation_length_pos c), QG.Scalar.Evaporation.mode_pair, ite_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro m hm
    rw [sectorInner_congr (hu.1 m hm) EventuallyEq.rfl]
    simp [sectorInner]

private theorem norm_one_sub_pow_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormMulClass A] {z : A} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖1 - z ^ n‖ ≤ (n : ℝ) * ‖1 - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', show 1 - z * z ^ n = (1 - z) + z * (1 - z ^ n) by noncomm_ring]
    calc
      _ ≤ ‖1 - z‖ + ‖z * (1 - z ^ n)‖ := norm_add_le _ _
      _ ≤ ‖1 - z‖ + ‖1 - z ^ n‖ := by
        rw [norm_mul]
        exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (1 - z ^ n)) hz) _
      _ ≤ ‖1 - z‖ + (n : ℝ) * ‖1 - z‖ := add_le_add_right ih _
      _ = _ := by rw [Nat.cast_succ]; ring

private theorem twice_one_sub_re (z : ℂ) :
    2 * (1 - z.re) = 1 - ‖z‖ ^ 2 + ‖1 - z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_one, one_mul]
  rw [Complex.conj_re]
  ring

private theorem one_sub_re_pow_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    2 * (1 - (z ^ n).re) ≤ (n : ℝ) ^ 2 * (2 * (1 - z.re)) := by
  rcases n with _ | n
  · simp
  have hn : (1 : ℝ) ≤ (n.succ : ℝ) := by
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hq : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz)
  have hp : (0 : ℝ) ≤ 1 - (‖z‖ ^ 2) ^ n.succ :=
    sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
  have hb := norm_one_sub_pow_le (z := ‖z‖ ^ 2) (by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hz) n.succ
  have hnorm : (1 - ‖z ^ n.succ‖ ^ 2) ≤ ((n.succ : ℝ) ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [norm_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) hq)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_one_sub_pow_le hz n.succ)
  rw [mul_pow] at hs
  rw [twice_one_sub_re, twice_one_sub_re z, mul_add]
  exact add_le_add hnorm hs

theorem nWave_unit {f : Wave} {n : ℕ} {v : x.H.E}
    (hv : nWave x H j f n v) (hf : waveGram f f = 1) : ‖v‖ = 1 := by
  have ht := nWave_inner hv hv
  rw [hf, one_pow, inner_self_eq_norm_sq_to_K] at ht
  have he := congrArg Complex.re ht
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at he
  exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (he.trans (one_pow 2).symm)

/-- Replacing the radial wave costs at most the occupation times the
one-particle distance. Both columns use the same physical realization
and the same angular mode, with no change of phase. -/
theorem nWave_sub_norm_le {f g : Wave} {n : ℕ} {u v : x.H.E}
    (hu : nWave x H j f n u) (hv : nWave x H j g n v)
    (hf : waveGram f f = 1) (hg : waveGram g g = 1)
    (h₁ : ‖waveGram f g‖ ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (hb : 2 * (1 - (waveGram f g).re) ≤ e ^ 2) :
    ‖u - v‖ ≤ (n : ℝ) * e := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq (𝕜 := ℂ), nWave_inner hu hv, nWave_unit hu hf, nWave_unit hv hg,
    RCLike.re_to_complex, mul_pow]
  calc
    _ = 2 * (1 - ((waveGram f g) ^ n).re) := by ring
    _ ≤ (n : ℝ) ^ 2 * (2 * (1 - (waveGram f g).re)) := one_sub_re_pow_le h₁ n
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)


/-- The bound uses the actual radial Lebesgue L² norm and holds from the
vacuum sector through every occupied count. -/
theorem nWave_sub_norm_le_radial {f g : Wave} {n : ℕ} {u v : x.H.E}
    (hu : nWave x H j f n u) (hv : nWave x H j g n v)
    (hf : unitWave f) (hg : unitWave g) :
    ‖u - v‖ ≤ (n : ℝ) * ‖radialLp hf.1 - radialLp hg.1‖ := by
  have hunit {f : Wave} (h : unitWave f) : ‖radialLp h.1‖ = 1 := by
    have hh := (radialLp_inner h.1 h.1).trans h.2
    rw [inner_self_eq_norm_sq_to_K] at hh
    have hr := congrArg Complex.re hh
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hr
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hr.trans (one_pow 2).symm)
  refine nWave_sub_norm_le hu hv hf.2 hg.2 ?_ (norm_nonneg _) ?_
  · rw [← radialLp_inner hf.1 hg.1]
    simpa only [hunit hf, hunit hg, mul_one] using norm_inner_le_norm (radialLp hf.1) (radialLp hg.1)
  · rw [norm_sub_sq (𝕜 := ℂ), hunit hf, hunit hg, radialLp_inner hf.1 hg.1, RCLike.re_to_complex]
    linarith

end QG.Scalar.Records
