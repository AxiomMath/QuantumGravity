import QG.Scalar.Scattering.Products.SingleRange
import QG.Boson.Cylinder
import QG.Boson.Diagonal
import QG.Boson.Labels
import QG.Boson.LegActions

/-! Exact compact four-momentum tests of the dilated one-particle pole. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange

private theorem fock_charge_bounded_wave {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {ψ : Four → ℂ} (hψ : IsBoundedBorel ψ) (v : H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, F.wave n (F.charge.bounded ψ v) k = ψ (freeTotal hbar k) • F.wave n v k := by
  classical
  let S : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  let q (i : Boson.WaveIndex) (k : Shell i.1) := freeTotal hbar k
  have hq (i : Boson.WaveIndex) : Measurable (q i) := (Boson.ShellObservable.charge hbar).measurable i.1
  have hP (B : Set Four) (hB : MeasurableSet B) (w : H.E) (i : Boson.WaveIndex) :
      ∀ᵐ k ∂Boson.waveMeasure i,
        S.coordinate i (F.charge.P B w) k = if q i k ∈ B then S.coordinate i w k else 0 := by
    filter_upwards [F.particles B hB i.1 w, S.coordinate_ae i (F.charge.P B w),
      S.coordinate_ae i w] with k hWave hCut hInput
    rw [hCut, hInput]
    change F.wave i.1 (F.charge.P B w) k i.2 =
      if freeTotal hbar k ∈ B then F.wave i.1 w k i.2 else 0
    rw [hWave]
    split <;> rfl
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hP hψ v ⟨n, i⟩,
    S.coordinate_ae ⟨n, i⟩ (F.charge.bounded ψ v), S.coordinate_ae ⟨n, i⟩ v] with k hm hu hv
  exact hu.symm.trans (hm.trans (congrArg (ψ (freeTotal hbar k) * ·) hv))

private theorem amplitude_bounded_smul {a : Space3 → ℂ} {g : Amp}
    (ha : IsBoundedBorel a) (hg : Amplitude g) : Amplitude (fun k => a k • g k) := by
  exact ⟨fun i => Recognition.bbTimes ha (hg.1 i),
    hg.2.mono fun k hk => Boson.screen_smul (a k) hk⟩

variable {c : Constants} {x : Realized c}

theorem single_bounded_charge (p : Packets x) {ψ : Four → ℂ} (hψ : IsBoundedBorel ψ)
    {g : Amp} (hg : Amplitude g) :
    x.F.charge.bounded ψ (p.single g) = p.single (fun k => ψ (c.hbar • nullVec k) • g k) := by
  have hNull : Continuous nullVec := continuous_norm.prodMk continuous_id
  have hAmplitude : Amplitude (fun k => ψ (c.hbar • nullVec k) • g k) :=
    amplitude_bounded_smul (Boson.bb_comp hψ ((continuous_const_smul c.hbar).comp hNull).measurable) hg
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [fock_charge_bounded_wave x.F hψ (p.single g) 1,
      single_wave p hg, single_wave p hAmplitude] with k hCharge hInput hOutput
    rw [hCharge, hInput, hOutput]
    funext i
    simp [oneBody, freeTotal, nullVec]
  · filter_upwards [fock_charge_bounded_wave x.F hψ (p.single g) n,
      single_wave_others p hg n hn, single_wave_others p hAmplitude n hn] with k hCharge hInput hOutput
    change x.F.wave n (p.single g) k = 0 at hInput
    change x.F.wave n (p.single (fun k => ψ (c.hbar • nullVec k) • g k)) k = 0 at hOutput
    rw [hCharge, hInput, smul_zero, hOutput]

theorem pole_single_test (p : Packets x) (f g : Slice) (χ : Four → ℂ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {L : ℝ} (hL : 0 < L) :
    ⟪((-Complex.I * c.hbar) : ℂ) • p.single (dilate L (amplitude c.hbar (0,f))),
      x.F.charge.bounded (fun q => χ ((L/c.hbar) • q))
        (((-Complex.I * c.hbar) : ℂ) • p.single (dilate L (amplitude c.hbar (0,g))))⟫_ℂ =
      (c.hbar/2 : ℝ) * ∫ k, χ (nullVec k) *
        (∑ i, conj (fourierSlice f k i) * fourierSlice g k i) / ‖k‖ := by
  let a : ℂ := -Complex.I * c.hbar
  let f₀ := amplitude c.hbar (0,f)
  let g₀ := amplitude c.hbar (0,g)
  let gχ : Amp := fun k => χ (nullVec k) • g₀ k
  let ψ (q : Four) := χ ((L/c.hbar) • q)
  obtain ⟨C, hC⟩ := hχ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hχB : IsBoundedBorel χ := ⟨hχ.measurable, C, fun q => hC (Set.mem_range_self q)⟩
  have hψ : IsBoundedBorel ψ := Boson.bb_comp hχB (measurable_const_smul (L/c.hbar))
  have hNull : Continuous nullVec := continuous_norm.prodMk continuous_id
  have hf₀ : Amplitude f₀ := Boson.amplitude_valid c.quantum _
  have hg₀ : Amplitude g₀ := Boson.amplitude_valid c.quantum _
  have hgχ : Amplitude gχ := amplitude_bounded_smul (Boson.bb_comp hχB hNull.measurable) hg₀
  have hTest (k : Space3) : ψ (c.hbar • nullVec k) = χ (nullVec (L • k)) := by
    have hScale : nullVec (L • k) = L • nullVec k := by
      simp only [nullVec, Prod.smul_mk, norm_smul, Real.norm_of_nonneg hL.le, smul_eq_mul]
    change χ ((L/c.hbar) • (c.hbar • nullVec k)) = _
    rw [smul_smul, div_mul_cancel₀ _ c.quantum.ne', hScale]
  have hDilation : (fun k => ψ (c.hbar • nullVec k) • dilate L g₀ k) = dilate L gχ := by
    funext k i
    simp only [Pi.smul_apply, smul_eq_mul, hTest, dilate, gχ]
    ring
  change ⟪a • p.single (dilate L f₀), x.F.charge.bounded ψ (a • p.single (dilate L g₀))⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right,
    single_bounded_charge p hψ (Boson.dilate_valid hL hg₀), hDilation,
    single_inner p (Boson.dilate_valid hL hf₀) (Boson.dilate_valid hL hgχ), Boson.dilate_pair hL]
  have ha : conj a * a = ((c.hbar^2 : ℝ) : ℂ) := by
    simp only [a, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [show Complex.I * (c.hbar : ℂ) * (-Complex.I * c.hbar) =
      -(Complex.I * Complex.I) * (c.hbar : ℂ)^2 by ring,
      Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_pow]
  rw [← mul_assoc, ha, pairAmp, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  have hk₀ : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hk₀] with k hk
  simp only [gχ, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let r := Real.sqrt (2 * c.hbar * ‖k‖)
  have hDen : (r : ℂ) * (r : ℂ) = 2 * (c.hbar : ℂ) * (‖k‖ : ℂ) := by
    have hNonneg : 0 ≤ 2 * c.hbar * ‖k‖ := mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) (norm_nonneg k)
    exact_mod_cast (show r * r = 2 * c.hbar * ‖k‖ from Real.mul_self_sqrt hNonneg)
  have hMomentum (s : Slice) : amplitude c.hbar (0,s) k i =
      (Complex.I * fourierSlice s k i) / (r : ℂ) := by
    simp [amplitude, Boson.fourierSlice_zero, r]
  simp only [f₀, g₀, hMomentum, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  calc
    _ = (((c.hbar^2 : ℝ) : ℂ) * (-(Complex.I * Complex.I)) *
        (χ (nullVec k) * (conj (fourierSlice f k i) * fourierSlice g k i))) / ((r : ℂ) * (r : ℂ)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [Complex.I_mul_I, neg_neg, mul_one, hDen]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne',
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne']

end QG.Scalar.Scattering
