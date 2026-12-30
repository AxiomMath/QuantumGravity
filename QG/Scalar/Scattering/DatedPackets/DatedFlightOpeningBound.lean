import QG.Scalar.Scattering.Products.OrderedAnnular
import QG.Scalar.Scattering.DatedPackets.DatedFlightMark

/-! The opening on a low-momentum single, summed over shrinking dyadic annuli. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
private def datedFlight_lowAmplitude (ρ : ℝ) (g : Amp) : Amp :=
  {k : Space3 | ‖k‖ < ρ}.indicator g

private theorem datedFlight_lowAmplitude_valid (ρ : ℝ) {g : Amp} (hg : Amplitude g) :
    Amplitude (datedFlight_lowAmplitude ρ g) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hmeas : MeasurableSet {k : Space3 | ‖k‖ < ρ} :=
      measurableSet_lt measurable_norm measurable_const
    convert MemLp.indicator hmeas.nullMeasurableSet (hg.1 i) using 1
    funext k
    by_cases hk : ‖(k : Space3)‖ < ρ <;> simp [datedFlight_lowAmplitude, hk]
  · filter_upwards [hg.2] with k hk
    by_cases hb : ‖k‖ < ρ
    · simpa [datedFlight_lowAmplitude, hb] using hk
    · simpa [datedFlight_lowAmplitude, hb] using (screen_smul (0 : ℂ) hk)

private theorem datedFlight_lowAmplitude_tendsto {g : Amp} (hg : Amplitude g)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun m => normAmp (datedFlight_lowAmplitude (ρ m) g)) atTop (𝓝 0) := by
  let f (m : ℕ) := datedFlight_lowAmplitude (ρ m) g
  let density (v : Amp) (k : Space3) := ∑ i, conj (v k i) * v k i
  have hf (m : ℕ) : Amplitude (f m) := datedFlight_lowAmplitude_valid _ hg
  have hPair : Tendsto (fun m => pairAmp (f m) (f m)) atTop (𝓝 (0 : ℂ)) := by
    have h := tendsto_integral_of_dominated_convergence (fun k => ‖density g k‖)
      (F := fun m => density (f m)) (f := fun _ => (0 : ℂ))
      (fun m => (amplitude_integrable (hf m) (hf m)).aestronglyMeasurable)
      (amplitude_integrable hg hg).norm
      (fun m => .of_forall fun k => by
        by_cases hk : ‖k‖ < ρ m
        · simp [density, f, datedFlight_lowAmplitude, hk]
        · simp [density, f, datedFlight_lowAmplitude, hk])
      (by
        filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
        apply tendsto_const_nhds.congr'
        filter_upwards [hρ.eventually (Iio_mem_nhds (norm_pos_iff.mpr hk))] with m hm
        simp [density, f, datedFlight_lowAmplitude, not_lt_of_ge (show ρ m < ‖k‖ from hm).le])
    simpa only [density, pairAmp, integral_zero] using h
  simpa only [normAmp, f, Function.comp_def, Complex.zero_re, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp hPair)

private theorem datedFlight_opening_annular {c : Constants} {x : Realized c}
    (p : Packets x) {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ g : Amp, Amplitude g → inBand ((1/2) / L) (1 / L) g →
      ‖orderedOpening S T (p.single g)‖ ≤
        (2 * ‖orderedSplit S 1 1‖) * L ^ (-1 + η) * normAmp g := by
  let U := orderedSplit S 1 1
  let D := orderedOpening S T
  filter_upwards [cut_derivative_annular p A S B hF (1/2) 1 (by norm_num) (by norm_num) η hη,
    eventually_gt_atTop (0 : ℝ)] with L hL hpos g hg hband
  let d (f : Amp) := D (orderedShift S f)
  have hd (f : Amp) (hf : Amplitude f) (hbf : inBand ((1/2) / L) (1 / L) f) :
      ‖d f - 0‖ ≤ ‖U‖ * L ^ (-1 + η) * normAmp f := by
    have hcut := hL f hf hbf _ (cutLine_spec A S B hf).1
    rw [sub_zero]
    change ‖orderedOpening S T (orderedShift S f)‖ ≤ _
    rw [OrderedVertex.opening_cut p hT B hF hf, norm_smul, norm_neg, Complex.norm_I,
      one_mul, mul_assoc]
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hcut (norm_nonneg _))
  have hIg : Amplitude (Complex.I • g) := amplitude_smul _ hg
  have hIb : inBand ((1/2) / L) (1 / L) (Complex.I • g) := by
    filter_upwards [hband] with k hk hout
    simp only [Pi.smul_apply, hk hout, smul_zero]
  have hInorm : normAmp (Complex.I • g) = normAmp g := by
    rw [← ampLp_norm hIg, ampLp_smul _ hg, norm_smul, Complex.norm_I, one_mul, ampLp_norm hg]
  have hmark := (datedFlight_mark p S hF .both hIg).2
  have hgMark : (fun k i => datedFlightMark .both i * (Complex.I • g) k i) = g := by
    funext k i
    simp [datedFlightMark, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [hgMark] at hmark
  have hmap : markComplex .both d (Complex.I • g) =
      D (markComplex .both (orderedShift S) (Complex.I • g)) := by
    simp only [markComplex, markComponent, d, RCLike.real_smul_eq_coe_smul (K := ℂ),
      map_add, map_smul]
  have hzero : markComplex .both (fun _ => (0 : OrderedTensor x.H.E x.H.E))
      (Complex.I • g) = 0 := by simp [markComplex, markComponent]
  have h := markComplex_sub_le_inBand d (fun _ => 0) hd
    (mul_nonneg (norm_nonneg U) (Real.rpow_nonneg hpos.le _)) .both hIg hIb
  rw [hmap, hmark, hzero, sub_zero, hInorm, ← mul_assoc] at h
  exact h

/-- The annular opening estimate extends to the entire shrinking momentum ball. -/
theorem datedFlight_opening_bound {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H} (hT : OrderedVertex S A T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ g : Amp, Amplitude g → inBand 0 (1/L) g →
      ‖orderedOpening S T (p.single g)‖ ≤ L ^ (-1+ε) * normAmp g := by
  let η : ℝ := min (ε / 2) (1/2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hηneg : -1 + η < 0 := by linarith [min_le_right (ε / 2) (1/2 : ℝ)]
  have hmargin : 0 < ε - η := by linarith [min_le_left (ε / 2) (1/2 : ℝ)]
  let q := (2 : ℝ) ^ (-1 + η)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hηneg
  let K := 2 * ‖orderedSplit S 1 1‖
  let C := K * (1 - q)⁻¹
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp (datedFlight_opening_annular p hT B hF hη)
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hmargin).eventually_ge_atTop C] with L hL₀ hL hC g hg hband
  let s (m : ℕ) := (2 : ℝ) ^ m * L
  let ρ (m : ℕ) := 1 / s m
  have hs (m : ℕ) : 0 < s m := by dsimp only [s]; positivity
  have hs₀ (m : ℕ) : L₀ ≤ s m := by
    refine hL₀.trans ?_
    simpa only [one_mul, s] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)) hL.le
  have hρ (m : ℕ) : ρ (m+1) = (1/2) / s m := by
    dsimp only [ρ, s]
    rw [pow_succ, mul_right_comm, mul_comm _ (2 : ℝ), ← div_div]
  have hρmono (m : ℕ) : ρ (m+1) ≤ ρ m := by
    rw [hρ]
    exact div_le_div_of_nonneg_right (by norm_num) (hs m).le
  let f (m : ℕ) := datedFlight_lowAmplitude (ρ m) g
  let piece (m : ℕ) := f m - f (m+1)
  have hf (m : ℕ) : Amplitude (f m) := datedFlight_lowAmplitude_valid _ hg
  have hpiece (m : ℕ) : Amplitude (piece m) := amplitude_sub (hf m) (hf (m+1))
  have hpoint (m : ℕ) (k : Space3) :
      piece m k = if ρ (m+1) ≤ ‖k‖ ∧ ‖k‖ < ρ m then g k else 0 := by
    by_cases hk : ‖k‖ < ρ m
    · by_cases hk' : ‖k‖ < ρ (m+1)
      · simp [piece, f, datedFlight_lowAmplitude, hk, hk', not_le_of_gt hk']
      · simp [piece, f, datedFlight_lowAmplitude, hk, hk', le_of_not_gt hk']
    · have hk' : ¬ ‖k‖ < ρ (m+1) := fun h => hk (h.trans_le (hρmono m))
      simp [piece, f, datedFlight_lowAmplitude, hk, hk']
  have hpieceBand (m : ℕ) : inBand ((1/2) / s m) (1 / s m) (piece m) := by
    refine .of_forall fun k hk => ?_
    rw [hpoint, ite_eq_right]
    exact fun h => hk ⟨by rw [← hρ]; exact h.1, h.2.le⟩
  have hnorm (m : ℕ) : normAmp (piece m) ≤ normAmp g := by
    rw [← ampLp_norm (hpiece m), ← ampLp_norm hg]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [frameRep_ampLp (hpiece m), frameRep_ampLp hg] with k hk hkg
    rw [hpoint] at hk
    by_cases hb : ρ (m+1) ≤ ‖k‖ ∧ ‖k‖ < ρ m
    · rw [ite_eq_left hb, ← hkg] at hk
      have he : ampLp (piece m) k = ampLp g k := PiLp.ext fun i => congrFun hk i
      rw [he]
    · rw [ite_eq_right hb] at hk
      have he : ampLp (piece m) k = 0 := PiLp.ext fun i => congrFun hk i
      rw [he, norm_zero]
      exact norm_nonneg _
  let D := orderedOpening S T
  let z (m : ℕ) := D (p.single (f m))
  have hp (m : ℕ) : s m ^ (-1+η) = L ^ (-1+η) * q^m := by
    dsimp only [s, q]
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [Real.mul_rpow (pow_nonneg htwo m) hL.le, ← Real.rpow_natCast_mul htwo,
      mul_comm (m : ℝ) (-1+η), Real.rpow_mul_natCast htwo, mul_comm]
  have hstep (m : ℕ) :
      dist (z m) (z (m+1)) ≤ K * L ^ (-1+η) * normAmp g * q^m := by
    have ha := h₀ (s m) (hs₀ m) (piece m) (hpiece m) (hpieceBand m)
    calc
      _ = ‖D (p.single (piece m))‖ := by
        simp only [z, piece, dist_eq_norm, single_sub p (hf m) (hf (m+1)), map_sub]
      _ ≤ K * s m ^ (-1+η) * normAmp (piece m) := ha
      _ ≤ K * s m ^ (-1+η) * normAmp g :=
        mul_le_mul_of_nonneg_left (hnorm m) (mul_nonneg hK (Real.rpow_nonneg (hs m).le _))
      _ = _ := by rw [hp]; ring
  have hgeom (m : ℕ) : (∑ i ∈ Finset.range m, q ^ i) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq₀ hq₁]
    exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun i _ => pow_nonneg hq₀ i)
  have hbound (m : ℕ) :
      dist (z 0) (z m) ≤ K * L ^ (-1+η) * normAmp g * (1 - q)⁻¹ := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, K * L ^ (-1+η) * normAmp g * q^i :=
        dist_le_range_sum_of_dist_le m (fun {_} _ => hstep _)
      _ = K * L ^ (-1+η) * normAmp g * (∑ i ∈ Finset.range m, q^i) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom m)
        (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hL.le _)) (Real.sqrt_nonneg _))
  have hsLim : Tendsto s atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hL
  have hρLim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsLim
  have hsingle : Tendsto (fun m => p.single (f m)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [single_norm p (hf _), f, Function.comp_def] using
      (datedFlight_lowAmplitude_tendsto hg hρLim)
  have hzLim : Tendsto z atTop (𝓝 0) := by
    simpa only [z, Function.comp_def, map_zero] using (D.continuous.tendsto 0).comp hsingle
  have hdist : Tendsto (fun m => dist (z 0) (z m)) atTop (𝓝 ‖z 0‖) := by
    simpa only [dist_zero_right] using tendsto_const_nhds.dist hzLim
  have hfirst : p.single (f 0) = p.single g := by
    apply (single_eq_iff p (hf 0) hg).mpr
    have hnull : ∀ᵐ k ∂(volume : Measure Space3), ‖k‖ ≠ 1 / L := by
      rw [ae_iff]
      simp only [not_not]
      rw [show {k : Space3 | ‖k‖ = 1 / L} = Metric.sphere 0 (1/L) by
        ext k; simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]]
      exact (volume : Measure Space3).addHaar_sphere 0 (1/L)
    have hρ₀ : ρ 0 = 1 / L := by simp only [ρ, s, pow_zero, one_mul]
    filter_upwards [hnull, hband] with k hk hbk
    change datedFlight_lowAmplitude (ρ 0) g k = g k
    rw [hρ₀]
    by_cases hb : ‖k‖ < 1 / L
    · exact indicator_of_mem (show k ∈ {x : Space3 | ‖x‖ < 1/L} from hb) g
    · have hout : ‖k‖ ∉ Icc 0 (1 / L) := fun h => hb (lt_of_le_of_ne h.2 hk)
      rw [datedFlight_lowAmplitude, indicator_of_notMem (show k ∉ {x : Space3 | ‖x‖ < 1/L} from hb), hbk hout]
  calc
    ‖orderedOpening S T (p.single g)‖ = ‖z 0‖ := by simp only [z, D, hfirst]
    _ ≤ K * L ^ (-1+η) * normAmp g * (1 - q)⁻¹ := le_of_tendsto hdist (.of_forall hbound)
    _ = (C * L ^ (-1+η)) * normAmp g := by dsimp only [C]; ring
    _ ≤ (L ^ (ε-η) * L ^ (-1+η)) * normAmp g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL.le _))
        (Real.sqrt_nonneg _)
    _ = L ^ (-1+ε) * normAmp g := by
      rw [← Real.rpow_add hL, show ε-η+(-1+η) = -1+ε by ring]

end QG.Scalar.Scattering
