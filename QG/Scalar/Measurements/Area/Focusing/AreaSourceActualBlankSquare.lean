import QG.Scalar.Measurements.Area.Focusing.AreaSourceSourced
import QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms

/-! The actual sourced readout with the assigned physical blank. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c}

private theorem finite_occupation_number {H : Hilbert} (S : Sectors H)
    {v : H.E} (hv : ∀ n > 2, S.wave n v =ᵐ[volume] 0) :
    ∃ z, Graph ((S.fock c.hbar).number.power 1) v z := by
  let p (t : ℝ) : ℂ := if t ∈ Icc (0 : ℝ) 2 then ((1+t : ℝ) : ℂ) else 0
  have hp : IsBoundedBorel p := by
    refine ⟨?_, 3, fun t => ?_⟩
    · exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
    · by_cases ht : t ∈ Icc (0 : ℝ) 2
      · rw [show p t = ((1+t : ℝ) : ℂ) from ite_eq_left ht, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      · rw [show p t = 0 from ite_eq_right ht, norm_zero]
        norm_num
  refine ⟨(S.fock c.hbar).number.bounded p v, ?_⟩
  rw [Spectrum.power, S.number_graph (by fun_prop)]
  intro n
  have hh := ShellObservable.number.spectral_bounded S hp n v
  by_cases hn : n ≤ 2
  · have hn' : (n : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by positivity, by exact_mod_cast hn⟩
    change ∀ᵐ k ∂volume, S.wave n ((ShellObservable.number.spectral S).bounded p v) k =
      Complex.ofReal ((1 + (n : ℝ)) ^ (1 : ℝ)) • S.wave n v k
    simpa only [p, ShellObservable.number, ite_eq_left hn', Real.rpow_one] using hh
  · filter_upwards [hh, hv n (Nat.lt_of_not_ge hn)] with k hk hZero
    change S.wave n ((ShellObservable.number.spectral S).bounded p v) k = _
    rw [hk, hZero, Pi.zero_apply, smul_zero, smul_zero]

/-- The assigned physical blank is in the maximal spectral square for every valid amplitude. -/
theorem areaSource_physical_blank_square_of_assigned (w : Field x) {factors : Factors x}
    (hAssigned : Assigned x factors) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) {f : Amp} (hf : Amplitude f) :
    x.o ∈ ((w.Φ f).mult (fun v : ℝ => ((v^2 : ℝ) : ℂ))).domain := by
  obtain ⟨u, q, _, hu, _, hq, hFirst⟩ :=
    Fields.rareReturn_opening_stone_column hAssigned w a S b hBoundary hf
  let v := (-Complex.I) • u + ((-1 / c.hbar : ℝ) : ℂ) • q
  have hv (n : ℕ) (hn : 2 < n) : S.wave n v =ᵐ[volume] 0 := by
    filter_upwards [S.wave_add n ((-Complex.I) • u) (((-1 / c.hbar : ℝ) : ℂ) • q),
      S.wave_smul n (-Complex.I) u, S.wave_smul n ((-1 / c.hbar : ℝ) : ℂ) q,
      hu n (by omega), hq n (by omega)] with k hAdd hU hQ hu₀ hq₀
    simpa only [v, Pi.add_apply, Pi.smul_apply, hU, hQ, hu₀, hq₀, Pi.zero_apply, smul_zero, add_zero] using hAdd
  obtain ⟨z, hz⟩ := finite_occupation_number (c := c) S hv
  obtain ⟨y, hy⟩ := cut_graph_of_first_number S a b hf hz
  have hSecond := (Fields.field_graph x a S b hBoundary w hf freqMeas v y).mp hy
  have he : freq * freq = (fun v : ℝ => ((v^2 : ℝ) : ℂ)) := by
    funext v
    change (v : ℂ) * (v : ℂ) = _
    rw [← Complex.ofReal_mul, ← pow_two]
  rw [← he]
  exact ((QG.Spectral.graphProduct freqMeas freqMeas hFirst).mp hSecond).choose

/-- The exact source predicate on the assigned shear installation uses the bare probes of the constructed window. -/
theorem areaSource_sourced_of_assigned {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} {Y : Profile} {S : Set Species}
    (F : QG.Canonical.Null.FlatInverse e H I) (w : Field x)
    (hY : smoothList Y I.range) (hS : chosen S Y) {factors : Factors x}
    (hAssigned : Assigned x factors) (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b) : Sourced w I S Y F.test := by
  obtain ⟨A⟩ := exists_areaSourceWindow hY
  obtain ⟨δ₀, hδ₀, hCut⟩ := exists_areaSource_windowCutoff A
  refine areaSource_sourced_of_square_domain F w A hY hS hδ₀ hCut ?_
  intro L hL δ hδ j _ t ht
  have hEnds := (lt_min_iff.mp (hδ.2.trans hCut)).2
  exact areaSource_physical_blank_square_of_assigned w hAssigned a T b hBoundary
    (areaProbe_flatInverse_amplitude F A hL hδ.1 (lt_min_iff.mp hEnds).1 (lt_min_iff.mp hEnds).2 ht j)

end QG.Scalar.Laboratory
