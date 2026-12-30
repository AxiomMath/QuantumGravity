import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Boson.Propagation
import Mathlib.Analysis.Calculus.MeanValue

/-! The signed intertwining comparison that converts a generator difference
    on an ideal moving column to a time-dependent clock error. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Recognition QG.Spectral
open private movingUnitaryLimit from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private orbit_graph group_zero from QG.Boson.Propagation

private theorem response_stone_group {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (s t : ℝ) (v : H.E) : U s (U t v) = U (s + t) v := by
  simp_rw [hU.1]
  change A.bounded (wave s) (A.bounded (wave t) v) = A.bounded (wave (s + t)) v
  rw [boundedMul _ (waveBB s) (waveBB t), waveAdd]

private theorem response_stone_continuous {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (v : H.E) : Continuous (fun t => U t v) := by
  simp_rw [hU.1]
  exact continuousBoundedOrbit A v (f := wave)
    (by unfold Function.uncurry wave; fun_prop) zero_le_one fun t e => (waveNorm t e).le

private theorem response_moving_clock_deriv {H : Hilbert} (U : ℝ → Unitary H H)
    {f : ℝ → H.E} {s : ℝ} {v' d : H.E}
    (hU : ∀ z, ContinuousAt (fun q => U q z) s)
    (hf : HasDerivAt f v' s) (hd : HasDerivAt (fun q => U q (f s)) d s) :
    HasDerivAt (fun q => U q (f q)) (d + U s v') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hd ⊢
  have hshift : Tendsto (fun q : ℝ => s + q) (𝓝[≠] (0 : ℝ)) (𝓝 s) := by
    have hc : Continuous (fun q : ℝ => s + q) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hm := movingUnitaryLimit (U := fun q => U (s + q)) (V := U s) hf
    ((hU v').tendsto.comp hshift)
  refine (hd.add hm).congr ?_
  intro q
  rw [map_real_smul (U (s + q)) (U (s + q)).continuous, map_sub, ← smul_add, add_comm,
    sub_add_sub_cancel]

/-- On the signed interval of length `|t|`, a generator comparison on the
    ideal moving column bounds the exact intertwined unitary difference.
    The two generators may be unbounded. The comparison uses their maximal
    graph values and has no domain requirement on the exact outgoing column. -/
theorem response_stone_wait_comparison {H K : Hilbert} {A : Spectrum H} {B : Spectrum K}
    {U : ℝ → Unitary H H} {V : ℝ → Unitary K K}
    (hU : Stone A U) (hV : Stone B V) (J : Unitary K H) {v v' : K.E}
    (hv : Graph B.operator v v') (t : ℝ) {M : ℝ}
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a : H.E, Graph A.operator (J (V (t * s) v)) a ∧
      ‖J (V (t * s) v') - a‖ ≤ M) :
    ‖J (V t v) - U t (J v)‖ ≤ |t| * M := by
  let F (s : ℝ) := U (t - t * s) (J (V (t * s) v))
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ |t| * M := by
    obtain ⟨a, ha, hGap'⟩ := hGap s hs
    have hLin : HasDerivAt (fun q : ℝ => t * q) t s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
    have hLin' : HasDerivAt (fun q : ℝ => t - t * q) (-t) s := hLin.const_sub t
    have hV' := (orbit_graph hV (response_stone_group hV) hv (t * s)).1.scomp s hLin
    let JL := J.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hJV := JL.hasFDerivAt.comp_hasDerivAt s hV'
    have hU' := (orbit_graph hU (response_stone_group hU) ha (t - t * s)).1.scomp s hLin'
    have hCont (z : H.E) : ContinuousAt (fun q => U (t - t * q) z) s :=
      ((response_stone_continuous hU z).comp (by fun_prop)).continuousAt
    have hd := response_moving_clock_deriv (fun q => U (t - t * q)) hCont hJV hU'
    refine ⟨t • (Complex.I • U (t - t * s) (J (V (t * s) v') - a)), ?_, ?_⟩
    · change HasDerivAt F ((-t) • (Complex.I • U (t - t * s) a) +
        U (t - t * s) (J (t • (Complex.I • V (t * s) v')))) s at hd
      convert hd using 1
      rw [map_real_smul J J.continuous, map_real_smul (U _) (U _).continuous,
        map_smul, map_smul, map_sub, smul_sub, smul_sub, neg_smul]
      abel
    · rw [norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul,
        LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hGap' (abs_nonneg _)
  have hBound : ‖F 1 - F 0‖ ≤ |t| * M :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := deriv F)
      (fun s hs => (hD s hs).choose_spec.1.deriv ▸ (hD s hs).choose_spec.1.hasDerivWithinAt)
      (fun s hs => by
        obtain ⟨d, hd, hn⟩ := hD s (Ico_subset_Icc_self hs)
        rwa [hd.deriv])
  simpa only [F, mul_one, mul_zero, sub_self, sub_zero, group_zero (response_stone_group hU),
    group_zero (response_stone_group hV)] using hBound

/-- A generator comparison against ideal free flight in the cut frame
    yields the signed clock comparison in that same frame. The physical
    phase convention contributes the exact factor `1 / c.hbar`. -/
theorem response_cut_wait_comparison {c : Constants} (x : Realized c) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') (t : ℝ) {M : ℝ}
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.D.energy.operator (x.J (x.F.free (t * s) v)) a ∧
      ‖x.J (x.F.free (t * s) v') - a‖ ≤ M) :
    ‖x.F.free t v - x.J.symm (x.wait t (x.J v))‖ ≤ |t| / c.hbar * M := by
  let U (s : ℝ) := x.wait (-c.hbar * s)
  let V (s : ℝ) := unitaryPhase x.F.energy (waveBB s)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hPhase (s : ℝ) : forward c.hbar (-c.hbar * s) = wave s := by
    rw [waveForward c.quantum]
    congr 1
    ring
  have hU : Stone x.D.energy U := by
    apply stoneOfGroup
    intro s u
    change x.wait (-c.hbar * s) u = _
    rw [Realized.wait, x.D.wait, hPhase]
  have hV : Stone x.F.energy V := stoneOfGroup _ fun _ _ => rfl
  have hFlight (s : ℝ) (u : x.H.E) : V s u = x.F.free (-c.hbar * s) u := by
    change x.F.energy.bounded (wave s) u = x.F.energy.bounded (forward c.hbar (-c.hbar * s)) u
    rw [hPhase]
  let τ := -t / c.hbar
  have hTime (s : ℝ) : -c.hbar * (τ * s) = t * s := by
    dsimp only [τ]
    field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hGap' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ a : x.H.E,
      Graph x.D.energy.operator (x.J (V (τ * s) v)) a ∧
      ‖x.J (V (τ * s) v') - a‖ ≤ M := by
    simpa only [hFlight, hTime] using hGap s hs
  have h := response_stone_wait_comparison hU hV x.J hv τ hGap'
  change ‖x.J (V τ v) - x.wait (-c.hbar * τ) (x.J v)‖ ≤ |τ| * M at h
  rw [hFlight, hEnd] at h
  calc
    _ = ‖x.J (x.F.free t v) - x.wait t (x.J v)‖ := by
      rw [← (x.J.norm_map (x.F.free t v - x.J.symm (x.wait t (x.J v)))), map_sub,
        LinearIsometryEquiv.apply_symm_apply]
    _ ≤ _ := by simpa only [τ, abs_div, abs_neg, abs_of_pos c.quantum] using h

end QG.Scalar.Fields
