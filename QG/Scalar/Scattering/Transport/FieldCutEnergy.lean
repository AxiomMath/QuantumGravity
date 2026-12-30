import QG.Scalar.Scattering.Transport.FieldPlacement
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Uniform free-energy truncation on the finite cut-phase families. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c}

/-- Each spin component has a single Lebesgue-`L²` majorant for every time. -/
theorem FieldCutPhase.majorant {n k : ℕ} {f : ℝ → Sector k}
    (hf : FieldCutPhase c n f) (s : Spins k) :
    ∃ d : Shell k → ℝ, MemLp d 2 volume ∧ ∀ t, ∀ᵐ q ∂volume, ‖f t q s‖ ≤ d q := by
  obtain ⟨a, ha, _, hw⟩ := hf
  refine ⟨fun q => ∑ p, ‖a p q s‖, memLp_finsetSum Finset.univ (fun p _ => (ha p s).norm),
    fun t => ?_⟩
  filter_upwards [hw t] with q hq
  rw [show f t q s = ∑ p, signedPhaseFactor c p t q * a p q s from congrFun hq s]
  simpa only [norm_mul, signedPhaseFactor_norm, one_mul] using
    norm_sum_le (Finset.univ : Finset (SignedPhasePartition k))
      (fun p => signedPhaseFactor c p t q * a p q s)

/-- A free-energy spectral projection cuts the coefficients of the same partitions. -/
theorem FieldCutPhase.energyCut {n k : ℕ} {v : ℝ → x.H.E}
    (hf : FieldCutPhase c n (fun t => x.F.wave k (v t))) {E : Set ℝ} (hE : MeasurableSet E) :
    FieldCutPhase c n (fun t => x.F.wave k (x.F.energy.P E (v t))) := by
  classical
  obtain ⟨a, ha, hz, hw⟩ := hf
  let A : Set (Shell k) := (fun q => (freeTotal c.hbar q).1) ⁻¹' E
  have hA : MeasurableSet A :=
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable k)) hE
  refine ⟨fun p => A.indicator (a p), ?_, ?_, fun t => ?_⟩
  · intro p s
    convert (ha p s).indicator hA.nullMeasurableSet using 1
    funext q
    by_cases hq : q ∈ A <;> simp [hq]
  · intro p hp
    change A.indicator (a p) = 0
    rw [hz p hp]
    funext q
    by_cases hq : q ∈ A <;> simp [hq]
  · filter_upwards [energy_wave x hE k (v t), hw t] with q hq hphase
    by_cases h : q ∈ A
    · change (freeTotal c.hbar q).1 ∈ E at h
      rw [hq, ite_eq_left h, hphase]
      funext s
      simp only [signedPhaseSector, indicator_of_mem (show q ∈ A from h)]
    · have h' : (freeTotal c.hbar q).1 ∉ E := h
      rw [hq, ite_eq_right h']
      funext s
      simp only [signedPhaseSector, indicator_of_notMem h, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]

/-- A free-energy cut preserves the same occupation bound. -/
theorem finiteCount_energyCut {N : ℕ} {v : x.H.E} (hv : finiteCount x N v)
    {E : Set ℝ} (hE : MeasurableSet E) :
    finiteCount x N (x.F.energy.P E v) := by
  apply (finiteCount_iff N _).mpr
  intro k hk
  filter_upwards [energy_wave x hE k v, (finiteCount_iff N v).mp hv k hk] with q hcut hzero
  change x.F.wave k v q = 0 at hzero
  simp [hcut, hzero]

private theorem finiteCount_norm_sq_le_integrals {N : ℕ} {v : x.H.E} (hv : finiteCount x N v)
    (D : ∀ k, Shell k → ℝ) (hD : ∀ k, Integrable (D k))
    (hmajor : ∀ k, ∀ᵐ q ∂volume, (∑ s, ‖x.F.wave k v q s‖ ^ 2) ≤ D k q) :
    ‖v‖ ^ 2 ≤ ∑ k ∈ Finset.range (N+1), ∫ q, D k q := by
  rw [← (fock_sector_diagonal_hasSum x.F v).tsum_eq,
    tsum_eq_sum (s := Finset.range (N+1))]
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [sectorInner_diag_re]
    exact integral_mono_ae (integrable_finsetSum _ fun s _ =>
      ((x.F.valid k v).1 s).integrable_norm_pow (by decide)) (hD k) (hmajor k)
  · intro k hk
    have hw := (finiteCount_iff N v).mp hv k (by
      simpa only [Finset.mem_range, not_lt, Nat.add_one_le_iff] using hk)
    rw [sectorInner_congr hw hw]
    simp [sectorInner]

private theorem cutEnergy_tail_tendsto (k : ℕ) {D : Shell k → ℝ} (hD : Integrable D) :
    Tendsto (fun L : ℝ => ∫ q, ((fun q : Shell k => (freeTotal c.hbar q).1) ⁻¹' Ioi L).indicator D q)
      atTop (𝓝 0) := by
  let A (L : ℝ) : Set (Shell k) := (fun q => (freeTotal c.hbar q).1) ⁻¹' Ioi L
  have hA (L : ℝ) : MeasurableSet (A L) :=
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable k)) measurableSet_Ioi
  have h := tendsto_integral_filter_of_dominated_convergence (fun q => ‖D q‖)
    (Eventually.of_forall fun L => hD.aestronglyMeasurable.indicator (hA L))
    (Eventually.of_forall fun L => ae_of_all _ fun q => by
      by_cases hq : q ∈ A L <;> simp [hq])
    hD.norm
    (ae_of_all _ fun q => tendsto_const_nhds.congr'
      ((eventually_ge_atTop (freeTotal c.hbar q).1).mono fun L hL =>
        (indicator_of_notMem (show q ∉ A L from not_lt_of_ge hL) D).symm))
  simpa only [integral_zero] using h

/-- At fixed occupation bound the cut-phase family is bounded and its
high-energy tail tends to zero uniformly in time in physical Fock norm. -/
theorem fieldCutPhase_uniform_energy {n : ℕ} (v : ℝ → x.H.E)
    (hv : ∀ t, finiteCount x (2*n) (v t))
    (hp : ∀ k, FieldCutPhase c n (fun t => x.F.wave k (v t))) :
    (∃ C : ℝ, ∀ t, ‖v t‖ ≤ C) ∧
      ∀ ε > 0, ∃ L > 0, ∀ t, ‖v t - x.F.energy.P (Iic L) (v t)‖ < ε := by
  classical
  choose d hd hmajor using fun (k : ℕ) (s : Spins k) => (hp k).majorant s
  let D (k : ℕ) (q : Shell k) := ∑ s, ‖d k s q‖ ^ 2
  have hD (k : ℕ) : Integrable (D k) :=
    integrable_finsetSum _ fun s _ => (hd k s).integrable_norm_pow (by decide)
  have hdensity (t : ℝ) (k : ℕ) : ∀ᵐ q ∂volume, (∑ s, ‖x.F.wave k (v t) q s‖ ^ 2) ≤ D k q := by
    filter_upwards [ae_all_iff.mpr (fun s => hmajor k s t)] with q hq
    exact Finset.sum_le_sum fun s _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hq s).trans (le_abs_self _)) 2
  refine ⟨⟨Real.sqrt (∑ k ∈ Finset.range (2*n+1), ∫ q, D k q), fun t =>
    Real.le_sqrt_of_sq_le (finiteCount_norm_sq_le_integrals (hv t) D hD (hdensity t))⟩, ?_⟩
  intro ε hε
  let A (L : ℝ) (k : ℕ) : Set (Shell k) := (fun q => (freeTotal c.hbar q).1) ⁻¹' Ioi L
  have hA (L : ℝ) (k : ℕ) : MeasurableSet (A L k) :=
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable k)) measurableSet_Ioi
  have htail : Tendsto (fun L => ∑ k ∈ Finset.range (2*n+1), ∫ q, (A L k).indicator (D k) q)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (2*n+1)) (fun k _ => cutEnergy_tail_tendsto (c := c) k (hD k))
  obtain ⟨L, hL, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually_lt_const (sq_pos_of_pos hε))).exists
  refine ⟨L, hL, fun t => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (?_ : _ < ε ^ 2)⟩
  let u := v t - x.F.energy.P (Iic L) (v t)
  have hu : finiteCount x (2*n) u := by
    unfold u finiteCount
    rw [map_sub, hv t, finiteCount_energyCut (hv t) measurableSet_Iic]
  apply (finiteCount_norm_sq_le_integrals hu (fun k => (A L k).indicator (D k))
    (fun k => (hD k).indicator (hA L k)) ?_).trans_lt hsmall
  intro k
  filter_upwards [fock_wave_sub x.F k (v t) (x.F.energy.P (Iic L) (v t)),
    energy_wave x (measurableSet_Iic (a := L)) k (v t), hdensity t k] with q hq hcut hdom
  change x.F.wave k u q = _ at hq
  rw [hq, Pi.sub_apply, hcut]
  by_cases h : (freeTotal c.hbar q).1 ≤ L
  · simp [h, show q ∉ A L k from not_lt_of_ge h]
  · simpa only [mem_Iic, ite_eq_right h, sub_zero,
      indicator_of_mem (show q ∈ A L k from lt_of_not_ge h)] using hdom

/-- It suffices to test placement escape on uniformly bounded cut-phase
families in a single positive free-energy spectral interval. -/
theorem FieldCutEscape.of_energy {U : Unitary x.H x.H}
    (h : ∀ n ≥ 2, ∀ v : ℝ → x.H.E, (∀ t, finiteCount x (2*n) (v t)) →
      (∀ k, FieldCutPhase c n (fun t => x.F.wave k (v t))) →
      ∀ L > (0 : ℝ), (∀ t, x.F.energy.P (Iic L) (v t) = v t) →
      (∃ C : ℝ, ∀ t, ‖v t‖ ≤ C) →
      ∀ out, Tendsto (fun t => U (v t) - v t) (times out) (𝓝 0)) :
    FieldCutEscape x U := by
  intro n hn v hv hp out
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L, hL, htail⟩ := (fieldCutPhase_uniform_energy v hv hp).2 (ε/3) (by positivity)
  let w (t : ℝ) := x.F.energy.P (Iic L) (v t)
  have hwCount (t : ℝ) : finiteCount x (2*n) (w t) :=
    finiteCount_energyCut (hv t) measurableSet_Iic
  have hwPhase (k : ℕ) : FieldCutPhase c n (fun t => x.F.wave k (w t)) :=
    (hp k).energyCut measurableSet_Iic
  have hwEnergy (t : ℝ) : x.F.energy.P (Iic L) (w t) = w t := by
    change (x.F.energy.P (Iic L) * x.F.energy.P (Iic L)) (v t) = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hlim := h n hn w hwCount hwPhase L hL hwEnergy
    (fieldCutPhase_uniform_energy w hwCount hwPhase).1 out
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/3) (by positivity)] with t ht
  rw [dist_zero_right] at ht ⊢
  have hsum : U (v t) - v t =
      (U (v t - w t) - (v t - w t)) + (U (w t) - w t) := by
    rw [map_sub]
    abel
  have hbound : ‖U (v t - w t) - (v t - w t)‖ ≤ 2 * ‖v t - w t‖ := by
    simpa only [LinearIsometryEquiv.norm_map, two_mul] using norm_sub_le (U (v t - w t)) (v t - w t)
  rw [hsum]
  have hle := (norm_add_le _ (U (w t) - w t)).trans (add_le_add hbound le_rfl)
  have hvw : ‖v t - w t‖ < ε/3 := htail t
  linarith only [hle, hvw, ht]

end QG.Scalar.Scattering
