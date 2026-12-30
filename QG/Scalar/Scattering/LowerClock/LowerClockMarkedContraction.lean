import QG.Scalar.Scattering.LowerClock.LowerClockMarkMarginals
import QG.Scalar.Scattering.LowerClock.LowerClockWeightedContraction

/-! Summable Cartesian contraction bounds for the two marked angular laws. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

private def markEnergyCut (D : ℝ) : Set (Shell 2 × Shell 3) :=
  {z | (total z.1).1 ≤ D}

private theorem measurableSet_markEnergyCut (D : ℝ) : MeasurableSet (markEnergyCut D) := by
  have h : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  exact measurableSet_le ((h.measurable.comp measurable_fst).fst) measurable_const

private theorem measurableSet_markBranch (a : Fin 3) : MeasurableSet (pairTripleBranchAt a) := by
  have h : Measurable (fun z : Shell 2 × Shell 3 => (z.1, z.2 ∘ markedOutputPermutation a)) := by
    refine measurable_fst.prodMk ?_
    rw [measurable_pi_iff]
    exact fun j => (measurable_pi_apply (markedOutputPermutation a j)).comp measurable_snd
  exact h isOpen_pairTripleBranch.measurableSet

/-- A single marked coefficient between arbitrary Cartesian square-integrable
columns, with one untransformed column supplying the energy localization.
The spectator measure is the canonical Cartesian volume at fixed spectator spin. -/
def MarkedCartesianBound (c : Constants) (K : Shell 2 × Shell 3 → ℂ) (D R : ℝ) : Prop :=
  ∀ (n : ℕ) (u : Shell n × Shell 2 → ℂ) (v : Shell n × Shell 3 → ℂ),
    MemLp u 2 ((volume : Measure (Shell n)).prod volume) →
    MemLp v 2 ((volume : Measure (Shell n)).prod volume) →
    (∀ᵐ z : Shell n × (Shell 2 × Shell 3)
      ∂(volume : Measure (Shell n)).prod (conservingMeasure 2 3),
        D < (total z.2.1).1 →
          u (z.1, c.hbar⁻¹ • z.2.1) = 0 ∨ v (z.1, c.hbar⁻¹ • z.2.2) = 0) →
    let ρ := (volume : Measure (Shell n)).prod (conservingMeasure 2 3)
    let F (z : Shell n × (Shell 2 × Shell 3)) :=
      conj ((jac c z.2.2 : ℂ) * v (z.1, c.hbar⁻¹ • z.2.2)) *
        K z.2 * ((jac c z.2.1 : ℂ) * u (z.1, c.hbar⁻¹ • z.2.1))
    Integrable F ρ ∧ (∫ z, ‖F z‖ ∂ρ) ≤
      R * Real.sqrt (∫ z, ‖u z‖^2) * Real.sqrt (∫ z, ‖v z‖^2)

private theorem markedCartesianBound_of_marginals {c : Constants} {x : Realized c}
    (p : Packets x)
    (K : Shell 2 × Shell 3 → ℂ) (hK : Measurable K) (a : Fin 3) (D : ℝ)
    (hzero : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a → K z = 0)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤)
    (hL : (((conservingMeasure 2 3).restrict (markEnergyCut D)).withDensity
      (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ C • volume)
    (hR : (((conservingMeasure 2 3).restrict (pairTripleBranchAt a)).withDensity
      (fun z => ‖jac c z.2‖ₑ^2)).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume) :
    MarkedCartesianBound c K D (Real.sqrt C.toReal * Real.sqrt E.toReal) := by
  intro n u v hu hv hcut ρ F
  let : SigmaFinite (conservingMeasure 2 3) := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  have hp : p.measure 2 3 = conservingMeasure 2 3 :=
    conservation_unique (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3)
  let U := markEnergyCut D ∩ pairTripleBranchAt a
  have hU : MeasurableSet U := (measurableSet_markEnergyCut D).inter (measurableSet_markBranch a)
  let wL (z : Shell 2 × Shell 3) := ‖K z‖ * |jac c z.1|
  let wR (z : Shell 2 × Shell 3) := |jac c z.2|
  have hJL : Measurable (fun z : Shell 2 × Shell 3 => jac c z.1) := by unfold jac; fun_prop
  have hJR : Measurable (fun z : Shell 2 × Shell 3 => jac c z.2) := by unfold jac; fun_prop
  have hwL (z) : ENNReal.ofReal (wL z ^ 2) = ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2 := by
    rw [show wL z = ‖K z‖ * |jac c z.1| from rfl, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  have hwR (z) : ENNReal.ofReal (wR z ^ 2) = ‖jac c z.2‖ₑ^2 := by
    rw [show wR z = |jac c z.2| from rfl, ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.norm_eq_abs, ofReal_norm]
  have withDensity_le {μ ν : Measure (Shell 2 × Shell 3)} (h : μ ≤ ν)
      (f : Shell 2 × Shell 3 → ℝ≥0∞) : μ.withDensity f ≤ ν.withDensity f := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono_measure h s) le_rfl
  have hdL : (((p.measure 2 3).restrict U).withDensity
      (fun z => ENNReal.ofReal (wL z ^ 2))).map (fun z => c.hbar⁻¹ • z.1) ≤ C • volume := by
    simp only [hp, hwL]
    apply le_trans _ hL
    exact Measure.map_mono (withDensity_le (Measure.restrict_mono_set _ inter_subset_left) _)
      ((measurable_const_smul _).comp measurable_fst)
  have hdR : (((p.measure 2 3).restrict U).withDensity
      (fun z => ENNReal.ofReal (wR z ^ 2))).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume := by
    simp only [hp, hwR]
    apply le_trans _ hR
    exact Measure.map_mono (withDensity_le (Measure.restrict_mono_set _ inter_subset_right) _)
      ((measurable_const_smul _).comp measurable_snd)
  have hout : ∀ᵐ z : Shell n × (Shell 2 × Shell 3) ∂(volume : Measure (Shell n)).prod (p.measure 2 3),
      z.2 ∉ U → u (z.1, c.hbar⁻¹ • z.2.1) = 0 ∨ v (z.1, c.hbar⁻¹ • z.2.2) = 0 ∨ K z.2 = 0 := by
    rw [hp]
    filter_upwards [hcut, (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (Shell n))) (ν := conservingMeasure 2 3)).ae hzero] with z hz hk hzU
    by_cases hb : z.2 ∈ pairTripleBranchAt a
    · have hD : D < (total z.2.1).1 := lt_of_not_ge fun h => hzU ⟨h, hb⟩
      exact (hz hD).imp_right Or.inl
    · exact Or.inr (Or.inr (hk hb))
  classical
  let us (k : Shell n) (z : Shell 2) : Spins 2 → ℂ := fun _ => u (k,z)
  let vs (k : Shell n) (z : Shell 3) : Spins 3 → ℂ := fun _ => v (k,z)
  obtain ⟨hi, hbound⟩ := lowerClock_cartesian_active_entry_bound p (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 3) K hK U hU wL wR (hK.norm.mul hJL.abs) hJR.abs
    (fun z => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (fun z => abs_nonneg _)
    (ae_of_all _ fun z => le_rfl) hC hE hdL hdR us vs default default hu hv hout
  rw [hp] at hi hbound
  refine ⟨hi, hbound.trans_eq ?_⟩
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  ring

private theorem markedRate_sqrt (C E : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Real.sqrt ((C * ENNReal.ofReal (t^5 / ((k : ℝ) + 1)^4)).toReal) * Real.sqrt E.toReal =
      Real.sqrt C.toReal * Real.sqrt E.toReal * Real.sqrt (t^5) / ((k : ℝ) + 1)^2 := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_div (by positivity)]
  rw [show ((k : ℝ) + 1)^4 = (((k : ℝ) + 1)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  ring

/-- The original marked slot has a summable absolute Cartesian contraction
bound in every cyclic position. The cutoff is in laboratory energy. -/
theorem lowerClock_originalMark_cartesian_contraction {c : Constants} {x : Realized c}
    (p : Packets x) (d : Data) (A : CollisionData) (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioo (0 : ℝ) (c.mass / 2), ∀ (k : ℕ) (a : Fin 3) (i j : Axis),
      let K (z : Shell 2 × Shell 3) :=
        ((d.angular k (originalDistance z.1 z.2 a) * originalMark A c z.1 z.2 a i j : ℝ) : ℂ)
      MarkedCartesianBound c K D (C * Real.sqrt ((D / c.mass)^5) / ((k : ℝ) + 1)^2) := by
  obtain ⟨L, hL, hleft⟩ := lowerClock_originalMark_cartesian d A c hA
  obtain ⟨E, hE, hright⟩ := exists_marked_chart_all_slot_cartesian_right c
  refine ⟨Real.sqrt L.toReal * Real.sqrt E.toReal, by positivity, ?_⟩
  intro D hD k a i j K
  have hk : Measurable K := Complex.continuous_ofReal.measurable.comp
    (((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_originalDistance a)).mul
      (measurable_originalMark A c a i j))
  have hz : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a → K z = 0 := by
    filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranchAt A c a i j] with z hz h
    simp [K, hz h]
  have hl := hleft D hD k a i j
  have hM : L * ENNReal.ofReal ((D / c.mass)^5 / ((k : ℝ) + 1)^4) ≠ ⊤ :=
    ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  have h := markedCartesianBound_of_marginals p K hk a D hz hM hE
    (by simpa only [K, markEnergyCut, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hl) (hright a)
  rw [markedRate_sqrt L E (div_nonneg hD.1.le (planck_pos c).le) k] at h
  exact h

/-- The added slot has the same summable contraction bound, with its
physical mass scale. The outgoing density is taken on the same chart. -/
theorem lowerClock_addedMark_cartesian_contraction {c : Constants} {x : Realized c}
    (p : Packets x) (d : Data) (A : CollisionData) (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioo (0 : ℝ) c.vertex⁻¹,
      ∀ (k : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3),
        let K (z : Shell 2 × Shell 3) := (d.angular k (hardDistance z.1 z.2 a) : ℂ) *
          addedMarkSlot A c z.1 z.2 a i j
        MarkedCartesianBound c K D (C * Real.sqrt ((c.vertex * D)^5) / ((k : ℝ) + 1)^2) := by
  obtain ⟨L, hL, hleft⟩ := lowerClock_addedMark_cartesian d A c hA
  obtain ⟨E, hE, hright⟩ := exists_marked_chart_all_slot_cartesian_right c
  refine ⟨Real.sqrt L.toReal * Real.sqrt E.toReal, by positivity, ?_⟩
  intro D hD k a i j K
  have hk : Measurable K := (Complex.continuous_ofReal.measurable.comp
    ((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_hardDistance a))).mul
      (measurable_addedMarkSlot A c a i j)
  have hz : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a → K z = 0 := by
    filter_upwards [ae_addedMarkSlot_eq_zero_off_branch A c hA a i j] with z hz h
    simp [K, hz h]
  have hM : L * ENNReal.ofReal ((c.vertex * D)^5 / ((k : ℝ) + 1)^4) ≠ ⊤ :=
    ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  have h := markedCartesianBound_of_marginals p K hk a D hz hM hE
    (hleft D hD k a i j) (hright a)
  rw [markedRate_sqrt L E (mul_nonneg (vertex_pos c).le hD.1.le) k] at h
  exact h

end QG.Scalar.Scattering
