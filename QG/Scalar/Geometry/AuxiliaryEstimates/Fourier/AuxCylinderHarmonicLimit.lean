import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence

/-! Cutoff removal into the weighted harmonic source spaces of the
reduced coefficients, on the same signed date set. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderWeightedMode_measurable_of_pair from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail

/-- From a cutoff-uniform high bound and an unweighted uniform Cauchy
estimate, construct the actual uncut density and its harmonic source
at every date. The same density supplies both source norms. -/
theorem exists_cylinderHarmonicLimit_of_uniformCauchy
    {T : Set ℝ} {u : ℕ → ℝ → CylinderL2}
    (hu : UniformCauchySeqOn u atTop T) (s : ℕ)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T,
      eLpNorm (cylinderWeightedMode (s+3) (fun l k => u n t (l,k))) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, cylinderCut n (u n t) = u n t) :
    ∃ v : ℝ → CylinderL2, TendstoUniformlyOn u v atTop T ∧
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2),
        ∃ g : ℝ → HarmonicLp p,
          (∀ t ∈ T, ∀ l, sourceDensity s (g t) l =ᵐ[volume] fun k => v t (l,k)) ∧
          TendstoUniformlyOn (fun n t => cylinderCutToSource s n hp (u n t)) g atTop T := by
  classical
  choose v hV using fun t => show ∃ v : CylinderL2, t ∈ T → Tendsto (fun n => u n t) atTop (𝓝 v) from by
    by_cases ht : t ∈ T
    · obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq ht)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  have hv := hu.tendstoUniformlyOn_of_tendsto hV
  refine ⟨v,hv,?_⟩
  intro p _ hp
  obtain ⟨K,hK,hKbound⟩ := exists_developedSource_cylinderL2_constant
  have meas (z : CylinderL2) (l : ℤ) : Measurable (fun k => z (l,k)) :=
    (Lp.stronglyMeasurable z).measurable.comp (measurable_const.prodMk measurable_id)
  have hNorm (t : ℝ) (ht : t ∈ T) :
      modeSourceNorm s p (fun l k => v t (l,k)) < ∞ := by
    let f : ModeDensity := fun l k => v t (l,k)
    have hTop := cylinderWeightedNorm_le_of_tendsto (s+3) (hV t ht)
      (hHigh.mono fun _ hn => hn t ht)
    have hLowerWeight : eLpNorm (cylinderWeightedMode (s+2) f) 2 phaseFrequencyMeasure ≤ A := by
      refine le_trans ?_ hTop
      apply eLpNorm_mono
        (cylinderWeightedMode_measurable_of_pair (s+2)
          (Lp.stronglyMeasurable (v t)).measurable).aestronglyMeasurable
      intro a
      let W : ℝ := 1 + (a.1 : ℝ)^2 + ‖a.2‖^2
      have hW : 1 ≤ W := by dsimp [W]; linarith [sq_nonneg (a.1 : ℝ), sq_nonneg ‖a.2‖]
      change ‖((W^(s+2) : ℝ) : ℂ) * v t a‖ ≤ ‖((W^(s+3) : ℝ) : ℂ) * v t a‖
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _)]
      exact mul_le_mul_of_nonneg_right (pow_right_mono₀ hW (by omega)) (norm_nonneg _)
    have bound : modeSourceNorm s p f ≤ K * A := by
      have hm := (hKbound s (meas (v t))).trans (mul_le_mul' le_rfl hLowerWeight)
      rcases hp with rfl | rfl
      · exact (le_max_left _ _).trans hm
      · exact (le_max_right _ _).trans hm
    exact bound.trans_lt (ENNReal.mul_lt_top hK hA)
  let g (t : ℝ) : HarmonicLp p := if ht : t ∈ T then sourceOfMode (hNorm t ht) else 0
  have hg (t : ℝ) (ht : t ∈ T) (l : ℤ) :
      sourceDensity s (g t) l =ᵐ[volume] fun k => v t (l,k) := by
    simp only [g, dite_eq_left ht]
    exact sourceDensity_sourceOfMode (hNorm t ht) l
  refine ⟨g,hg, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hε₀ : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  let δ : ℝ≥0∞ := ENNReal.ofReal ε / (1+K)
  have hδ : 0 < δ := ENNReal.div_pos hε₀.ne' (ENNReal.add_ne_top.mpr ⟨by simp,hK.ne⟩)
  have hδK : (1+K) * δ = ENNReal.ofReal ε := by
    rw [mul_comm]
    exact ENNReal.div_mul_cancel (by positivity) (ENNReal.add_ne_top.mpr ⟨by simp,hK.ne⟩)
  filter_upwards [hCut, eventually_cylinderWeightedNorm_sub_lt_of_uniform hv (s+2) 1
    Nat.one_ne_zero hA hHigh δ hδ] with n hn hSmall t ht
  let d := u n t - v t
  let b := cylinderCutToSource s n hp (u n t)
  have hEntry (l : ℤ) : sourceDensity s (b - g t) l =ᵐ[volume] fun k => d (l,k) := by
    refine (sourceDensity_sub s b (g t) l).trans ?_
    filter_upwards [cylinderCutToSource_density s n hp (u n t) l,
      hg t ht l, cylinder_ae_section (Lp.coeFn_sub (u n t) (v t)) l] with k hb hv hd
    simpa only [Pi.sub_apply, b, d, hb, hn t ht, hv] using hd.symm
  have hBnd : ‖b - g t‖ₑ ≤ (1+K) *
      eLpNorm (cylinderWeightedMode (s+2) (fun l k => d (l,k))) 2 phaseFrequencyMeasure := by
    rw [← modeSourceNorm_sourceDensity s, modeSourceNorm_congr_ae hEntry]
    have hm := (hKbound s (meas d)).trans (mul_le_mul' (le_add_of_nonneg_left zero_le_one) le_rfl)
    rcases hp with rfl | rfl
    · exact (le_max_left _ _).trans hm
    · exact (le_max_right _ _).trans hm
  have hBound := hBnd.trans_lt (ENNReal.mul_lt_mul_right
    (by positivity : 1+K ≠ 0) (ENNReal.add_ne_top.mpr ⟨by simp,hK.ne⟩) (hSmall t ht))
  rw [hδK, ← ofReal_norm] at hBound
  change dist (g t) b < ε
  rw [dist_comm, dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hBound

end QG.Scalar.Geometry.AuxiliaryPrice
