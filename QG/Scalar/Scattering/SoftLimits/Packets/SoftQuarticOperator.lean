import QG.Scalar.Scattering.Clustering.FastConversionAdjoint
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticBand

/-! The bounded active lift and stationary entry of a cut quartic band. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass

open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-- The divided quartic band with compact cuts in the scaled momenta. -/
def softQuarticCut (d : ActiveBands.Data) (A : CollisionData) (c : Constants)
    (P Q : Set (Shell 2)) (k : ℕ) (a : ℝ) : KernelRS 2 2 :=
  fun p q i j => if p ∈ P ∧ q ∈ Q then
    if 0 < a then ActiveBands.block d A c (2*k+1) 2 2 (a • p) (a • q) i j / (a : ℂ)^2
    else softQuarticBand d c k p q i j
  else 0

private theorem softQuarticCut_measurable (d : ActiveBands.Data) (A : CollisionData) (c : Constants)
    {P Q : Set (Shell 2)} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (k : ℕ) (a : ℝ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => softQuarticCut d A c P Q k a z.1 z.2 i j) := by
  unfold softQuarticCut
  refine Measurable.ite (hP.prod hQ) ?_ measurable_const
  by_cases ha : 0 < a
  · simp only [ha, ite_true]
    have h := measurable_lowerClock_block d A c (2*k+1) 2 2 le_rfl le_rfl i j
    exact (h.comp (((measurable_const_smul a).comp measurable_fst).prodMk
      ((measurable_const_smul a).comp measurable_snd))).div_const _
  · simp only [ha, ite_false]
    exact softQuarticBand_measurable d c k i j

private theorem softQuartic_conjugate_tendsto {c : Constants} (x : Realized c)
    {X : ℕ → Op x.H} {X₀ : Op x.H} (hX : Tendsto X atTop (𝓝 X₀))
    {t : ℕ → ℝ} {u v : x.H.E}
    (ht : Tendsto (fun j => delayFreeConjugate x X₀ (t j) u) atTop (𝓝 v)) :
    Tendsto (fun j => delayFreeConjugate x (X j) (t j) u) atTop (𝓝 v) := by
  have hdiff :
      Tendsto (fun j => delayFreeConjugate x (X j - X₀) (t j) u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (hX.sub_const X₀).norm.mul_const ‖u‖
    rw [sub_self, norm_zero, zero_mul] at h
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => delayFreeConjugate_bound x (X j - X₀) (t j) u) h
  simpa only [zero_add, delayFreeConjugate_apply, sub_apply, map_sub, sub_add_cancel] using hdiff.add ht

/-- The compactly cut quartic lift has both signed strong limits, uniformly
bounded along the scale sequence, with the same zero-scale entry at either end. -/
theorem softQuartic_operator {c : Constants} {x : Realized c} (p : Packets x) (ϑ : Cutoff)
    (d : ActiveBands.Data) (A : CollisionData)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (hP : IsCompact P) (hQ : IsCompact Q)
    (hPf : ∀ u ∈ P, total u ∈ futureCone) (hQf : ∀ v ∈ Q, total v ∈ futureCone)
    (k n : ℕ) {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (out : Bool) (ht : Tendsto t atTop (times out)) :
    ∃ (X : ℕ → Op x.H) (Y : Op x.H) (C : ℝ),
      (∀ j, ‖X j‖ ≤ C) ∧
      (∀ᶠ j in atTop, ∀ u v, ⟪v, X j u⟫_ℂ = RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
          (softQuarticCut d A c P Q k (a j))) n u v) ∧
      (∀ u v, ⟪v, Y u⟫_ℂ =
        RadialForms.lifted x (RadialForms.entry p (softQuarticCut d A c P Q k 0)) n u v) ∧
      let σ := if out then -Complex.I / 2 else Complex.I / 2
      (∀ u, Tendsto (fun j => delayFreeConjugate x (X j) (t j) u) atTop (𝓝 (σ • Y u))) ∧
      (∀ v, Tendsto (fun j => delayFreeConjugate x (X j).adjoint (t j) v) atTop
        (𝓝 (conj σ • Y.adjoint v))) := by
  classical
  let K := softQuarticCut d A c P Q k
  let w := ActiveBands.width d (2*k+1)
  have hw : WidthValid (some w) := ActiveBands.width_bounds d (2*k+1)
  have hK (r : ℝ) (i j : Spins 2) :
      Measurable (fun z : Shell 2 × Shell 2 => K r z.1 z.2 i j) :=
    softQuarticCut_measurable d A c hP.measurableSet hQ.measurableSet k r i j
  obtain ⟨B, hB, hb, hlim⟩ := softQuartic_band d A c hcharge k hP hQ hPf hQf
  have hzero (u v : Shell 2) (i j : Spins 2) (he : total u = total v) : ‖K 0 u v i j‖ ≤ B := by
    by_cases hm : u ∈ P ∧ v ∈ Q
    · simpa only [K, softQuarticCut, hm, true_and, ite_true, lt_irrefl, ite_false] using
        hb u hm.1 v hm.2 he i j
    · simpa only [K, softQuarticCut, hm, ite_false, norm_zero] using hB
  have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ u v i l, total u = total v →
      ‖K 0 u v i l - K (a j) u v i l‖ ≤ ε := by
    filter_upwards [ha.eventually (hlim ε hε), ha.eventually self_mem_nhdsWithin] with j h hjPos u v i l he
    have haj : 0 < a j := hjPos
    rw [norm_sub_rev]
    by_cases hm : u ∈ P ∧ v ∈ Q
    · simpa only [K, softQuarticCut, hm, true_and, ite_true, haj, lt_irrefl, ite_false] using
        h u hm.1 v hm.2 he i l
    · simpa only [K, softQuarticCut, hm, ite_false, sub_self, norm_zero] using hε.le
  let Good (j : ℕ) := ∀ u v i l, total u = total v → ‖K (a j) u v i l‖ ≤ B + 1
  have hGood : ∀ᶠ j in atTop, Good j := by
    filter_upwards [hclose 1 zero_lt_one] with j hj
    intro u v i l he
    calc
      _ = ‖K 0 u v i l - (K 0 u v i l - K (a j) u v i l)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖K 0 u v i l‖ + ‖K 0 u v i l - K (a j) u v i l‖ := norm_sub_le _ _
      _ ≤ B + 1 := add_le_add (hzero u v i l he) (hj u v i l he)
  obtain ⟨C, hC, hop⟩ := fastConversion_operators p ϑ n
  obtain ⟨X₀, Y, hX₀, hY, hfixed, _, _, hdiff⟩ := hop w hw (K 0) (hK 0) B hB hzero
  have hchoose (j : ℕ) : ∃ Z : Op x.H, ‖Z‖ ≤ C * (B + 1) ∧
      (Good j → ∀ u v, ⟪v, Z u⟫_ℂ =
        RadialForms.lifted x (RadialForms.active p ϑ (some w) (K (a j))) n u v) := by
    by_cases hj : Good j
    · obtain ⟨Z, _, hZ, _, _, hn, _, _⟩ :=
        hop w hw (K (a j)) (hK (a j)) (B + 1) (by positivity) hj
      exact ⟨Z, hn, fun _ => hZ⟩
    · exact ⟨0, by simpa only [norm_zero] using mul_nonneg hC (show 0 ≤ B + 1 by positivity),
        fun hg => (hj hg).elim⟩
  choose X hXnorm hX using hchoose
  have hXconv : Tendsto X atTop (𝓝 X₀) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let η := ε / (C + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hGood, hclose η hη] with j hj hnear
    rw [dist_eq_norm, norm_sub_rev]
    exact (hdiff (K (a j)) (hK (a j)) η hη.le hnear (X j) (hX j hj)).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one C) hη).trans_eq (by
        dsimp only [η]
        rw [mul_comm, div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)]))
  have hAdj : Tendsto (fun j => (X j).adjoint) atTop (𝓝 X₀.adjoint) :=
    (ContinuousLinearMap.adjoint.toLinearIsometry.continuous.tendsto X₀).comp hXconv
  refine ⟨X, Y, C * (B + 1), hXnorm, hGood.mono hX, hY, ?_, ?_⟩
  · intro u
    exact softQuartic_conjugate_tendsto x hXconv ((hfixed out u).comp ht)
  · intro v
    exact softQuartic_conjugate_tendsto x hAdj
      ((fastConversion_adjoint_limit p ϑ n w hw (K 0) (hK 0) hB hzero X₀ Y hX₀ hY out v).comp ht)

end QG.Scalar.Scattering
