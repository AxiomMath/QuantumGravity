import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSeries
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading

/-! Replacing the positive-scale quartic cut by its zero-scale kernel uniformly in time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical Canonical.LogMass

open private softQuarticCut_measurable from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticOperator
open private fastBand_lift_zero from QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift
open private fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

private theorem softMomentZero_timed {c : Constants} {x : Realized c} (p : Packets x)
    (t : ℝ) {u : Sector 2} (hu : Ordered (cartesian c u)) :
    Ordered (cartesian c (labTimedSector t (symmetrize u))) ∧
      x.F.wave 2 (x.F.free (c.hbar * t) (p.inject 2 u)) =ᵐ[volume]
        cartesian c (labTimedSector t (symmetrize u)) := by
  have hSymm := ordered_symmetrize hu
  have hOrdered : Ordered (cartesian c (symmetrize u)) := by
    rw [fastTimed_cartesian_symmetrize]
    exact ⟨hSymm.1, hSymm.2.2⟩
  have hWave : x.F.wave 2 (p.inject 2 u) =ᵐ[volume] cartesian c (symmetrize u) := by
    rw [fastTimed_cartesian_symmetrize]
    exact p.same 2 u hu
  exact ⟨ordered_cartesian_labTimed c t hOrdered, fastRadial_lab_wave hWave t⟩

/-- The fixed quartic band is approximated by its zero-scale kernel at the
same scaled free time, uniformly over the time and hard input packets. -/
theorem softMoment_zero {c : Constants} {x : Realized c} (p : Packets x) (ϑ : Cutoff)
    (d : ActiveBands.Data) (A : CollisionData) (k : ℕ)
    (hc : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {U V P Q : Set (Shell 2)} (h : Hard U V) (hP : IsCompact P) (hQ : IsCompact Q)
    (hPf : ∀ u ∈ P, total u ∈ futureCone) (hQf : ∀ v ∈ Q, total v ∈ futureCone)
    (hPU : ∀ u ∈ permutedShellSet U, ∀ s, |s| ≤ 1 → softRadialPair s u ∈ P)
    (hQV : ∀ v ∈ permutedShellSet V, ∀ s, |s| ≤ 1 → softRadialPair s v ∈ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s : ℝ, ∀ {u v : Sector 2}, supported U u → supported V v →
      (∀ q ∉ U, ∀ i, u q i = 0) → (∀ q ∉ V, ∀ j, v q j = 0) →
      ‖softSliceBand p A d ϑ a s u v (2*k+1) -
        RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1))) (softQuarticCut d A c P Q k 0)
          (labTimedSector (a*s/c.hbar) (symmetrize u))
          (labTimedSector (a*s/c.hbar) (symmetrize v))‖ ≤
        ε * normSector (cartesian c u) * normSector (cartesian c v) := by
  let K := softQuarticCut d A c P Q k
  let w := ActiveBands.width d (2*k+1)
  have hw : WidthValid (some w) := ActiveBands.width_bounds d (2*k+1)
  have hK (a : ℝ) (i j : Spins 2) :
      Measurable (fun z : Shell 2 × Shell 2 => K a z.1 z.2 i j) :=
    softQuarticCut_measurable d A c hP.measurableSet hQ.measurableSet k a i j
  obtain ⟨B, hB, hBound, hLimit⟩ := softQuartic_band d A c hc k hP hQ hPf hQf
  have hK₀ (q l : Shell 2) (i j : Spins 2) (he : total q = total l) : ‖K 0 q l i j‖ ≤ B := by
    by_cases hm : q ∈ P ∧ l ∈ Q
    · simpa only [K, softQuarticCut, hm, true_and, ite_true, lt_irrefl, ite_false] using
        hBound q hm.1 l hm.2 he i j
    · simpa only [K, softQuarticCut, hm, ite_false, norm_zero] using hB
  obtain ⟨C, hC, hOperators⟩ := fastConversion_operators p ϑ 0
  obtain ⟨X₀, _, hX₀, _, _, _, _, hDiff⟩ := hOperators w hw (K 0) (hK 0) B hB hK₀
  let η := ε / (C + 1)
  have hC1 : 0 < C + 1 := by positivity
  have hη : 0 < η := div_pos hε hC1
  have hCη : C * η ≤ ε := calc
    C * η ≤ (C + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := by rw [mul_comm, show η = ε / (C + 1) from rfl, div_mul_cancel₀ _ hC1.ne']
  filter_upwards [self_mem_nhdsWithin, hLimit η hη] with a ha hNear
  have ha' : 0 < a := ha
  have hClose (q l : Shell 2) (i j : Spins 2) (he : total q = total l) :
      ‖K 0 q l i j - K a q l i j‖ ≤ η := by
    rw [norm_sub_rev]
    by_cases hm : q ∈ P ∧ l ∈ Q
    · simpa only [K, softQuarticCut, hm, true_and, ite_true, ha', lt_irrefl, ite_false] using
        hNear q hm.1 l hm.2 he i j
    · simpa only [K, softQuarticCut, hm, ite_false, sub_self, norm_zero] using hη.le
  have hKa (q l : Shell 2) (i j : Spins 2) (he : total q = total l) : ‖K a q l i j‖ ≤ B + η := calc
    _ = ‖K 0 q l i j - (K 0 q l i j - K a q l i j)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖K 0 q l i j‖ + ‖K 0 q l i j - K a q l i j‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hK₀ q l i j he) (hClose q l i j he)
  obtain ⟨X, _, hX, _, _, _, _, _⟩ := hOperators w hw (K a) (hK a) (B + η)
    (add_nonneg hB hη.le) hKa
  have hOp : ‖X - X₀‖ ≤ ε := by
    rw [norm_sub_rev]
    exact (hDiff (K a) (hK a) η hη.le hClose X hX).trans hCη
  intro s u v hu hv hu₀ hv₀
  obtain ⟨ho, ho'⟩ := hard_cartesian c h hu hv
  let τ := a*s / c.hbar
  let U' := x.F.free (a*s) (p.inject 2 u)
  let V' := x.F.free (a*s) (p.inject 2 v)
  have hTime : c.hbar * τ = a*s := by
    unfold τ
    rw [mul_comm, div_mul_cancel₀ _ c.quantum.ne']
  obtain ⟨hU, hUW⟩ := softMomentZero_timed p τ ho
  obtain ⟨hV, hVW⟩ := softMomentZero_timed p τ ho'
  rw [hTime] at hUW hVW
  have hLift := fastBand_lift_zero p ϑ (w := some w) (m := 0) (l := 0)
    hw (K 0) U' V' hU hV hUW hVW
  have hRead : softSliceBand p A d ϑ a s u v (2*k+1) =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) (K a)) 0 U' V' := by
    have haC : (a : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha'.ne')
    unfold softSliceBand softSliceTimed
    rw [(softQuartic_read p ϑ d A k h hPU hQV ho ho' hu₀ hv₀).2 a ha' s,
      Complex.ofReal_pow, mul_div_cancel_left₀ _ haC]
  have hUn : ‖U'‖ ≤ normSector (cartesian c u) := by
    unfold U'
    rw [free_norm]
    exact inject_norm_le_normSector p ho
  have hVn : ‖V'‖ ≤ normSector (cartesian c v) := by
    unfold V'
    rw [free_norm]
    exact inject_norm_le_normSector p ho'
  have hNormV : 0 ≤ normSector (cartesian c v) := (norm_nonneg _).trans hVn
  change ‖softSliceBand p A d ϑ a s u v (2*k+1) -
    RadialForms.active p ϑ (some w) (K 0)
      (labTimedSector τ (symmetrize u)) (labTimedSector τ (symmetrize v))‖ ≤ _
  rw [hRead, ← hLift, ← hX U' V', ← hX₀ U' V', ← inner_sub_right,
    ← _root_.sub_apply]
  calc
    _ ≤ ‖V'‖ * ‖(X - X₀) U'‖ := norm_inner_le_norm _ _
    _ ≤ ‖V'‖ * (ε * ‖U'‖) := mul_le_mul_of_nonneg_left
      (((X - X₀).le_opNorm U').trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) (norm_nonneg _)
    _ ≤ normSector (cartesian c v) * (ε * normSector (cartesian c u)) :=
      mul_le_mul hVn (mul_le_mul_of_nonneg_left hUn hε.le) (by positivity) hNormV
    _ = _ := by ring

end QG.Scalar.Scattering
