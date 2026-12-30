import QG.Scalar.Fields.Slices.Source
import QG.Scalar.Fields.Reconstruction.CausalMeshPhase
import QG.Scalar.Fields.Peierls.SourcePeierls

/-! Continuity and compact time support of the actual canonical slice dual
from continuity of its physical label functional in the ordinary dual norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Interval

namespace QG.Scalar.Fields
open ScalarModel Boson

private theorem physicalPair_sub_right {f u v : Amp} (hf : Amplitude f)
    (hu : Amplitude u) (hv : Amplitude v) :
    pairAmp f (u - v) = pairAmp f u - pairAmp f v := by
  rw [← ampLp_inner hf (amplitude_sub hu hv), ampLp_sub hu hv, inner_sub_right,
    ampLp_inner hf hu, ampLp_inner hf hv]

/-- Uniform ordinary dual-norm continuity of the actual slice derivative
gives a strongly continuous canonical representative, zero off the time
projection of the compact source, on either orientation of a regular wait. -/
theorem slice_dual_continuous_of_label_variation {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {g : Metric4} {φ : Function4} {J : Source}
    (hJ : CompleteSource g φ (interior d i) J) (F : ℝ → Label →ₗ[ℝ] ℝ)
    (hF : ∀ t ∈ interior d i, ∀ z, HasDerivAt
      (sliceReading e J t (Canonical.segment e d i t) z) (F t z) 0)
    (hbound : ∀ t ∈ interior d i, ∃ C ≥ (0 : ℝ), ∀ z,
      |F t z| ≤ C * normAmp (amplitude c.hbar z))
    (hcon : ∀ t ∈ interior d i, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[interior d i] t,
      ∀ z, |F s z - F t z| ≤ ε * normAmp (amplitude c.hbar z)) :
    ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧
      (∀ t, Amplitude (f t)) ∧ Continuous (fun t => ampLp (f t)) ∧
      (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  obtain ⟨f, hf⟩ := slice_dual e hd hi (J := J) (fun t ht => by
    obtain ⟨C, hC, hb⟩ := hbound t ht
    exact ⟨F t, C, hC, fun z => ⟨hF t ht z, hb z⟩⟩)
  let I := interior d i
  let K := Prod.fst '' locus J
  have hI : IsOpen I := isOpen_Ioo
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_fst
  have hKI : K ⊆ I := hJ.2.2.2.1
  have hpair (t : ℝ) (ht : t ∈ I) (z : Label) :
      2 * c.hbar * (pairAmp (amplitude c.hbar z) (f t)).im = F t z :=
    ((hf t ht).2 z).2.unique (hF t ht z)
  have hfc : ContinuousOn (fun t => ampLp (f t)) I := by
    intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp : 0 < 2 * c.hbar := by positivity [c.quantum]
    filter_upwards [hcon t ht ((2 * c.hbar) * (ε / 2)) (mul_pos hp (half_pos hε)),
      self_mem_nhdsWithin] with s hs hsI
    obtain ⟨w, hw, hnorm, hrep⟩ := label_dual c (F s - F t)
      (mul_nonneg hp.le (half_pos hε).le) (fun z => hs z)
    have hdiff : Amplitude (f s - f t) := amplitude_sub (hf s hsI).1 (hf t ht).1
    have hsame : f s - f t =ᵐ[volume] w := by
      apply label_separates c hdiff hw
      intro z
      apply mul_left_cancel₀ hp.ne'
      rw [physicalPair_sub_right (amplitude_valid c.quantum z) (hf s hsI).1 (hf t ht).1,
        Complex.sub_im, mul_sub, hpair s hsI z, hpair t ht z, hrep z]
      rfl
    rw [dist_eq_norm, ← ampLp_sub (hf s hsI).1 (hf t ht).1, ampLp_congr hdiff hw hsame,
      ampLp_norm hw]
    exact ((le_of_mul_le_mul_left hnorm hp).trans_lt (half_lt_self hε))
  have hoff (t : ℝ) (ht : t ∈ I) (h : t ∉ K) : ampLp (f t) = 0 :=
    (ampLp_congr (hf t ht).1 zero_amplitude (slice_dual_support e hf ht h)).trans ampLp_zero
  classical
  let f₀ : ℝ → Amp := K.indicator f
  have hvalid (t : ℝ) : Amplitude (f₀ t) := by
    by_cases ht : t ∈ K
    · rw [show f₀ t = f t from indicator_of_mem ht f]
      exact (hf t (hKI ht)).1
    · rw [show f₀ t = 0 from indicator_of_notMem ht f]
      exact zero_amplitude
  have hfc₀ : Continuous (fun t => ampLp (f₀ t)) := by
    have he : (fun t => ampLp (f₀ t)) = I.indicator (fun t => ampLp (f t)) := by
      funext t
      by_cases ht : t ∈ K
      · rw [show f₀ t = f t from indicator_of_mem ht f, indicator_of_mem (hKI ht)]
      · rw [show f₀ t = 0 from indicator_of_notMem ht f, ampLp_zero]
        by_cases hi : t ∈ I
        · rw [indicator_of_mem hi, hoff t hi ht]
        · rw [indicator_of_notMem hi]
    rw [he]
    exact continuous_interior_zeroExtension hI hK hKI hfc hoff
  refine ⟨f₀, ?_, hvalid, hfc₀, fun t ht => indicator_of_notMem ht f⟩
  intro t ht
  refine ⟨hvalid t, fun z => ⟨((hf t ht).2 z).1, ?_⟩⟩
  have he : f₀ t =ᵐ[volume] f t := by
    by_cases hk : t ∈ K
    · rw [show f₀ t = f t from indicator_of_mem hk f]
    · rw [show f₀ t = 0 from indicator_of_notMem hk f]
      exact (slice_dual_support e hf ht hk).symm
  have hEq : pairAmp (amplitude c.hbar z) (f₀ t) = pairAmp (amplitude c.hbar z) (f t) := by
    rw [← ampLp_inner (amplitude_valid c.quantum z) (hvalid t),
      ampLp_congr (hvalid t) (hf t ht).1 he,
      ampLp_inner (amplitude_valid c.quantum z) (hf t ht).1]
  rw [hEq]
  exact ((hf t ht).2 z).2

/-- Strong continuity of the compact slice representative and uniformly
bounded signed inverse transport supply the chronological Bochner integral
and the physical pairing identity. -/
theorem continuousSlice_transport_integral {c : Constants} {d : History} {i : ℕ}
    (R : ℝ → Tangent) {K : ℝ} {f : ℝ → Amp}
    (hR : ∀ t ∈ uIcc 0 (waitTime d i), ∀ u, Amplitude u →
      normAmp ((R t).inverse u) ≤ K * normAmp u)
    (hstrong : ∀ u, Amplitude u →
      ContinuousOn (fun t => ampLp ((R t).inverse u)) (uIcc 0 (waitTime d i)))
    (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (f t))) :
    ContinuousOn (fun t => ampLp ((R t).inverse (f t))) (uIcc 0 (waitTime d i)) ∧
      ∀ {u : Amp}, Amplitude u →
        (∫ t in 0..waitTime d i, 2 * c.hbar * (pairAmp ((R t).direct u) (f t)).im) =
          sourceSymplectic c (ampLp u) (∫ t in 0..waitTime d i, ampLp ((R t).inverse (f t))) := by
  have h := inverseTransport_moving_continuousOn hR hstrong (fun t _ => hf t) hc.continuousOn
  exact ⟨h, fun {_} hu => transportedSlice_integral c R hu (fun t _ => hf t)
    h.intervalIntegrable⟩

end QG.Scalar.Fields
