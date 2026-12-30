import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedField
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialRep

/-! Smooth spacetime cutoffs for the physical monochromatic tests. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The upper tip for these tests leaves room past the switch cone.
Only the positive-radius restriction is used as forcing. -/
structure StationWaveWindow (a l b : ℝ) (χ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  bound : ∀ p, |χ p| ≤ 1
  support : ∀ p ∈ tsupport χ, a < p.1 ∧ p.1 < l ∧ p.1+p.2 < b

theorem stationWaveWindow {a l b d : ℝ} (hb : b < d) {g : ℝ → ℝ}
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo a l) :
    ∃ χ, StationWaveWindow a l d χ ∧ ∀ p : ℝ × ℝ, p.1 ∈ tsupport g →
      0 ≤ p.2 → p.1+p.2 ≤ b → χ =ᶠ[𝓝 p] (fun _ => 1) := by
  let K : Set (ℝ × ℝ) := {p | p.1 ∈ tsupport g ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ b}
  let O : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < l ∧ p.1+p.2 < d}
  have hK : IsCompact K := by
    have hClosed : IsClosed K := ((isClosed_tsupport g).preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    refine (hc.prod (isCompact_Icc (a := 0) (b := b-a))).of_isClosed_subset hClosed ?_
    rintro p ⟨hp,hx,ht⟩
    exact ⟨hp,hx,by linarith only [(hs hp).1,ht]⟩
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hKO : K ⊆ O := fun _ hp => ⟨(hs hp.1).1,(hs hp.1).2,hp.2.2.trans_lt hb⟩
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M,hM,hLM,hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLM
  have hSub : tsupport χ ⊆ M := by
    change closure (Function.support χ) ⊆ M
    rw [hSupp]
    exact closure_minimal interior_subset hM.isClosed
  refine ⟨χ,⟨hχ,hM.of_isClosed_subset (isClosed_tsupport χ) hSub,?_,
    fun _ hp => hMO (hSub hp)⟩,?_⟩
  · intro p
    have h := hRange (mem_range_self p)
    exact (abs_of_nonneg h.1).trans_le h.2
  · intro p hp hx ht
    exact (isOpen_interior.eventually_mem (hKL ⟨hp,hx,ht⟩)).mono fun q hq =>
      (hOne q).mp (interior_subset hq)

/-- Radial input after the spacetime cutoff, extended by zero on the
negative half-line. -/
def stationWaveLoad (χ f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then χ p * f p else 0

variable {a l b : ℝ} {χ f : ℝ × ℝ → ℝ}

theorem StationWaveWindow.load (h : StationWaveWindow a l b χ)
    (hf : ContDiff ℝ ∞ f) (hAxis : ∀ s, (s,(0:ℝ)) ∉ tsupport f) :
    ContDiff ℝ ∞ (stationWaveLoad χ f) ∧ HasCompactSupport (stationWaveLoad χ f) ∧
    ∀ p ∈ tsupport (stationWaveLoad χ f), a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1+p.2 < b := by
  have hZero (p : ℝ × ℝ) (hp : p.2 ≤ 0) : stationWaveLoad χ f =ᶠ[𝓝 p] 0 := by
    rcases hp.eq_or_lt with he | hn
    · have hOff : p ∉ tsupport f := by simpa only [← he,Prod.eta] using hAxis p.1
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hOff] with q hq
      simp [stationWaveLoad,hq]
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hn)] with q hq
      simp [stationWaveLoad,not_lt.mpr (le_of_lt hq)]
  have hSub : tsupport (stationWaveLoad χ f) ⊆ tsupport χ := by
    refine closure_minimal ?_ (isClosed_tsupport χ)
    intro p hp
    apply subset_closure
    intro hz
    exact hp (by simp [stationWaveLoad,show χ p = 0 from hz])
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,
    h.compact.of_isClosed_subset (isClosed_tsupport _) hSub,?_⟩
  · by_cases hx : 0 < p.2
    · apply (h.smooth.mul hf).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hx)] with q hq
      exact ite_eq_left hq
    · exact contDiffAt_const.congr_of_eventuallyEq (hZero p (le_of_not_gt hx))
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := h.support p (hSub hp)
    exact ⟨h₁,h₂,lt_of_not_ge fun h => (notMem_tsupport_iff_eventuallyEq.mpr (hZero p h)) hp,h₃⟩

/-- The forced equation on the larger cone is classical for each cut
annular input. The time and angular frequencies are unrestricted. -/
theorem StationWaveWindow.advanced (h : StationWaveWindow a l b χ)
    (hab : a < b) {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (m : ModeIndex) (hf : ContDiff ℝ ∞ f) (hAxis : ∀ s, (s,(0:ℝ)) ∉ tsupport f) :
    ∃ Y, StationWaveAdvancedField a b (stationWavePotential id u v m) Y (stationWaveLoad χ f) := by
  obtain ⟨hd,hc,hs⟩ := h.load hf hAxis
  exact stationWaveAdvancedField hab ho hΩ hu hv m _ (hd.of_le (by simp)) hc
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp.not_ge (hs p h).2.2.1.le)
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp.not_gt (hs p h).2.2.2)

end QG.Scalar.Measurements.Stations
