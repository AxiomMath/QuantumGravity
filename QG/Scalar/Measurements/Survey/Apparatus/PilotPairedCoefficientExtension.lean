import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Matching the actual coefficient germs on the complete powered supports. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A cutoff gives a global extension equal to the original function on a
neighbourhood of every point of the compact set, preserving its derivatives. -/
private theorem contDiffOne_extension_of_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → E} (hf : ∀ t ∈ K, ContDiffAt ℝ 1 f t) :
    ∃ g : ℝ → E, ContDiff ℝ 1 g ∧ ∀ t ∈ K, g =ᶠ[𝓝 t] f := by
  let U := {t | ContDiffAt ℝ 1 f t}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr
    (fun t ht => (show ContDiffAt ℝ 1 f t from ht).eventually (by simp))
  obtain ⟨W, hWo, hKW, hWU⟩ :=
    hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hf)
  obtain ⟨V, hVo, hKV, hVW⟩ :=
    hK.exists_isOpen_closure_subset (hWo.mem_nhdsSet.mpr hKW)
  obtain ⟨g, hg, _, hgSupport, hgOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hWo isClosed_closure hVW
  refine ⟨fun t => g t • f t, contDiff_iff_contDiffAt.mpr fun t => ?_, fun t ht => ?_⟩
  · by_cases h : t ∈ U
    · exact hg.contDiffAt.smul h
    · have hOff : (closure W)ᶜ ∈ 𝓝 t :=
        isClosed_closure.isOpen_compl.mem_nhds (fun ht => h (hWU ht))
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hOff] with s hs
      have hZero : g s = 0 := by
        by_contra hn
        exact hs (subset_closure (hgSupport ▸ (show s ∈ Function.support g from hn)))
      simp [hZero]
  · filter_upwards [hVo.mem_nhds (hKV ht)] with s hs
    simp only [(hgOne s).mp (subset_closure hs), one_smul]

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
  {F : Bool → BumpFrame w}

/-- The same registered flight input supplies both supported coefficient
germs. Local time regularity and the Euclidean bounds suffice on the entire
closed supports, including their endpoints. -/
theorem grazingCompressionJets_of_localPairedFlight (S : History → Tangent)
    (site : T.sites i r = .grazing y p u date F) (flight : pairedFlight S T i r)
    {M D : ℝ}
    (transported : ∀ f : Amp, Amplitude f → normAmp f ≤ C →
      (∀ side t, t ∈ bumpDates u (date side) →
        (F side).coefficients t = grazingTransportedCoefficients S T i r (F side) f t) →
      ∀ side t, t ∈ bumpDates u (date side) →
        let g := grazingTransportedCoefficients S T i r (F side) f
        ContDiffAt ℝ 1 g t ∧ ‖grazingQuadratureVector (g t)‖ ≤ M ∧
          ‖grazingQuadratureVector (deriv g t)‖ ≤ D * T.K i) :
    Nonempty (GrazingCompressionJets (T.arms i r) u date F C (T.K i)
      (2 * M * Real.sqrt C) (2 * D * Real.sqrt C)) := by
  apply grazingCompressionJets_of_pairedFlight S site flight
  intro f hf hNorm hSame
  have hg := transported f hf hNorm hSame
  have hCompact (side : Bool) : IsCompact (bumpDates u (date side)) := by
    have hDates := ((grazingWindow_data T i r site).1 side).2.1
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hDates
  obtain ⟨U, hU⟩ : ∃ U : ∀ side, ℝ → Fin (F side).n → Bool → ℝ,
      ∀ side, ContDiff ℝ 1 (U side) ∧ ∀ t ∈ bumpDates u (date side),
        U side =ᶠ[𝓝 t] grazingTransportedCoefficients S T i r (F side) f := by
    choose U hU using fun side =>
      contDiffOne_extension_of_compact (hCompact side) (fun t ht => (hg side t ht).1)
    exact ⟨U, hU⟩
  refine ⟨U, fun side => (hU side).1, fun side t ht => ((hU side).2 t ht).eq_of_nhds,
    fun side t ht => ?_, fun side t ht => ?_⟩
  · rw [((hU side).2 t ht).eq_of_nhds]
    exact (hg side t ht).2.1
  · have hd := ((hg side t ht).1.differentiableAt (by simp)).hasDerivAt
    rw [(hd.congr_of_eventuallyEq ((hU side).2 t ht)).deriv]
    exact (hg side t ht).2.2

end QG.Scalar.Laboratory.NativePilotAdmission
