import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
import QG.Scalar.Measurements.Survey.Estimation.StationForceIntegral
import QG.Scalar.Measurements.Stations.Writing.StationRimSolution

/-! Continuity of each installed force in the one-particle norm. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission (pilotGrazing_poweredDates)
open QG.Scalar.Laboratory.PilotGrazingDatePairs (grazing_powered_coefficients_continuous)
open private grazing_axis_ampLp_continuousOn bounded_inverse_continuousOn
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open private tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

set_option autoImplicit false

/-- The returned axis is continuous on the closed powered dates, and the
envelope extends the weighted force continuously across the idle dates. -/
theorem stationForceContinuous {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes}
    {N : ℕ} {L C : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (T : PilotPlan w P N L C) (β : P.box)
    (i : Fin 6) (r : Record) (hp : pairedFlight S T i r) :
    let a := T.arms i r
    Continuous (stationForceVector (returnedAxis S P a β.val) a.h) := by
  intro a
  let g := returnedAxis S P a β.val
  obtain ⟨K, hK, hTransport⟩ := stationPrior_transport hΦ
  have hPieces : ∃ D : Set ℝ, IsClosed D ∧ tsupport a.h ⊆ D ∧
      ContinuousOn (fun s => ampLp (g s)) D := by
    cases hSite : T.sites i r with
    | rim f y p =>
      have hTime := T.limits.2.2 i r
      have hStart : 0 ≤ a.start := T.limits.1.trans hTime.1
      have hStop : a.stop ≤ P.time := hTime.2.1.trans T.limits.2.1.le
      refine ⟨Icc 0 P.time, isClosed_Icc,
        a.valid.2.1.trans (Icc_subset_Icc hStart hStop), ?_⟩
      have hWindow := hTime.2.2
      rw [hSite] at hWindow
      obtain ⟨_, _, _, _, _, hRim⟩ := hWindow
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _, _, _⟩ := hRim
      apply (tangent_inverse_continuousOn hK
        (fun s hs => ((hTransport β).1 s hs).1) (hTransport β).2
        (a.valid.2.2 a.start)).congr
      intro s _
      have hConst : a.axis s = a.axis a.start := (hAxis s).trans (hAxis a.start).symm
      simp only [g, returnedAxis, hConst]
    | grazing y p u date E =>
      let D (side : Bool) := bumpDates u (date side)
      have hClosed (side : Bool) : IsClosed (D side) := isClosed_tsupport _
      have hSupport : tsupport a.h ⊆ D false ∪ D true := by
        change tsupport (T.arms i r).h ⊆ _
        rw [(grazingWindow_data T i r hSite).2.1.2.2.2.2]
        exact tsupport_sub (fun s => u (s - date false)) (fun s => u (s - date true))
      have hDates (side : Bool) : D side ⊆ Icc 0 P.time :=
        fun _ hs => Ioo_subset_Icc_self ((pilotGrazing_poweredDates hSite).2 side hs)
      have hOn (side : Bool) : ContinuousOn (fun s => ampLp (g s)) (D side) :=
        bounded_inverse_continuousOn hK (fun s hs => ((hTransport β).1 s (hDates side hs)).1)
          (fun f hf => ((hTransport β).2 f hf).mono (hDates side)) a.valid.2.2
          (grazing_axis_ampLp_continuousOn i r hSite side
            (grazing_powered_coefficients_continuous i r hSite hp (hTransport (T.predict i r)).2 side))
      exact ⟨D false ∪ D true, (hClosed false).union (hClosed true), hSupport,
        (hOn false).union_of_isClosed (hOn true) (hClosed false) (hClosed true)⟩
  obtain ⟨D, hClosed, hSupport, hOn⟩ := hPieces
  have hPulse : Continuous a.h := (a.valid.1 0).continuous
  have hWeighted : ContinuousOn (stationForceVector g a.h) D :=
    (Complex.continuous_ofReal.comp hPulse).continuousOn.smul hOn
  have hZero : closure (Dᶜ) ⊆ {s | a.h s = 0} := by
    apply closure_minimal _ (isClosed_eq hPulse continuous_const)
    intro s hs
    exact image_eq_zero_of_notMem_tsupport fun hm => hs (hSupport hm)
  have hOff : ContinuousOn (stationForceVector g a.h) (closure (Dᶜ)) := by
    apply (continuousOn_const (c := (0 : RealFrameAmbient))).congr
    intro s hs
    have hz : a.h s = 0 := hZero hs
    simp [stationForceVector, hz]
  apply continuousOn_univ.mp
  apply (hWeighted.union_of_isClosed hOff hClosed isClosed_closure).mono
  intro s _
  by_cases hs : s ∈ D
  · exact Or.inl hs
  · exact Or.inr (subset_closure (s := Dᶜ) hs)

end QG.Scalar.Measurements.Stations
