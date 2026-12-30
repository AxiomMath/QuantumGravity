import QG.Scalar.Measurements.Survey.Rim.PilotAngularWiden
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralFrequency
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Fields.Flight.Instruments.FlightPilotReference

/-! Assemble the stationary and grazing rows at the causal predictions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical
open Canonical.Stations Canonical.PilotSettings Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission Fields
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (Record frequency)
open scoped Classical InnerProductSpace

set_option autoImplicit false

set_option maxHeartbeats 4000000

/-- Select the six rows at each grid point before widening the tolerances,
and transport their geometric and axis bounds to the predicted records. -/
theorem SeedPilotAnnulus.installedRows {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B) {P : Prior e χ b modes}
    (S : History → Tangent) {D : Design} {κ : Fin 6 → ℝ} {N : ℕ}
    {t₀ L C low high H R a err : ℝ} {disk : Fin 5}
    {A : PilotChosenSchedule D κ N t₀ C}
    {Z : PilotChosenBands N C low high 2 (fun i => κ i * frequency N i) H}
    (rim : P.box) (ht : t₀ < P.time) (ha : 0 < a) (hN : 0 < N) (axes : Set Amp)
    (Extra : Fin 6 → P.box → PilotSite w → Prop) :
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    let K := fun i => κ i * frequency N i
    (∀ i : Fin 6, i.val < 2 → ∀ θ : P.box,
        ∃ row : PilotChosenGridArm w L A Z disk err i θ,
          row.arm.axis row.arm.start ∈ axes ∧ normAmp (row.arm.axis row.arm.start) ≤ R ∧
          (∀ β : P.box, Flight P disk row.arm N C β row.site) ∧
          ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
            ‖p‖ = K i ∧ ⟪y,p⟫_ℝ = 0 ∧
            ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
              (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
              row.site = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (K i) hAnn)) y p) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ θ ∈ pilotGrid N rim,
        ∃ row : PilotChosenGridArm w L A Z disk err i θ,
          (∀ β : P.box, dist β.val θ.val ≤ a/N → Flight P disk row.arm N C β row.site) ∧
          Extra i θ row.site ∧
          ∃ y p u date E, row.site = .grazing y p u date E ∧
            ∀ side j, (E side).q (K i) j ∈ axes ∧ (E side).p (K i) j ∈ axes) →
    ∃ rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) → PilotChosenGridArm w L A Z disk err i u.val,
    ∀ {ξ : ℝ} (hle : err ≤ ξ) (hξ : 0 ≤ ξ),
      let wide := fun i u => (rows i u).widen hle
      let T := (pilotChosenPlanTable S rim wide ht hξ).plan
      (∀ i : Fin 6, i.val < 2 → ∀ u β, Flight P disk (wide i u).arm N C β (wide i u).site) ∧
      (∀ i : Fin 6, 2 ≤ i.val → ∀ (u : ↥(pilotGrid N rim)) (β : P.box), dist β.val u.val.val ≤ a/N →
        Flight P disk (wide i u).arm N C β (wide i u).site) ∧
      (∀ i : Fin 6, i.val < 2 → ∀ u, ∃ f y p, (wide i u).site = .rim f y p) ∧
      (∀ i : Fin 6, 2 ≤ i.val → ∀ u, Extra i u.val (wide i u).site) ∧
      (∀ i r, Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) ∧
      (∀ i r, FlightPilotAxes T axes i r) ∧
      (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) ∧
      (∀ r : Record, ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
        (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
        ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
          ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
          ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
            (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
            T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) := by
  intro χrim K rimRows grazingRows
  have rimAt (i : Fin 6) (hi : i.val < 2) (u : ↥(pilotGrid N rim)) :=
    rimRows i hi u.val
  have grazingAt (i : Fin 6) (hi : 2 ≤ i.val) (u : ↥(pilotGrid N rim)) :=
    grazingRows i hi u.val u.property
  choose rimRow rimAxis rimNorm rimFlight rimGeometry using rimAt
  choose grazingRow grazingFlight grazingExtra grazingGeometry using grazingAt
  let rows (i : Fin 6) (u : ↥(pilotGrid N rim)) : PilotChosenGridArm w L A Z disk err i u.val :=
    if hi : i.val < 2 then rimRow i hi u else grazingRow i (Nat.le_of_not_gt hi) u
  refine ⟨rows, ?_⟩
  intro ξ hle hξ wide T
  have hRim (i : Fin 6) (hi : i.val < 2) (u : ↥(pilotGrid N rim)) :
      wide i u = (rimRow i hi u).widen hle :=
    congrArg (fun row : PilotChosenGridArm w L A Z disk err i u.val => row.widen hle)
      (show rows i u = rimRow i hi u from dite_eq_left hi)
  have hGrazing (i : Fin 6) (hi : 2 ≤ i.val) (u : ↥(pilotGrid N rim)) :
      wide i u = (grazingRow i hi u).widen hle :=
    congrArg (fun row : PilotChosenGridArm w L A Z disk err i u.val => row.widen hle)
      (show rows i u = grazingRow i hi u from dite_eq_right (Nat.not_lt_of_ge hi))
  have hRimFlight (i : Fin 6) (hi : i.val < 2) (u : ↥(pilotGrid N rim)) (β : P.box) :
      Flight P disk (wide i u).arm N C β (wide i u).site := by
    rw [hRim i hi u]
    exact rimFlight i hi u β
  have hGrazingFlight (i : Fin 6) (hi : 2 ≤ i.val) (u : ↥(pilotGrid N rim)) (β : P.box)
      (hβ : dist β.val u.val.val ≤ a/N) : Flight P disk (wide i u).arm N C β (wide i u).site := by
    rw [hGrazing i hi u]
    exact grazingFlight i hi u β hβ
  have hRimSite (i : Fin 6) (hi : i.val < 2) (u : ↥(pilotGrid N rim)) :
      ∃ f y p, (wide i u).site = .rim f y p := by
    obtain ⟨y, p, _, _, _, _, _, _, _, hs⟩ := rimGeometry i hi u
    rw [hRim i hi u]
    exact ⟨_, y, p, hs⟩
  let table := pilotChosenPlanTable S rim wide ht hξ
  let predicted (i : Fin 6) (r : Record) : ↥(pilotGrid N rim) :=
    (pilotChosenPrediction S rim wide).predictedGridPoint i r
  have hArm (i : Fin 6) (r : Record) : T.arms i r = (wide i (predicted i r)).arm :=
    (pilotChosenPlan_row S rim wide ht hξ i r).1
  have hSite (i : Fin 6) (r : Record) : T.sites i r = (wide i (predicted i r)).site := rfl
  have hRimAxis (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
      (hs : T.sites i r = .rim f y p) :
      (T.arms i r).axis (T.arms i r).start ∈ axes ∧
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R := by
    by_cases hi : i.val < 2
    · rw [hArm i r, hRim i hi (predicted i r)]
      exact ⟨rimAxis i hi (predicted i r), rimNorm i hi (predicted i r)⟩
    · have hi' := Nat.le_of_not_gt hi
      obtain ⟨Y, q, u, date, E, hs', _⟩ := grazingGeometry i hi' (predicted i r)
      have h : T.sites i r = .grazing Y q u date E := by
        rw [hSite i r, hGrazing i hi' (predicted i r)]
        exact hs'
      cases h.symm.trans hs
  refine ⟨hRimFlight, hGrazingFlight, hRimSite, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi u
    rw [hGrazing i hi u]
    exact grazingExtra i hi u
  · intro i r
    rw [hArm i r, hSite i r]
    by_cases hi : i.val < 2
    · exact hRimFlight i hi _ _
    · apply hGrazingFlight i (Nat.le_of_not_gt hi)
      change dist (T.predict i r).val (T.predict i r).val ≤ a/N
      rw [dist_self]
      exact (div_pos ha (Nat.cast_pos.mpr hN)).le
  · intro i r
    constructor
    · intro f y p hs
      exact (hRimAxis i r hs).1
    · intro y p u date E hs
      by_cases hi : i.val < 2
      · obtain ⟨f', y', p', hs'⟩ := hRimSite i hi (predicted i r)
        cases ((hSite i r).trans hs').symm.trans hs
      · have hi' := Nat.le_of_not_gt hi
        obtain ⟨y', p', u', date', E', hs', hAxes⟩ := grazingGeometry i hi' (predicted i r)
        have h : T.sites i r = .grazing y' p' u' date' E' := by
          rw [hSite i r, hGrazing i hi' (predicted i r)]
          exact hs'
        have hSame := h.symm.trans hs
        injection hSame with hY hP hU hDate hE
        subst E
        exact hAxes
  · intro i r f y p hs
    exact (hRimAxis i r hs).2
  · intro r i hi
    have hDates := table.plan_arm_dates i r
    refine ⟨rfl, hDates.1, hDates.2, ?_⟩
    rw [hSite i r, hRim i hi (predicted i r)]
    exact rimGeometry i hi (predicted i r)

end QG.Scalar.Measurements.Stations
