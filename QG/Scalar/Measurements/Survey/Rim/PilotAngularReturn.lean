import QG.Scalar.Measurements.Survey.Rim.PilotAngularBudget
import QG.Scalar.Measurements.Survey.Rim.PilotAngularSynthesis
import QG.Scalar.Measurements.Survey.Rim.PilotAngularWiden
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthReturn
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTail

/-! The six canonical returned bands on the same finite causal table.
The localization budget absorbs both synthesis and transport before any
record or true member is chosen. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Stations Canonical.StationSources Canonical.PilotSettings
open ScalarModel.Stations (frequency Record)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingQuadratureVector)
open private angularTail_mono from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b K C : ℝ} {P : Prior e χ b modes} {S : History → Tangent}
  {w : Field x} {N : ℕ} {L : ℝ}

/-- Test the installed rows using their original, sharper window error. -/
private theorem pilotAngular_row (h : StationAngularTransport S P K)
    (T : PilotPlan w P N L C) (i : Fin 6) (r : Record) {ε : ℝ} (hε : 0 ≤ ε)
    (hWindow : Window P T.disk N C (T.K i) ε T.h₀ T.design i (T.arms i r)
      (T.predict i r) (T.launch i r) (T.sites i r) (T.bands i))
    (hOffset : pilotSiteOffset (T.sites i r) C (T.design.offset i))
    (hBase : K * ε ≤ T.localizationError)
    (hSynthesis : ∀ (n : ℕ) (v : ℝ), 0 ≤ v → (n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) →
      2*v*Real.sqrt C ≤ T.design.offset i →
      K * (4*ε*Real.sqrt (n:ℝ)*v) ≤ T.localizationError)
    (β : P.box) : returnedBand S T i r β := by
  let a := T.arms i r
  have transfer (t : ℝ) (ht : t ∈ Icc a.start a.stop) {f : Amp} {δ : ℝ}
      (hf : angularTail modes δ (T.bands i) f) (hδ : K*δ ≤ T.localizationError) :
      angularTail modes T.localizationError (T.bands i) ((S [(P.z β.val,t)]).inverse f) := by
    have ht' : t ∈ Icc 0 P.time :=
      ⟨(T.limits.1.trans (T.limits.2.2 i r).1).trans ht.1,
       ht.2.trans ((T.limits.2.2 i r).2.1.trans T.limits.2.1.le)⟩
    obtain ⟨hK,_,hi⟩ := h β t ht'
    exact angularTail_mono
      (hi.angularTail (zero_le_one.trans hK.1) (fun u hu => (hK.2 u hu).2) hf) hδ
  obtain ⟨_,_,_,_,_,hw⟩ := hWindow
  unfold returnedBand
  dsimp only
  cases hSite : T.sites i r with
  | rim f y p =>
    rw [hSite] at hw
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_,hAng,_⟩ := hw
    intro t ht
    have he : a.axis t = a.axis a.start := (ha t).trans (ha a.start).symm
    apply transfer t (a.valid.2.1 ht) _ hBase
    exact he.symm ▸ hAng
  | grazing y p u date E =>
    rw [hSite] at hw hOffset
    intro side t ht
    obtain ⟨_,hDates,_,hSize,_,hAxis,_,hTails⟩ := hw.1 side
    have ht' := hDates ht
    have hq j := (hTails j).2.2.2.1
    have hp j := (hTails j).2.2.2.2.1
    refine ⟨?_,fun j => ⟨transfer t ht' (hq j) hBase,transfer t ht' (hp j) hBase⟩⟩
    let v := (E side).coefficients t
    have hSum := pilotAngularSynthesis hε _ _ v hq hp
    rw [← (hAxis t ht).2.2.1,Fintype.card_fin] at hSum
    exact transfer t ht' hSum
      (hSynthesis _ ‖grazingQuadratureVector v‖ (norm_nonneg _) hSize (hOffset side t ht))

/-- All six returned bands hold at every record, including the padded
records, with the chosen predictor and the original launch and site. -/
theorem StationAngularTransport.pilotBands (h : StationAngularTransport S P K) (hK : 1 ≤ K)
    (D : Design) (hC : 0 < C) {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) ε) :
    ∃ η : ℕ → ℝ, (∀ N, 0 < η N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
      ∀ N, ∃ hle : ε N ≤ η N, ∀ {κ : Fin 6 → ℝ} {t₀ d d' separation M L : ℝ}
        (A : PilotChosenSchedule D κ N t₀ C)
        (B : PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M)
        (disk : Fin 5) (rim : P.box)
        (rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) →
          PilotChosenGridArm w L A B disk (ε N) i u.val)
        (ht : t₀ < P.time),
        let T := (pilotChosenPlanTable S rim (fun i u => (rows i u).widen hle) ht
          ((hε N).le.trans hle)).plan
        T.total ∧ (pilotChosenPrediction S rim rows).Matches T ∧
        (∀ i, Disjoint B.dataBand.band (T.bands i).band) ∧
        ∀ i r, let row := pilotChosenPredictedRow S rim rows i r
          T.arms i r = row.arm ∧ T.launch i r = row.launch ∧ T.sites i r = row.site ∧
          T.authorized i r ∧ ∀ β : P.box, returnedBand S T i r β := by
  obtain ⟨η,hη,hr,hBudget⟩ := pilotAngularBudget D hK hC hε hRapid
  refine ⟨η,hη,hr,fun N => ?_⟩
  have hle := (le_mul_of_one_le_left (hε N).le hK).trans (hBudget N).1
  refine ⟨hle,?_⟩
  intro κ t₀ d d' separation M L A B disk rim rows ht T
  let wide := fun i u => (rows i u).widen hle
  have hn := (hε N).le.trans hle
  obtain ⟨hTotal,hMatch,_,hAuth,_,hSep⟩ := pilotChosenPlan_total S rim wide ht hn
  refine ⟨hTotal,hMatch,hSep,?_⟩
  intro i r row
  obtain ⟨ha,hl,hs⟩ := pilotChosenPlan_row S rim wide ht hn i r
  refine ⟨ha,hl,hs,hAuth i r,?_⟩
  apply pilotAngular_row h T i r (hε N).le _ _ (hBudget N).1 ((hBudget N).2 i)
  · change T.arms i r = row.arm at ha
    rw [ha]
    exact row.window
  · exact row.grazingOffset

end QG.Scalar.Measurements.Stations
