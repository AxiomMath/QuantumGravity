import QG.Scalar.Measurements.Stations.Recovery.StationPilotAmplitudes
import QG.Scalar.Measurements.Stations.Writing.StationPilotBudget
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate
import QG.Scalar.Measurements.Stations.Writing.StationCopyRapid

/-! Copy estimates for the six ordinary pilot levels on a common adaptive plan. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical Canonical.Stations Canonical.StationFlags Canonical.StationSources
open ScalarModel.Stations (Record probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission (GrazingTensorHigh GrazingTensorInfrared)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {Q : Prior e χ b modes} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

/-- The returned level evolution in scaled time. The two grazing
returns for a given prediction are shared by all levels. -/
def StationPilotPath (S : History → Tangent) (T : PilotPlan w Q N L C)
    (β : Q.box) (i : Fin 6) (r : Record)
    (U : Fin (T.arms i r).P → ℝ → Unitary x.H x.H) : Prop :=
  let A := T.arms i r
  match T.sites i r with
  | .rim _ _ _ =>
    ∀ j, StationSolution (stationRimCommand T.design S Q β A j) A.start (U j)
  | .grazing _ _ u date E =>
    ∃ V : Bool → ℝ → Unitary x.H x.H,
      (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (V side s v) =
        V side s (x.F.D (t • pilotBandAxes (S [(Q.z β.val,s)]) (E side) (T.K i) j) v)) ∧
      ∀ j, StationSolution (stationGrazingCommand A V u date j) A.start (U j)

private theorem pilotPathRapid {H : ℝ} (hH : 1 ≤ H) {γ : ℕ → ℝ}
    (hγ : ∀ N, 0 < γ N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) γ) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ H*(N:ℝ)^20 →
      4*γ N*r*(1+r) ≤ δ N := by
  obtain ⟨δ,hδ,hd,h⟩ := stationCopyRapid (zero_lt_one.trans_le hH) 20 hγ hr
  refine ⟨δ,hδ,hd,?_⟩
  filter_upwards [h] with N hN
  intro r hr₀ hrH
  have hCost := hN (fun _ : Unit => 0) (fun _ => r) (fun _ => le_rfl)
    (fun _ => hr₀) (by simpa using hrH) 1 zero_le_one hH
  simp only [Fintype.sum_unique, mul_zero, zero_add, one_mul] at hCost
  exact (le_mul_of_one_le_left (by have := hγ N; positivity) one_le_two).trans hCost

/-- One cost before the scale and one rapid tolerance for all six
levels, all records, separate stopping times and arbitrary idle. -/
theorem stationPilotPaths (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (D : PilotSettings.Design) {h : ℝ → ℝ} (hh : probeShape h)
    {K R M : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hR : 0 ≤ R) (hM : 0 < M)
    (costs : PilotGrazingInstalledCosts)
    {η ζ : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hζ : ∀ N, 0 < ζ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ)
    (hS : StationAngularTransport S Q K) :
    ∃ H > (0:ℝ), ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ}, 0 < L →
      ∀ (T : PilotPlan w Q N L C) (Z : StationAzimuthBasis modes),
      T.design = D → T.h₀ = h → T.localizationError ≤ ζ N →
      (∀ i r, pairedFlight S T i r) →
      (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
      (∀ i r, ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
        ∀ side, GrazingTensorHigh (E side) (T.K i) costs.high ∧
          GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
      ∀ β : Q.box, (∀ i r, returnedBand S T i r β) →
      (∀ i r, ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
        ∀ side s, s ∈ bumpDates u (date side) →
          StationBandFrame (Z.space (T.bands i).band univ) N M (η N)
            (pilotBandAxes (S [(Q.z β.val,s)]) (E side) (T.K i))) →
      ∃ U : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
        (∀ i r, StationPilotPath S T β i r (U i r)) ∧
        ∀ (q : Finset ℕ) (u : ℝ) (n : ℕ) (W : StationCopies x (stationCopySpaces Z T q u n))
          {I Y : Hilbert} (J : Split x.H I Y) (t : Fin 6 → Record → ℝ),
        (∀ i r, t i r ∈ Icc (T.arms i r).start (T.arms i r).stop) →
          W.pilotLevels J T (fun i r j => U i r j (t i r)) (H*(N:ℝ)^20) (δ N) := by
  obtain ⟨B,hB,hRim⟩ := stationRimLevel D
  obtain ⟨A,hA,hAmp⟩ := hS.pilotAmplitudes (w := w) hK hC hR costs
  obtain ⟨H₀,hH₀,hh₀,H,hH,hBudget⟩ :=
    stationPilotBudget D hh hC hB hM hA Q.future.1.le
  obtain ⟨ε,hε,he,hGrazing⟩ := stationGrazingLevel hM hη hr
  have hs (N : ℕ) : 0 < ε N + ζ N := add_pos (hε N) (hζ N)
  obtain ⟨δ,hδ,hd,hPrice⟩ := pilotPathRapid hH hs (station_rapid_add (N := id) he ht)
  refine ⟨H,zero_lt_one.trans_le hH,δ,hδ,hd,?_⟩
  filter_upwards [hGrazing,hPrice,eventually_ge_atTop 1] with N hG hδN hN
  intro L hL T Z hD hhT hζT hp hrim hbank β hBand hFrame
  have hAmpT i r := hAmp T hL i r (hp i r)
  have hBT i r := hBudget hN T hD le_rfl i r
  have choosePath (i : Fin 6) (r : Record) :
      ∃ U : Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
        StationPilotPath S T β i r U ∧
        ∀ (j : Fin (T.arms i r).P) (q : Finset ℕ) (u : ℝ) (n : ℕ)
          (W : StationCopies x (stationCopySpaces Z T q u n))
          {I Y : Hilbert} (J : Split x.H I Y) (t : ℝ),
        t ∈ Icc (T.arms i r).start (T.arms i r).stop →
          let X := J.left.pull (W.common.J.left.pull (unitaryOp (U j t)))
          let X' := J.left.pull ((W.own (.inr i)).J.left.pull (unitaryOp (U j t)))
          StationWeylCost (originalSectors x) J X (H*(N:ℝ)^20) ∧
            StationColumnChange x J X X' (δ N) := by
    cases hsite : T.sites i r with
    | rim f y p =>
      have hBase (s : ℝ) : |T.h₀ s| ≤ H₀ := by rw [hhT]; exact hh₀ s
      have hNorm := (hAmpT i r).1 hsite (hrim i r hsite) β
      choose U hU hW using hRim hΦ T hD β i r hsite (hBand i r) hH₀.le hA hBase hNorm
      refine ⟨U,?_,?_⟩
      · unfold StationPilotPath
        rw [hsite,hD]
        exact hU
      intro j q u n W I Y J t ht' X X'
      obtain ⟨hw,hc⟩ := hW j Z q u n W J t ht'
      let r₀ := 2*B*(1+A)*Real.sqrt (T.arms i r).P*H₀
      have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; positivity
      have hsum : T.localizationError ≤ 4*(ε N+ζ N) :=
        hζT.trans ((le_add_of_nonneg_left (hε N).le).trans
          (le_mul_of_one_le_left (hs N).le (by norm_num)))
      refine ⟨hw.mono (hBT i r).1,hc.mono (le_trans ?_ (hδN r₀ hr₀ (hBT i r).1))⟩
      rw [mul_comm (4 * _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hr₀) (by positivity)
    | grazing y p u date E =>
      obtain ⟨hpulse,htime⟩ := (hBT i r).2 hsite
      have hHeight : 0 ≤ H₀*N := by positivity
      obtain ⟨V,hV,hSol⟩ := hG a F basis hx hΦ hL T Z β i r hsite (hp i r) hHeight hA hpulse
        (fun side s hdate => ⟨(hAmpT i r).2 hsite side (hbank i r hsite side).1
          (hbank i r hsite side).2 s hdate,hFrame i r hsite side s hdate⟩)
      choose U hU hW using hSol
      refine ⟨U,?_,?_⟩
      · unfold StationPilotPath
        rw [hsite]
        exact ⟨V,hV,hU⟩
      intro j q z n W I Y J t ht' X X'
      obtain ⟨hw,hc⟩ := hW j q z n W J t ht'
      let r₀ := (t-(T.arms i r).start) * stationGrazingRate N (T.arms i r).P C M (H₀*N) A
      have hr₀ : 0 ≤ r₀ := by
        have := sub_nonneg.mpr ht'.1
        dsimp only [r₀,stationGrazingRate]
        positivity
      have hsum : ε N ≤ ε N + ζ N := le_add_of_nonneg_right (hζ N).le
      refine ⟨hw.mono (htime t ht'),hc.mono (le_trans ?_ (hδN r₀ hr₀ (htime t ht')))⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by norm_num)) hr₀) (by positivity)
  choose U hU hW using choosePath
  refine ⟨U,hU,?_⟩
  intro q u n W I Y J t ht' i r _ j
  exact hW i r j q u n W J (t i r) (ht' i r)

end QG.Scalar.Measurements.Stations
