import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm
import QG.Scalar.Measurements.Stations.Recovery.StationBandSpaces
import QG.Scalar.Measurements.Stations.Writing.StationCopySwitch

/-! Locality of the literal grazing compression and its square on the returned band. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

namespace QG.Scalar.Fields

set_option autoImplicit false

open private grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCap_nonnegative from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
open private literalGrazing_linearCut from QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

/-- The endpoint's occupation cut gives the actual compressed generator on
the bump support. The same Weyl axes control every coefficient vector and
the square of its returned operator. -/
theorem flight_grazing_on {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} (T : Canonical.Stations.PilotPlan w P N l C)
    (i : Fin 6) (r : ScalarModel.Stations.Record) {y p u date E}
    (hs : T.sites i r = .grazing y p u date E) (side : Bool)
    {K Y : Hilbert} (J : Split x.H K Y) (R : Tangent) (V : Unitary x.H x.H)
    (hV : ∀ j (t : ℝ) v, w.W (t • axis (E side).frame j) (V v) =
      V (x.F.D (t • pilotBandAxes R (E side) (T.K i) j) v)) :
    let A := T.arms i r
    let F := E side
    let cap := C * (A.P : ℝ)
    let X := fun a => grazingCompression F.frame F.cut cap a
    (∀ s ∈ bumpDates u (date side), A.cut s * A.generator s * A.cut s = X (F.coefficients s)) ∧
    ∀ a : Fin F.n → Bool → ℝ,
      let G := J.left.pull (pullOp V (X a))
      let g := pilotBandAxes R F (T.K i)
      IsSelfAdjoint (X a) ∧ ‖X a‖ ≤ 2 * ‖grazingQuadratureVector a‖ * Real.sqrt cap ∧
        StationMatrixOn J g G ∧ StationMatrixOn J g (G ^ 2) := by
  intro A F cap X
  obtain ⟨hCut, hEndpoint⟩ := grazingEndpoint_laws T i r hs side
  have hCap : 0 ≤ cap := grazingCap_nonnegative hs
  constructor
  · intro s ht
    obtain ⟨hActual, hLinear⟩ := hEndpoint s ht
    change A.cut s = F.cut at hActual
    rw [hActual]
    exact grazingCompression_eq F.frame F.cut _ cap (F.coefficients s) hLinear
  · intro a G g
    have hLocal : StationMatrixOn J g G :=
      stationGrazingOn hV hCut (literalGrazing_linearCut F.frame F.cut cap a) J
    refine ⟨grazingCompression_selfAdjoint F.frame F.cut cap hCap hCut a,
      grazingCompression_sharp_norm F.frame F.cut cap hCap hCut a, hLocal, ?_⟩
    exact fun B hb hw => (hLocal B hb hw).pow_right 2

end QG.Scalar.Fields
