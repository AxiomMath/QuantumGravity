import QG.Scalar.Fields.Flight.Time.FlightFrameTimePositiveFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeProductFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTransport
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedStrip

/-! Pull the response back through the actual signed inverse, in
the order used for the optical tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
open private frameExponentialEquiv from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

theorem flight_frame_time_undo_fit {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    {n : ℕ} {P : Fin n → Time → Space3 → Space3 → Mat}
    {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {Y : Time → ℝ → Space3 → Space3 → Slots}
    (hY : ∀ i, FlightFrameTimeFit K (fun t l y k => Y t l y k i)) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∃ X : Time → ℝ → Space3 → Space3 → Slots,
      (∀ i, FlightFrameTimeFit K (fun t l y k => X t l y k i)) ∧
      ∀ t ∈ K, ∀ l y k, W t.1 t.2 (V (X t l y k)) = V (Y t l y k) := by
  intro W
  obtain ⟨Z,hZ,he⟩ := flight_frame_time_positive_fit hU hV hVU hI hK hKI hp hY
  let L := (List.finRange n).reverse
  let A := fun (t : Time) (v : amplitudeSpace) =>
    L.foldr (fun i u => NormedSpace.exp (flightFramePart (g i t.1 t.2)) u) v
  have hL (i) (_ : i ∈ L) : 1 ≤ i.val+1 ∧ FlightFrameQuantizedMatrix I K (i.val+1) (P i) (g i) :=
    ⟨by omega,(hg i).restrict hKI⟩
  obtain ⟨hInv,hFit⟩ := flight_frame_time_product_fit hU hV hVU hI hK hKI L
    (m := fun i => i.val+1) (F := P) (g := g) hL (flight_frame_time_screen_fit hU hV hI hK hKI) hZ
  refine ⟨fun t l y k => U (A t (V (Z t l y k))),hFit,?_⟩
  intro t ht l y k
  let a := pilotGrazingLogOp (p t)
  have hCancel (v : amplitudeSpace) : NormedSpace.exp (-a) (NormedSpace.exp a v) = v :=
    (frameExponentialEquiv a).symm_apply_apply v
  rw [hVU]
  simp only [W,flightFrameTimeUndo,frame_inverse_apply,pilotGrazingCorrections,List.foldl_map]
  change NormedSpace.exp (-a)
    (L.foldl (fun u i => NormedSpace.exp (-flightFramePart (g i t.1 t.2)) u)
      (A t (V (Z t l y k)))) = _
  rw [hInv t,he t ht]
  exact hCancel _

end QG.Scalar.Fields
