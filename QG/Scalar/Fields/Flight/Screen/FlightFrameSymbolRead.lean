import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingGeneratorRow
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolAction
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3

open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

theorem FlightFrameSymbol.read {V : In}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {n : ℕ} {S : ℕ × ℕ → ℝ} (hS : ∀ i, 0 ≤ S i)
    {l d : ℝ} (hl : 1 ≤ l) (hd : 0 < d)
    {order : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i)
    {y p : Space3} {F : Phase → ℂ} {G : Component → Component → Phase → ℂ}
    (hF : PilotGrazingSymbolBounds l d n 2 order T F)
    (hG : ∀ i j, PilotGrazingSymbolBounds l d n 0 order T (G i j))
    {v w : amplitudeSpace} (h : FlightFrameSymbol n S l y p F G v w) :
    ∃ (g : ℕ → Component → Env) (f D : Component → Env),
      (∀ i ≤ n, ∀ a j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) ∧
      (∀ a z, faceFlatComplexFourier (f a) z =
        (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
          ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i *
            faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) ∧
      (∀ a x, D a x = pilotGrazingLeftRow l y p
        (fun b z => l^2 • (if a = b then F z else 0) + G a b z) f x) ∧
      v = V (fun j => (faceFlatComplexFourier (f j)).toLp 2 volume) ∧
      w = V (fun j => (faceFlatComplexFourier (D j)).toLp 2 volume) := by
  obtain ⟨Z, q, g, u, W, _, hg, hu, hW, hv, hw⟩ := h
  obtain ⟨_, _, exterior⟩ :=
    pilotGrazingSeries_exterior (τ := Component) n S hS (V := ‖p‖) (norm_nonneg p) 0 0
  choose f hf hFourier _ using exterior hl y p Z q g le_rfl hg
  have hSem (i : ℕ) (hi : i ≤ n) (a : Component) (j : ℕ × ℕ) :
      schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j :=
    (hg i hi a).2 j
  choose D hD using pilotGrazingGeneratorRow hl hd n order T hT S hS y p F G hF hG
    g f hSem hFourier
  have hGrowth {k : ℕ} {A : Phase → ℂ} (hA : PilotGrazingSymbolBounds l d n k order T A) :
      A.HasTemperateGrowth := grazingIntegrated_temperate hl hT A hA
  have hProject (r : Slots) (b : Component → Env) (hr : ∀ a, ⇑(r a) =ᵐ[volume] b a) :
      flightFrameProject r = V (fun a => (faceFlatComplexFourier (b a)).toLp 2 volume) := by
    let s : Slots := fun a => (faceFlatComplexFourier (b a)).toLp 2 volume
    have hScreen := (flight_grazing_project.choose_spec.2.2.2 r b hr).1
    have hCoe : ∀ᵐ k ∂volume, ∀ a, s a k = faceFlatComplexFourier (b a) k :=
      ae_all_iff.2 fun a => (faceFlatComplexFourier (b a)).coeFn_toLp 2 volume
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hScreen, hV s, hCoe] with k hScreenAt hvAt hCoeAt
    exact hScreenAt.trans (hvAt.trans (congrArg (radialMeshFibreProjection k) (funext hCoeAt))).symm
  refine ⟨g, f, D, hSem, hFourier, hD, hv.trans (hProject u f ?_), hw.trans (hProject W D ?_)⟩
  · intro a
    exact (hu a).trans (Eventually.of_forall fun x => (hf a x).symm)
  · intro a
    filter_upwards [hW a] with x hx
    rw [hx, hD a x]
    exact (pilotGrazingSymbolAction (zero_lt_one.trans_le hl) y p F G (hGrowth hF)
      (fun a b => hGrowth (hG a b)) n g f hFourier a x).symm

end QG.Scalar.Fields
