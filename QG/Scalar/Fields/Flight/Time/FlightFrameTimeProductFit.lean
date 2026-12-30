import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRedoMode
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAct
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWindowFit

/-! The positive correction product preserves Gaussian mode fit on all slots. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry Boson Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Mat" => Matrix Component Component ℂ
local notation "Poly" => MvPolynomial Axis ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ

attribute [local instance] flightFrameTopology

theorem flight_frame_time_product_fit {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type*} (L : List ι) {m : ι → ℕ}
    {F : ι → Time → Space3 → Space3 → Mat} {g : ι → E → ℝ → Factor}
    (hL : ∀ i ∈ L, 1 ≤ m i ∧ FlightFrameQuantizedMatrix I K (m i) (F i) (g i))
    (hScreen : ∀ {Y : Time → ℝ → Space3 → Space3 → Slots},
      (∀ i, FlightFrameTimeFit K (fun t l y p => Y t l y p i)) →
      ∀ i, FlightFrameTimeFit K (fun t l y p => U (V (Y t l y p)) i))
    {Y : Time → ℝ → Space3 → Space3 → Slots}
    (hY : ∀ i, FlightFrameTimeFit K (fun t l y p => Y t l y p i)) :
    let A := fun (t : Time) (v : amplitudeSpace) =>
      L.foldr (fun i u => NormedSpace.exp (flightFramePart (g i t.1 t.2)) u) v
    (∀ t v, L.foldl (fun u i => NormedSpace.exp (-flightFramePart (g i t.1 t.2)) u)
      (A t v) = v) ∧
    ∀ i, FlightFrameTimeFit K (fun t l y p => U (A t (V (Y t l y p))) i) := by
  intro A
  have hLeft {D : Time → ℝ → Op} (hD : FlightFrameLeftForm I K D) (P : Poly) :
      FlightFrameTimeFit K (fun t l y p => D t l (flightFrameTimeCarrier l y p P)) :=
    hD.time_fit hI hK hKI P
  have hJ {X : Time → ℝ → Space3 → Space3 → FourierLp} (hX : FlightFrameTimeFit K X) :
      FlightFrameTimeFit K (fun t l y p => flightFrameJ (X t l y p)) :=
    hX.mirror hK
  obtain ⟨hUndo, C, hC, hLip, _⟩ := flight_frame_time_redo hU hV hVU hI hK hKI L hL 0
  obtain ⟨hAdd, hSmul, hCarrier⟩ :=
    flight_frame_time_redo_mode hU hV hVU hI hK hKI L hL hLeft hJ hScreen
  refine ⟨hUndo, ?_⟩
  intro i
  let T (t : Time) : amplitudeSpace →ₗ[ℝ] amplitudeSpace :=
    { toFun := A t
      map_add' := hAdd t
      map_smul' := hSmul t }
  let S (j : Component) : FourierLp →ₗᵢ[ℝ] Slots :=
    LinearIsometry.single ℝ (fun _ => FourierLp) j
  let B (j : Component) (t : Time) (_ : ℝ) (u : FourierLp) : FourierLp :=
    U (T t (V (S j u))) i
  have hB (j : Component) : FlightFrameTimeFit K (fun t l y p => B j t l (Y t l y p j)) := by
    refine (hY j).operate hK (B j) ?_ ?_ ?_ (hCarrier i j)
    · intro t _ l _ u v
      simp only [B, map_add, Pi.add_apply]
    · intro t _ l _ r u
      change (U.restrictScalars ℝ) (T t ((V.restrictScalars ℝ) (S j (r • u)))) i =
        r • (U.restrictScalars ℝ) (T t ((V.restrictScalars ℝ) (S j u))) i
      simp only [map_smul, Pi.smul_apply]
    · refine ⟨0, ‖U‖ * (C * ‖V‖),
        mul_nonneg U.opNorm_nonneg (mul_nonneg (zero_le_one.trans hC) V.opNorm_nonneg), ?_⟩
      intro t ht l _ u v
      have hInput : ‖V (S j u) - V (S j v)‖ ≤ ‖V‖ * ‖u-v‖ := by
        rw [← V.map_sub, ← (S j).map_sub]
        calc
          _ ≤ ‖V‖ * ‖S j (u-v)‖ := V.le_opNorm _
          _ = _ := by rw [(S j).norm_map]
      let x := T t (V (S j u))
      let z := T t (V (S j v))
      have hDiff : ‖x-z‖ ≤ C * ‖V (S j u) - V (S j v)‖ := hLip t ht _ _
      change ‖U x i - U z i‖ ≤ _
      calc
        _ = ‖U (x-z) i‖ := by rw [map_sub, Pi.sub_apply]
        _ ≤ ‖U (x-z)‖ := norm_le_pi_norm _ _
        _ ≤ ‖U‖ * ‖x-z‖ := U.le_opNorm _
        _ ≤ ‖U‖ * (C * (‖V‖ * ‖u-v‖)) := mul_le_mul_of_nonneg_left
          (hDiff.trans (mul_le_mul_of_nonneg_left hInput (zero_le_one.trans hC))) U.opNorm_nonneg
        _ = _ := by simp only [mul_zero, pow_zero, mul_one, mul_assoc]
  refine (FlightFrameTimeFit.sum Finset.univ (fun j _ => hB j)).congr ?_
  intro t _ l _ y p
  change U (T t (V (Y t l y p))) i = ∑ j, U (T t (V (S j (Y t l y p j)))) i
  rw [← Finset.sum_apply, ← map_sum U, ← map_sum (T t), ← map_sum V]
  change U (T t (V (Y t l y p))) i = U (T t (V (∑ j, Pi.single j (Y t l y p j)))) i
  rw [Finset.univ_sum_single]

end QG.Scalar.Fields
