import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRedo

/-! Positive correction products acting on polynomial Gaussian carriers. -/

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

theorem flight_frame_time_redo_mode {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type*} (L : List ι) {m : ι → ℕ}
    {F : ι → Time → Space3 → Space3 → Mat} {g : ι → E → ℝ → Factor}
    (hL : ∀ i ∈ L, 1 ≤ m i ∧ FlightFrameQuantizedMatrix I K (m i) (F i) (g i))
    (hLeft : ∀ {D : Time → ℝ → Op}, FlightFrameLeftForm I K D → ∀ P : Poly,
      FlightFrameTimeFit K (fun t l y p => D t l (flightFrameTimeCarrier l y p P)))
    (hJ : ∀ {X : Time → ℝ → Space3 → Space3 → FourierLp}, FlightFrameTimeFit K X →
      FlightFrameTimeFit K (fun t l y p => flightFrameJ (X t l y p)))
    (hScreen : ∀ {Y : Time → ℝ → Space3 → Space3 → Slots},
      (∀ i, FlightFrameTimeFit K (fun t l y p => Y t l y p i)) →
      ∀ i, FlightFrameTimeFit K (fun t l y p => U (V (Y t l y p)) i)) :
    let A := fun (t : Time) (v : amplitudeSpace) =>
      L.foldr (fun i u => NormedSpace.exp (flightFramePart (g i t.1 t.2)) u) v
    (∀ t u v, A t (u+v) = A t u + A t v) ∧
    (∀ t (r : ℝ) u, A t (r • u) = r • A t u) ∧
    ∀ i j : Component, ∀ (z : ℂ) (P : Poly),
      FlightFrameTimeFit K (fun t l y p =>
        U (A t (V (Pi.single j (z • flightFrameTimeCarrier l y p P)))) i) := by
  intro A
  have hLinear (t : Time) :
      (∀ u v, A t (u+v) = A t u + A t v) ∧ (∀ (r : ℝ) u, A t (r • u) = r • A t u) := by
    dsimp only [A]
    clear A hL
    induction L with
    | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | cons a L ih =>
      exact ⟨fun u v => by simp only [List.foldr_cons, ih.1, map_add],
        fun r u => by simp only [List.foldr_cons, ih.2, map_smul]⟩
  refine ⟨fun t => (hLinear t).1, fun t => (hLinear t).2, ?_⟩
  intro i j z P
  classical
  apply FlightFrameTimeFit.of_estimate
  intro n
  obtain ⟨_, _, _, _, D, hD, N, C, hC, hPrice⟩ :=
    flight_frame_time_redo hU hV hVU hI hK hKI L hL n
  obtain ⟨M, hM, hCarrier⟩ := flight_frame_time_carrier_moment P N
  let b := ‖z‖ * M
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (zero_le_one.trans hM)
  let u (l : ℝ) (y p : Space3) : Slots := Pi.single j (z • flightFrameTimeCarrier l y p P)
  have hMoment (l : ℝ) (hl : 2 ≤ l) (y p : Space3) (a : Component) :
      FlightFrameMoment l p N (u l y p a) b := by
    dsimp only [u]
    by_cases ha : a = j
    · subst a
      rw [Pi.single_eq_same]
      exact (hCarrier ((by norm_num : (1 : ℝ) ≤ 2).trans hl) y p).smul z
    · rw [Pi.single_eq_of_ne ha]
      exact FlightFrameMoment.zero.mono hb
  let row (s : Bool) (a : Component) (t : Time) (l : ℝ) (y p : Space3) : FourierLp :=
    z • D s a j t l (flightFrameTimeCarrier l y p P)
  let w (t : Time) (l : ℝ) (y p : Space3) : Slots :=
    fun a => row false a t l y p + flightFrameJ (row true a t l y p)
  have hRowFit (s : Bool) (a : Component) : FlightFrameTimeFit K (row s a) :=
    (hLeft (hD s a j) P).width (fun _ => z) (D := ‖z‖) (fun _ _ => le_rfl)
  have hW (a : Component) : FlightFrameTimeFit K (fun t l y p => w t l y p a) :=
    (hRowFit false a).add (hJ (hRowFit true a))
  refine ⟨fun t l y p => U (V (w t l y p)) i, hScreen hW i, ‖U‖ * (C*b),
    mul_nonneg U.opNorm_nonneg (mul_nonneg hC hb), ?_⟩
  intro t ht l hl y _ p hp hp'
  have hRow (s : Bool) (a : Component) :
      (∑ k, D s a k t l (u l y p k)) = row s a t l y p := by
    rw [Finset.sum_eq_single j]
    · simp only [row, u, Pi.single_eq_same, map_smul]
    · intro k _ hk
      simp only [u, Pi.single_eq_of_ne hk, map_zero]
    · simp
  have hLow : (1/2 : ℝ) ≤ ‖p‖ := (by norm_num : (1/2 : ℝ) ≤ 3/4).trans hp
  have hHigh : ‖p‖ ≤ 2 := hp'.trans (by norm_num)
  have hApprox := hPrice t ht hl p hLow hHigh (u := u l y p) hb (hMoment l hl y p)
  change ‖A t (V (u l y p)) -
    V (fun a => (∑ k, D false a k t l (u l y p k)) +
      flightFrameJ (∑ k, D true a k t l (u l y p k)))‖ ≤ C*b*(l⁻¹)^n at hApprox
  simp only [hRow] at hApprox
  let x := A t (V (u l y p))
  let v := V (w t l y p)
  change ‖U x i - U v i‖ ≤ _
  calc
    _ = ‖U (x - v) i‖ := by rw [U.map_sub, Pi.sub_apply]
    _ ≤ ‖U (x - v)‖ := norm_le_pi_norm _ _
    _ ≤ ‖U‖ * ‖x - v‖ := U.le_opNorm _
    _ ≤ ‖U‖ * (C*b*(l⁻¹)^n) := mul_le_mul_of_nonneg_left hApprox U.opNorm_nonneg
    _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Fields
