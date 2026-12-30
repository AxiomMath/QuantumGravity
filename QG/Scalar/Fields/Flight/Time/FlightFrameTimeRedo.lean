import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnProduct
import QG.Scalar.Fields.Flight.Columns.FlightFrameColumnFit
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

/-! The positive correction product, its inverse, and its approximation on spectral slots. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Time" => E × ℝ

attribute [local instance] flightFrameTopology

open private frameExponentialEquiv frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

theorem flight_frame_time_redo {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I K : Set (Time)} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {ι : Type*} (L : List ι) {m : ι → ℕ}
    {F : ι → Time → Space3 → Space3 → Mat} {g : ι → E → ℝ → Factor}
    (hL : ∀ i ∈ L, 1 ≤ m i ∧ FlightFrameQuantizedMatrix I K (m i) (F i) (g i)) (r : ℕ) :
    let A := fun (t : Time) (v : amplitudeSpace) =>
      L.foldr (fun i u => NormedSpace.exp (flightFramePart (g i t.1 t.2)) u) v
    (∀ t v, L.foldl (fun u i => NormedSpace.exp (-flightFramePart (g i t.1 t.2)) u)
      (A t v) = v) ∧
    ∃ B ≥ (1:ℝ), (∀ t ∈ K, ∀ u v, ‖A t u - A t v‖ ≤ B * ‖u-v‖) ∧
    ∃ D : Bool → Component → Component → Time → ℝ → Op,
      (∀ s i j, FlightFrameLeftForm I K (D s i j)) ∧
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ j, FlightFrameMoment l p N (u j) L) →
      let v := fun s i => ∑ j, D s i j t l (u j)
      ‖A t (V u) - V (fun i => v false i + flightFrameJ (v true i))‖ ≤ C*L*(l⁻¹)^r := by
  intro A
  constructor
  · intro t v
    dsimp only [A]
    clear A hL
    induction L with
    | nil => rfl
    | cons i L ih =>
      let T := flightFramePart (g i t.1 t.2)
      have hCancel (w : amplitudeSpace) : NormedSpace.exp (-T) (NormedSpace.exp T w) = w :=
        (frameExponentialEquiv T).symm_apply_apply w
      simp only [List.foldr_cons, List.foldl_cons]
      change L.foldl (fun u j => NormedSpace.exp (-flightFramePart (g j t.1 t.2)) u)
        (NormedSpace.exp (-T) (NormedSpace.exp T
          (L.foldr (fun j u => NormedSpace.exp (flightFramePart (g j t.1 t.2)) u) v))) = v
      rw [hCancel]
      exact ih
  have hJ := flight_frame_J.1
  have hProduct :
      ∃ B ≥ (1:ℝ), (∀ t ∈ K, ∀ u v : amplitudeSpace,
        ‖L.foldr (fun i w => NormedSpace.exp (flightFramePart (g i t.1 t.2)) w) u -
          L.foldr (fun i w => NormedSpace.exp (flightFramePart (g i t.1 t.2)) w) v‖ ≤
          B * ‖u-v‖) ∧
      ∃ P : Time → Slots → amplitudeSpace,
        (∀ i, FlightFrameColumn I K flightFrameJ 0 (fun t u => U (P t u) i)) ∧
      ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {M : ℝ}, 0 ≤ M →
        (∀ j, FlightFrameMoment l p N (u j) M) →
        ‖L.foldr (fun i w => NormedSpace.exp (flightFramePart (g i t.1 t.2)) w) (V u) -
          P t u‖ ≤ C*M*(l⁻¹)^(2*r) := by
    clear A
    induction L with
    | nil =>
      refine ⟨1, le_rfl, ?_, fun _ u => V u, FlightFrameColumn.screen hU hV, 0, 0, le_rfl, ?_⟩
      · intros
        simp only [List.foldr_nil, one_mul, le_refl]
      · intros
        simp only [List.foldr_nil, sub_self, norm_zero, zero_mul, le_refl]
    | cons i L ih =>
      obtain ⟨B, hB, hLip, P, hP, N, C, hC, hPrevious⟩ :=
        ih (fun j hj => hL j (List.mem_cons_of_mem i hj))
      obtain ⟨hm, hg⟩ := hL i (List.mem_cons_self ..)
      let T (t : Time) := flightFramePart (g i t.1 t.2)
      obtain ⟨W, hW₀, hW⟩ := hg.bound hK hKI
      have hX (t : Time) (ht : t ∈ K) : ‖NormedSpace.exp (T t)‖ ≤ Real.exp W :=
        (frameExponential_norm (A := FrameOp) ContinuousLinearMap.norm_id_le (T t)).trans
          (Real.exp_le_exp.mpr (hW t ht))
      have hStep {n : ℕ} {S : Time → Slots → amplitudeSpace}
          (hS : ∀ j, FlightFrameColumn I K flightFrameJ n (fun t u => U (S t u) j)) (j : Component) :
          FlightFrameColumn I K flightFrameJ (n+1) (fun t u => U (T t (S t u)) j) := by
        have hNeg := flight_frame_adjustment_column hJ hU hI hK hKI hm hg hS j
        refine (hNeg.scale (c := (-1 : ℝ)) (by norm_num)).congr ?_
        intro t _ u
        simp only [T, neg_apply, map_neg, Pi.neg_apply, neg_one_smul, neg_neg]
      obtain ⟨Q, hQ, M, D, hD, hTail⟩ := flight_frame_column_exponential hVU hJ hI hK hKI
        (T := T) hW hStep (A := P) hP r
      refine ⟨Real.exp W * B, one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hW₀) hB,
        ?_, Q, hQ, max N M, Real.exp W*C+D, by positivity, ?_⟩
      · intro t ht u v
        let X := NormedSpace.exp (T t)
        let w (v : amplitudeSpace) :=
          L.foldr (fun i z => NormedSpace.exp (flightFramePart (g i t.1 t.2)) z) v
        change ‖X (w u) - X (w v)‖ ≤ _
        rw [← X.map_sub, mul_assoc]
        exact (X.le_opNorm _).trans
          (mul_le_mul (hX t ht) (hLip t ht u v) (norm_nonneg _) (Real.exp_nonneg _))
      · intro t ht l hl p hp hp' u b hb hu
        let X := NormedSpace.exp (T t)
        let v := L.foldr (fun j w => NormedSpace.exp (flightFramePart (g j t.1 t.2)) w) (V u)
        have hOld : ‖v - P t u‖ ≤ C*b*(l⁻¹)^(2*r) :=
          hPrevious t ht hl p hp hp' hb (fun j => (hu j).lower (le_max_left ..))
        have hNew := hTail t ht hl p hp hp' hb (fun j => (hu j).lower (le_max_right ..))
        change ‖X v - Q t u‖ ≤ _
        calc
          _ ≤ ‖X v - X (P t u)‖ + ‖X (P t u) - Q t u‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ Real.exp W * (C*b*(l⁻¹)^(2*r)) + D*b*(l⁻¹)^(2*r) := by
            rw [← X.map_sub]
            exact add_le_add ((X.le_opNorm _).trans
              (mul_le_mul (hX t ht) hOld (norm_nonneg _) (Real.exp_nonneg _))) hNew
          _ = _ := by simp only [add_mul, mul_assoc]
  obtain ⟨B, hB, hLip, P, hP, N, C, hC, hPrevious⟩ := hProduct
  obtain ⟨D, hD, M, Q, hQ, hFit⟩ := flight_frame_column_fit hVU hJ hI hK hKI hP r
  refine ⟨B, hB, hLip, D, hD, max N M, C+Q, add_nonneg hC hQ, ?_⟩
  intro t ht l hl p hp hp' u b hb hu v
  have hlOne : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hPower : (l⁻¹)^(2*r) ≤ (l⁻¹)^r :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hlOne))
      (inv_le_one_of_one_le₀ hlOne) (by omega)
  have hFirst : ‖A t (V u) - P t u‖ ≤ C*b*(l⁻¹)^r :=
    (hPrevious t ht hl p hp hp' hb (fun j => (hu j).lower (le_max_left ..))).trans
      (mul_le_mul_of_nonneg_left hPower (mul_nonneg hC hb))
  have hSecond := hFit t ht hl p hp hp' hb (fun j => (hu j).lower (le_max_right ..))
  calc
    _ ≤ ‖A t (V u) - P t u‖ + ‖P t u - V (fun i => v false i + flightFrameJ (v true i))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C*b*(l⁻¹)^r + Q*b*(l⁻¹)^r := add_le_add hFirst hSecond
    _ = _ := by rw [add_mul, add_mul]

end QG.Scalar.Fields
