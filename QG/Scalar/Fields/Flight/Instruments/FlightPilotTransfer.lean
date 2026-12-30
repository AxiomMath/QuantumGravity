import QG.Scalar.Fields.Flight.Instruments.FlightPilotOrbit
import QG.Scalar.Fields.Flight.Instruments.FlightWorkColumn

/-! Stopped pilot evolutions and both inserted powers on the same compact columns. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Recognition Canonical.Stations QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {K Y : Hilbert} {l : ℝ}

def flightPilotCut (z : Label) (A : Arm w l) (J : Split x.H K Y) (s : ℝ) : Op Y :=
  J.left.pull (pullOp ((entrance w z l).trans (x.wait (l*s)))
    (A.cut s * A.generator s * A.cut s))

/-- Strong comparison at every stop and both conjugated cuts at every
active stop. The second power uses the same level and the same return. -/
def FlightPilotMatch (z : Label) (A : Arm w l) (j : Fin A.P) (J : Split x.H K Y)
    (X : ℝ → Op x.H) (U : ℝ → Unitary x.H x.H) (V : Set Y.E) (ε : ℝ) : Prop :=
  ∀ v ∈ V, ∀ t ∈ Icc A.start A.stop,
    let F := flightPilotRun z A j J t
    let R := stationPrefixIdleLift J (U t)
    let B := flightPilotCut z A J t
    let Z := J.left.pull (X t)
    ‖F v - R v‖ ≤ ε ∧ ‖F.symm v - R.symm v‖ ≤ ε ∧
    (t ∈ tsupport A.h →
      ‖pullOp F B v - pullOp R Z v‖ ≤ ε ∧
      ‖pullOp F (B^2) v - pullOp R (Z^2) v‖ ≤ ε)

theorem flight_pilot_start (J : Split x.H K Y) {A : Arm w l} {j : Fin A.P}
    {X : ℝ → Op x.H} {U : ℝ → Unitary x.H x.H}
    (hU : FlightPilotSolution A j X U) (v : Y.E) :
    (stationPrefixIdleLift J (U A.start)).symm v = v := by
  have hOne : unitaryOp (U A.start) = 1 := ContinuousLinearMap.ext hU.1
  have hLift : unitaryOp (stationPrefixIdleLift J (U A.start)) = 1 := by
    rw [stationPrefixIdleLift_op,hOne,J.left.total]
  exact ((stationPrefixIdleLift J (U A.start)).symm_apply_eq).mpr
    (DFunLike.congr_fun hLift v).symm

/-- The comparison set precedes the tolerance and the physical norm
bound. The second use of the two-time orbit starts at the inserted
ordinary column, so the reverse path stays on ordinary compact sets. -/
theorem flight_pilot_transfer (J : Split x.H K Y) {D : Set (Op x.H)}
    (hD : FlightCompactOperators D) {H : ℝ} (hH : 0 < H)
    {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ M ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ {l : ℝ}, 0 < l → ∀ (z : Label) (A : Arm w l) (j : Fin A.P),
      (∀ k, SwitchTrace (A.H k) (l*A.start) (l*A.stop)) →
      (∀ s, (A.stop-A.start) * (Real.sqrt A.P * |A.h s|) ≤ H) →
      ∀ (X : ℝ → Op x.H) (U : ℝ → Unitary x.H x.H),
      (∀ s ∈ tsupport A.h, X s ∈ D) → FlightPilotSolution A j X U →
      (∀ s ∈ tsupport A.h,
        let B := flightPilotCut z A J s
        let Z := J.left.pull (X s)
        ‖B‖ ≤ M ∧ ∀ v ∈ W, ‖B v - Z v‖ ≤ δ ∧ ‖(B^2) v - (Z^2) v‖ ≤ δ) →
      FlightPilotMatch z A j J X U V ε := by
  obtain ⟨L,hL,hNorm⟩ := hD.1
  obtain ⟨W₀,hW₀,h₀⟩ := flight_pilot_orbit (w := w) J hD H hV
  obtain ⟨W₁,hW₁,h₁⟩ := (hD.idle J).image hW₀
  obtain ⟨W₂,hW₂,h₂⟩ := (hD.idle J).image hW₁
  obtain ⟨W₃,hW₃,h₃⟩ := flight_pilot_orbit (w := w) J hD H (hW₁.union hW₂)
  let W := W₀ ∪ W₃
  refine ⟨W,hW₀.union hW₃,?_⟩
  intro M hM ε hε
  let C := max M (M^2)
  have hC : 0 ≤ C := hM.trans (le_max_left _ _)
  let δ := ε / (C * H + 1 + H)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hCost : C * (H * δ) + δ + H * δ = ε := by
    rw [show C * (H * δ) + δ + H * δ = (C * H + 1 + H) * δ by ring]
    exact mul_div_cancel₀ ε (by positivity)
  have hSmall : H * δ ≤ ε := hCost ▸ le_add_of_nonneg_left (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro l hl z A j hTr hSize X U hX hU hCut
  let R := fun s => stationPrefixIdleLift J (U s)
  let F := flightPilotRun z A j J
  have hOrbit := h₀ A j hSize X U hX hU
  have hStart (v : Y.E) : (R A.start).symm v = v := flight_pilot_start J hU v
  have hSegment : A.start ∈ Icc A.start A.stop := left_mem_Icc.mpr A.forward.le
  have hStop (u : Y.E) (hu : ∀ s ∈ tsupport A.h, R s u ∈ W) :
      ∀ t ∈ Icc A.start A.stop, ‖F t u - R t u‖ ≤ H * δ :=
    flight_pilot_stop hl z A hTr j J X U hU hH hSize hL
      (fun s hs => hNorm _ (hX s hs)) hδ.le u
      (fun s hs => ((hCut s hs).2 _ (hu s hs)).1)
  intro v hv t ht
  have hForward (s : ℝ) (hs : s ∈ Icc A.start A.stop) : R s v ∈ W₀ := by
    have h : R s ((R A.start).symm v) ∈ W₀ := hOrbit A.start hSegment s hs v hv
    rwa [hStart] at h
  have hF := hStop v (fun s hs => Or.inl (hForward s (A.valid.2.1 hs))) t ht
  refine ⟨hF.trans hSmall,?_,?_⟩
  · have hBack := hStop ((R t).symm v)
      (fun s hs => Or.inl (hOrbit t ht s (A.valid.2.1 hs) v hv)) t ht
    change ‖(F t).symm v - (R t).symm v‖ ≤ ε
    rw [← (F t).norm_map,map_sub,(F t).apply_symm_apply,norm_sub_rev]
    rw [(R t).apply_symm_apply] at hBack
    exact hBack.trans hSmall
  intro ha
  let B := flightPilotCut z A J t
  let Z := J.left.pull (X t)
  have hZ : Z ∈ J.left.pull '' D := ⟨_, hX t ha, rfl⟩
  have hOne : Z (R t v) ∈ W₁ := h₁ _ hZ _ (hForward t ht)
  have hTwo : (Z^2) (R t v) ∈ W₂ := by
    rw [pow_two,mul_apply_eq_comp]
    exact h₂ _ hZ _ hOne
  have hReturn (Y₀ : Op Y) (hy : Y₀ (R t v) ∈ W₁ ∪ W₂) :
      ‖F t (pullOp (R t) Y₀ v) - R t (pullOp (R t) Y₀ v)‖ ≤ H * δ := by
    refine hStop _ (fun s hs => Or.inr ?_) t ht
    exact h₃ A j hSize X U hX hU t ht s (A.valid.2.1 hs) _ hy
  have hB : ‖B‖ ≤ M := (hCut t ha).1
  obtain ⟨hFirst,hSecond⟩ := (hCut t ha).2 _ (Or.inl (hForward t ht))
  refine ⟨(flight_work_column (F t) (R t) B Z v (hB.trans (le_max_left _ _)) hF
      hFirst (hReturn Z (Or.inl hOne))).trans hCost.le, ?_⟩
  have hBS : ‖B^2‖ ≤ C := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans ((mul_self_le_mul_self (norm_nonneg _) hB).trans
      ((pow_two M).symm.le.trans (le_max_right _ _)))
  exact (flight_work_column (F t) (R t) (B^2) (Z^2) v hBS hF hSecond
    (hReturn (Z^2) (Or.inr hTwo))).trans hCost.le

end QG.Scalar.Fields
