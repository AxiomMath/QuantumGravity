import QG.Scalar.Fields.Flight.Instruments.FlightPilotCompare

/-! A duration-weighted pilot comparison through the full installed arm. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Recognition Witness Canonical.Stations
open QG.Scalar.Measurements.Stations (StationSolution stationPrefixIdleLift)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Compare the pilot at each stop using the generator error on the support
of the pulse and the height scaled by the full arm duration. -/
theorem flight_pilot_stop {c : Constants} {x : Realized c} {w : Field x} {l : ℝ}
    (hl : 0 < l) (z : Label) (A : Arm w l)
    (h : ∀ j, SwitchTrace (A.H j) (l*A.start) (l*A.stop)) (j : Fin A.P)
    {K Y : Hilbert} (J : Split x.H K Y)
    (X : ℝ → Op x.H) (V : ℝ → Unitary x.H x.H)
    (hv : StationSolution (fun s =>
      (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) • X s) A.start V)
    {H B ε : ℝ} (hH : 0 < H)
    (hsize : ∀ s, (A.stop-A.start) * (Real.sqrt A.P * |A.h s|) ≤ H)
    (hB : 0 ≤ B) (hb : ∀ s ∈ tsupport A.h, ‖X s‖ ≤ B)
    (hε : 0 ≤ ε) (v : Y.E) :
    let W := fun s => stationPrefixIdleLift J (V s)
    let Z := fun s => pullOp ((entrance w z l).trans (x.wait (l*s)))
      (A.cut s * A.generator s * A.cut s)
    (∀ s ∈ tsupport A.h, ‖J.left.pull (Z s) (W s v) - J.left.pull (X s) (W s v)‖ ≤ ε) →
      ∀ s ∈ Icc A.start A.stop, ‖flightPilotRun z A j J s v - W s v‖ ≤ H * ε := by
  intro W Z hError
  let τ := A.stop-A.start
  let k (s : ℝ) := Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)
  let G (s : ℝ) := k s • X s
  have hτ : 0 < τ := sub_pos.mpr A.forward
  have hCap : 0 ≤ H / τ := div_nonneg hH.le hτ.le
  have hj : Real.sqrt j.val ≤ Real.sqrt A.P :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)
  have hCoeff (s : ℝ) : ‖k s‖ ≤ H / τ := by
    have hNorm : ‖k s‖ = Real.sqrt j.val * |A.h s| := by
      simp only [k, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (le_div_iff₀ hτ).mpr
    rw [hNorm, mul_comm _ τ]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (abs_nonneg _))
      hτ.le).trans (hsize s)
  have hOff {s : ℝ} (hs : s ∉ tsupport A.h) : k s = 0 := by
    simp [k, image_eq_zero_of_notMem_tsupport hs]
  have hBound : ∃ B' ≥ (0:ℝ), ∀ s ∈ Ioo A.start A.stop, ‖G s‖ ≤ B' := by
    refine ⟨H / τ * B, mul_nonneg hCap hB, fun s _ => ?_⟩
    by_cases hs : s ∈ tsupport A.h
    · dsimp only [G]
      rw [norm_smul]
      exact mul_le_mul (hCoeff s) (hb s hs) (norm_nonneg _) hCap
    · simpa only [G, hOff hs, zero_smul, norm_zero] using mul_nonneg hCap hB
  have hResidual (s : ℝ) (_hs : s ∈ Ioo A.start A.stop) :
      ‖J.left.pull (k s • Z s) (W s v) - J.left.pull (G s) (W s v)‖ ≤ H / τ * ε := by
    dsimp only [G]
    rw [map_smul, map_smul, smul_apply, smul_apply, ← smul_sub, norm_smul]
    by_cases hs : s ∈ tsupport A.h
    · exact mul_le_mul (hCoeff s) (hError s hs) (norm_nonneg _) hCap
    · simpa only [hOff hs, norm_zero, zero_mul] using mul_nonneg hCap hε
  have hCompare := flight_pilot_compare hl z A h j J G V hv hBound v hResidual
  intro s hs
  calc
    ‖flightPilotRun z A j J s v - W s v‖ ≤ (H / τ * ε) * (s-A.start) :=
      hCompare s hs
    _ ≤ (H / τ * ε) * τ :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) (mul_nonneg hCap hε)
    _ = H * ε := by rw [mul_comm (H / τ) ε, mul_assoc, div_mul_cancel₀ _ hτ.ne', mul_comm]

end QG.Scalar.Fields
