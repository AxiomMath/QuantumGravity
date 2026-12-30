import QG.Scalar.Fields.Flight.Instruments.FlightCompactClosure
import QG.Scalar.Fields.Flight.Instruments.FlightStopsCompact
import QG.Scalar.Fields.Flight.Instruments.FlightPilotStop

/-! A single compact set for both time orders of every ordinary pilot
level, with arbitrary spectator and changing durations. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Recognition Witness Canonical.Stations QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {K Y : Hilbert}

def FlightPilotSolution {l : ℝ} (A : Arm w l) (j : Fin A.P)
    (X : ℝ → Op x.H) (V : ℝ → Unitary x.H x.H) : Prop :=
  StationSolution (fun s => (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) • X s) A.start V

/-- No lower bound for the pulse duration is needed. Rescale the
differential equation in either time direction before applying the
strong compactness estimate. -/
theorem flight_pilot_orbit (J : Split x.H K Y) {D : Set (Op x.H)}
    (hD : FlightCompactOperators D) (H : ℝ)
    {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ {l : ℝ} (A : Arm w l) (j : Fin A.P),
      (∀ s, (A.stop-A.start) * (Real.sqrt A.P * |A.h s|) ≤ H) →
      ∀ (X : ℝ → Op x.H) (U : ℝ → Unitary x.H x.H),
      (∀ s ∈ tsupport A.h, X s ∈ D) → FlightPilotSolution A j X U →
      let R := fun s => stationPrefixIdleLift J (U s)
      ∀ t ∈ Icc A.start A.stop, ∀ s ∈ Icc A.start A.stop, ∀ v ∈ V,
        R s ((R t).symm v) ∈ W := by
  let E := (insert 0 {X | ∃ A ∈ D, ∃ z : ℂ, ‖z‖ ≤ H ∧ X = z • A} : Set (Op x.H))
  have hE : FlightCompactOperators E := hD.coefficients H
  obtain ⟨M,hM,hBound⟩ := hE.1
  obtain ⟨W,hW,hReach⟩ := (hE.idle J).reached hV
  refine ⟨W,hW,?_⟩
  intro l A j hScale X U hX hU R
  let τ := A.stop - A.start
  have hτ : 0 < τ := sub_pos.mpr A.forward
  let k (s : ℝ) := Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)
  let G (s : ℝ) := k s • X s
  have hGen (s r : ℝ) (hr : |r| ≤ τ) : (r:ℂ) • G s ∈ E := by
    by_cases hs : s ∈ tsupport A.h
    · refine Or.inr ⟨X s,hX s hs,(r:ℂ) * k s,?_,smul_smul _ _ _⟩
      have hj : Real.sqrt j.val ≤ Real.sqrt A.P :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)
      simp only [k,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hr (mul_le_mul_of_nonneg_right hj (abs_nonneg _))
        (by positivity) hτ.le).trans (hScale s)
    · exact Or.inl (by simp [G,k,image_eq_zero_of_notMem_tsupport hs])
  have hRate (s : ℝ) : ‖G s‖ ≤ M / τ := by
    have h := hBound _ (hGen s τ (abs_of_pos hτ).le)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ,mul_comm] at h
    exact (le_div_iff₀ hτ).mpr h
  have hDeriv := (stationCopyDerivative J U G (div_nonneg hM hτ.le) hRate hU.2).2
  refine hReach R (fun s => J.left.pull (G s)) hDeriv ?_
  intro s _ r hr
  exact ⟨_,hGen s r hr,map_smul J.left.pull _ _⟩

end QG.Scalar.Fields
