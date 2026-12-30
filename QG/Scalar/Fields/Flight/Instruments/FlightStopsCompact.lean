import QG.Scalar.Fields.Flight.Instruments.FlightOrbitCompact

/-! Compactness of the two-time reached columns. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

theorem FlightCompactOperators.reached {Y : Hilbert} {D : Set (Op Y)}
    (hD : FlightCompactOperators D) {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ {a b : ℝ} (U : ℝ → Unitary Y Y) (G : ℝ → Op Y),
      (∀ s v, HasDerivAt (fun r => U r v) (G s (U s v)) s) →
      (∀ s ∈ Icc a b, ∀ r : ℝ, |r| ≤ b-a → (r:ℂ) • G s ∈ D) →
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ v ∈ V, U u ((U t).symm v) ∈ W := by
  obtain ⟨W, hW, hReach⟩ := hD.orbits hV
  refine ⟨W, hW, ?_⟩
  intro a b U G hDeriv hGen t ht u hu v hv
  let d := u - t
  let clock (s : ℝ) := t + d * s
  let w := (U t).symm v
  let f (s : ℝ) := U (clock s) w
  let A (s : ℝ) : Op Y := (d : ℂ) • G (clock s)
  have hLength : |d| ≤ b - a := by
    apply abs_le.mpr
    dsimp only [d]
    exact ⟨by linarith [hu.1, ht.2], by linarith [ht.1, hu.2]⟩
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : clock s ∈ Icc a b := by
    have hEq : clock s = (1 - s) • t + s • u := by
      simp only [clock, d, smul_eq_mul]
      ring
    rw [hEq]
    exact (convex_Icc a b) ht hu (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hStart : f 0 = v := by simp [f, clock, w]
  have hPath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      A s ∈ D ∧ ‖f s‖ = ‖f 0‖ ∧ HasDerivAt f (A s (f s)) s := by
    refine ⟨hGen (clock s) (hTime s hs) d hLength, ?_, ?_⟩
    · simp only [f, LinearIsometryEquiv.norm_map]
    · have hClock : HasDerivAt clock d s := by
        simpa only [clock, mul_one] using (((hasDerivAt_id' s).const_mul d).const_add t)
      have hChain := (hDeriv (clock s) w).scomp s hClock
      change HasDerivAt f (d • G (clock s) (f s)) s at hChain
      have hScalar : d • G (clock s) (f s) = (d : ℂ) • G (clock s) (f s) :=
        RCLike.real_smul_eq_coe_smul (K := ℂ) d _
      rw [hScalar] at hChain
      exact hChain
  have hEnd : clock 1 = u := by simp [clock, d]
  have hResult := hReach f A (hStart.symm ▸ hv) hPath 1 ⟨zero_le_one, le_rfl⟩
  simpa only [f, hEnd, w] using hResult

end QG.Scalar.Fields
