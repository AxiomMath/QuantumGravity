import QG.Scalar.Measurements.Survey.Estimation.PilotConditionalMomentVacuum

/-! The ordinary displaced-vacuum conditional law on the native pilot tree. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open QG.Scalar.Laboratory.PilotChordInverse (divisor)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- One phase-modulated ordinary displaced-vacuum column. -/
def pilotIdealArmColumn (a : Arm w L) (V : Sectors x.H) (Φ : ℝ) (d : Amp)
    (p : Fin a.P) : x.H.E :=
  cis (-(p.val : ℝ) * Φ) • V.displacement (Real.sqrt p.val • d) V.vac

/-- On each native prefix, read the ideal columns with the same weights
and register as the installed arm. -/
def pilotIdealKernel (T : PilotPlan w P N L C) (S : History → Tangent) (β : P.box)
    (V : Sectors x.H) (d : Fin 6 → Record → Amp) (henabled : ∀ i r, T.authorized i r) :
    PilotCyclicKernel T where
  enabled := henabled
  weight i r m :=
    let a := T.arms i r
    if hm : m < a.P then
      ‖pilotArmColumns a (pilotIdealArmColumn a V (Canonical.Stations.phase S P a β.val) (d i r))
        ⟨m, hm⟩‖ ^ 2
    else 0
  nonneg i r m hm := by
    dsimp only
    rw [dite_eq_left hm]
    exact sq_nonneg _
  normalized i r := by
    dsimp only
    simp only [dite_eq_left (Fin.isLt _), Fin.eta]
    apply pilot_arm_columns_normalized
    intro p
    rw [pilotIdealArmColumn, norm_smul, (V.displacement _).norm_map, V.vac_norm]
    simp [cis, Complex.norm_exp]

theorem pilot_ideal_kernel_weight (T : PilotPlan w P N L C) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp)
    (henabled : ∀ i r, T.authorized i r) (i : Fin 6) (r : Record) (m : Fin (T.arms i r).P) :
    (pilotIdealKernel T S β V d henabled).weight i r m.val =
      ‖pilotArmColumns (T.arms i r)
        (pilotIdealArmColumn (T.arms i r) V (Canonical.Stations.phase S P (T.arms i r) β.val)
          (d i r)) m‖ ^ 2 := by
  simp only [pilotIdealKernel, dite_eq_left m.isLt, Fin.eta]

/-- For a fixed smooth nonzero inner bump and order, the conditional
moment of the divided chord is bounded uniformly in the plan, phase,
and valid impulse at the current native prefix. -/
theorem pilot_ideal_kernel_moment (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ P₀ : ℕ,
      ∀ (T : PilotPlan w P N L C) (S : History → Tangent) (β : P.box)
        (V : Sectors x.H), x.F = V.fock c.hbar →
      ∀ (d : Fin 6 → Record → Amp) (henabled : ∀ i r, T.authorized i r)
        (i : Fin 6) (r : ↥(histories T i.val)),
        let a := T.arms i r.val
        P₀ ≤ a.P → a.sample = f → Amplitude (d i r.val) →
        (∑ m : Fin a.P, (pilotIdealKernel T S β V d henabled).weight i r.val m.val *
          (pilotConditionalChord S T β i r.val m.val) ^ p) ≤
          B * (((a.P : ℝ)⁻¹ + normAmp (d i r.val) / Real.sqrt a.P) / |divisor T r.val i|) ^ p := by
  obtain ⟨B, hB, P₀, hVac⟩ := pilot_arm_columns_vacuum_chord_moment (w := w) (L := L) f hf hs hne p
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, P₀, ?_⟩
  intro T S β V hF d henabled i r
  dsimp only
  intro hP hf' hd
  let a := T.arms i r.val
  let t := (a.P : ℝ)⁻¹ + normAmp (d i r.val) / Real.sqrt a.P
  let Φ := Canonical.Stations.phase S P a β.val
  have hStone := w.ordinary (d i r.val) hd
  rw [hF] at hStone
  have hEven := hVac a hP hf' V hd hStone (LinearIsometryEquiv.refl ℂ x.H.E) Φ
  have ht : 0 ≤ t := by
    dsimp only [t, normAmp]
    positivity
  apply pilot_conditional_chord_of_even (pilotIdealKernel T S β V d henabled) (S := S)
    β i r p hB (div_nonneg ht (abs_nonneg _))
  have he (m : Fin a.P) :
      pilotConditionalChord S T β i r.val m.val =
        ‖pilotCyclicOutcome m - cis (-Φ)‖ / |divisor T r.val i| := by
    simp only [pilotConditionalChord, pilotCyclicOutcome, Φ, a, norm_div, Complex.norm_real,
      Real.norm_eq_abs]
  simp_rw [he, pilot_ideal_kernel_weight, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  have hColumn : (fun q : Fin a.P => cis (-(q.val : ℝ) * Φ) •
      V.displacement (Real.sqrt q.val • d i r.val) V.vac) =
      pilotIdealArmColumn a V Φ (d i r.val) := rfl
  simp only [LinearIsometryEquiv.coe_refl, id_eq, hColumn] at hEven
  simpa only [a, Φ, t, mul_comm] using hEven

end QG.Scalar.Measurements.Stations
