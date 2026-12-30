import QG.Scalar.Measurements.Survey.Estimation.PilotColumnTransferOccupied

/-! Transfer from the weighted occupied column errors to the ideal record law. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories childEquiv)
open private histories_zero from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

theorem pilot_occupied_cut_total (W : PilotCyclicKernel T) (σ : State x.H) (n : ℕ) (hn : n ≤ 6) :
    ∑ r : ↥(histories T n), pilotOccupiedMass T σ n r.val = 1 := by
  induction n with
  | zero =>
    erw [Finset.sum_coe_sort (histories T 0) (pilotOccupiedMass T σ 0), histories_zero]
    simp only [Finset.sum_singleton, pilot_occupied_mass_zero]
  | succ n ih =>
    let i : Fin 6 := ⟨n, by omega⟩
    change (∑ r : ↥(histories T (i.val+1)), pilotOccupiedMass T σ (i.val+1) r.val) = 1
    rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma]
    simp_rw [pilot_occupied_child_sum W]
    exact ih (by omega)

/-- Sum of squared errors before readout with the installed squared
arm weights. The ideal levels have the same mass as the occupied parent. -/
def pilotOccupiedColumnError (T : PilotPlan w P N L C) (σ : State x.H) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp) (i : Fin 6) (r : Record)
    (J : Iso x.H (pilotOccupiedCarrier x.H)) : ℝ :=
  let a := T.arms i r
  let ideal := pilotTransferIdeal a V (Canonical.Stations.phase S P a β.val) (d i r)
    J (pilotOccupiedMass T σ i.val r)
  ∑ j : Fin a.P, a.weights j ^ 2 * ‖pilotOccupiedLevel T σ i r j - ideal j‖ ^ 2

theorem pilot_occupied_column_error_nonneg (σ : State x.H) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp) (i : Fin 6) (r : Record)
    (J : Iso x.H (pilotOccupiedCarrier x.H)) :
    0 ≤ pilotOccupiedColumnError T σ S β V d i r J := by
  unfold pilotOccupiedColumnError
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- An error supplied on normalized parent columns is charged with the
actual parent mass. The identity also covers a vanishing parent column. -/
theorem pilot_occupied_column_error_of_scaled (σ : State x.H) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp) (i : Fin 6) (r : Record)
    (J : Iso x.H (pilotOccupiedCarrier x.H))
    (u : Fin (T.arms i r).P → (pilotOccupiedCarrier x.H).E)
    (hu : ∀ j, pilotOccupiedLevel T σ i r j =
      (Real.sqrt (pilotOccupiedMass T σ i.val r) : ℂ) • u j) :
    pilotOccupiedColumnError T σ S β V d i r J =
      pilotOccupiedMass T σ i.val r * ∑ j : Fin (T.arms i r).P, (T.arms i r).weights j ^ 2 *
        ‖u j - J (pilotIdealArmColumn (T.arms i r) V
          (Canonical.Stations.phase S P (T.arms i r) β.val) (d i r) j)‖ ^ 2 := by
  unfold pilotOccupiedColumnError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hq : 0 ≤ pilotOccupiedMass T σ i.val r := sq_nonneg _
  rw [hu j, pilotTransferIdeal, ← smul_sub, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  ring

/-- The native one-step defect is controlled by the actual pre-Fourier
level errors against an isometric copy of the ideal vacuum columns. -/
theorem pilot_ideal_occupied_branch_defect (σ : State x.H) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp)
    (henabled : ∀ i r, T.authorized i r) (i : Fin 6) (r : ↥(histories T i.val))
    (J : Iso x.H (pilotOccupiedCarrier x.H)) :
    pilotBranchDefect (pilotIdealKernel T S β V d henabled) (pilotOccupiedMass T σ) i r ≤
      (2 * Real.sqrt (pilotOccupiedMass T σ i.val r.val)) *
        Real.sqrt (pilotOccupiedColumnError T σ S β V d i r.val J) := by
  let W := pilotIdealKernel T S β V d henabled
  let a := T.arms i r.val
  let q := pilotOccupiedMass T σ i.val r.val
  let Φ := Canonical.Stations.phase S P a β.val
  let v := pilotTransferIdeal a V Φ (d i r.val) J q
  let u := pilotOccupiedLevel T σ i r.val
  have hq : 0 ≤ q := sq_nonneg _
  have hu : (∑ j : Fin a.P, a.weights j ^ 2 * ‖u j‖ ^ 2) = q :=
    pilot_occupied_level_total σ i r.val
  have hv : (∑ j : Fin a.P, a.weights j ^ 2 * ‖v j‖ ^ 2) = q := by
    simp only [v, pilot_transfer_ideal_level_norm a V Φ (d i r.val) J hq,
      ← Finset.sum_mul, a.normalized.1, one_mul]
  refine le_trans ?_ (pilot_transfer_columns_l1 a u v hq hu hv)
  change pilotBranchDefect W (pilotOccupiedMass T σ) i r ≤ _
  unfold pilotBranchDefect
  rw [← (pilotEnabledResidue W i r).sum_comp
    (fun m => |‖pilotTransferColumns a u m‖ ^ 2 - ‖pilotTransferColumns a v m‖ ^ 2|)]
  apply Finset.sum_le_sum
  intro m _
  have hW : W.weight i r.val m.val =
      ‖pilotArmColumns a (pilotIdealArmColumn a V Φ (d i r.val)) (pilotEnabledResidue W i r m)‖ ^ 2 :=
    pilot_ideal_kernel_weight T S β V d henabled i r.val (pilotEnabledResidue W i r m)
  rw [pilot_occupied_child_mass W, hW,
    show ‖pilotTransferColumns a v (pilotEnabledResidue W i r m)‖ ^ 2 = _ from
      pilot_transfer_ideal_residue a V Φ (d i r.val) J hq (pilotEnabledResidue W i r m)]

/-- The final unhalved error is bounded by two times the square root of
the total good column error at each step, plus twice the bad parent mass.
No lower bound on a positive prefix mass is needed. -/
theorem pilot_ideal_occupied_record_distance (σ : State x.H) (S : History → Tangent)
    (β : P.box) (V : Sectors x.H) (d : Fin 6 → Record → Amp)
    (henabled : ∀ i r, T.authorized i r) (good : Fin 6 → Record → Prop)
    (J : ∀ i, ↥(histories T i.val) → Iso x.H (pilotOccupiedCarrier x.H)) :
    pilotRecordDistance T (T.probability σ) (pilotCyclicWeight (pilotIdealKernel T S β V d henabled)) ≤
      ∑ i : Fin 6, (2 * Real.sqrt (∑ r : ↥(histories T i.val),
        if good i r.val then pilotOccupiedColumnError T σ S β V d i r.val (J i r) else 0) +
        2 * ∑ r : ↥(histories T i.val), if good i r.val then 0 else pilotOccupiedMass T σ i.val r.val) := by
  let W := pilotIdealKernel T S β V d henabled
  let mass := pilotOccupiedMass T σ
  have hTerminal : mass 6 = T.probability σ := funext (pilot_occupied_mass_terminal σ)
  rw [← hTerminal]
  refine (pilot_record_distance_le_defects W mass (pilot_occupied_mass_zero σ)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let q (r : ↥(histories T i.val)) := mass i.val r.val
  let E (r : ↥(histories T i.val)) :=
    if good i r.val then pilotOccupiedColumnError T σ S β V d i r.val (J i r) else 0
  let badMass (r : ↥(histories T i.val)) := if good i r.val then 0 else q r
  have hq (r : ↥(histories T i.val)) : 0 ≤ q r := sq_nonneg _
  have hE (r : ↥(histories T i.val)) : 0 ≤ E r := by
    dsimp only [E]
    split
    · exact pilot_occupied_column_error_nonneg σ S β V d i r.val (J i r)
    · rfl
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := q) (g := E) (r := fun r => Real.sqrt (q r) * Real.sqrt (E r))
    (fun r _ => hq r) (fun r _ => hE r)
    (fun r _ => by rw [mul_pow, Real.sq_sqrt (hq r), Real.sq_sqrt (hE r)])
  have hSq : (∑ r, Real.sqrt (q r) * Real.sqrt (E r)) ≤ Real.sqrt (∑ r, E r) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun r _ => hE r)]
    simpa only [q, mass, pilot_occupied_cut_total W σ i.val i.isLt.le, one_mul] using hCS
  calc
    _ ≤ ∑ r : ↥(histories T i.val),
        (2 * (Real.sqrt (q r) * Real.sqrt (E r)) + 2 * badMass r) := by
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : good i r.val
      · simpa only [E, badMass, ite_eq_left hr, mul_zero, add_zero, q, ← mul_assoc] using
          pilot_ideal_occupied_branch_defect σ S β V d henabled i r (J i r)
      · simpa only [E, badMass, ite_eq_right hr, Real.sqrt_zero, mul_zero, zero_add] using
          pilot_branch_defect_le_twice_mass W mass i r (hq r)
            (fun _ => sq_nonneg _) (pilot_occupied_child_sum W σ i r)
    _ = 2 * (∑ r, Real.sqrt (q r) * Real.sqrt (E r)) + 2 * ∑ r, badMass r := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hSq (by norm_num)) le_rfl

end QG.Scalar.Measurements.Stations
