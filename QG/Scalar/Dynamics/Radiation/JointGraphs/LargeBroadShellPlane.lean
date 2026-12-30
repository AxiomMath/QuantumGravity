import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPlane
import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference

/-! Additive radial transfer on a single reference shell at any nonnegative energy ceiling. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private globalPlane_symmetry_block from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPlane
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
open private project_add_compl from QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The reference shell transfers at most twice the one-leg bound of a
nonnegative radial additive observable on its physical momentum shell. -/
theorem broad_shell_plane
    {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {D : ℝ} (hD : 0 ≤ D) (i : ℕ) :
    ∀ (B : ShellObservable ℝ) (g : Space3 → ℝ),
      (∀ n (k : Shell n), B.value n k = ∑ j, g (k j)) →
      (∀ k l, ‖k‖ = ‖l‖ → g k = g l) → (∀ k, 0 ≤ g k) →
      ∀ (M : ℝ), (∀ k, ‖k‖ ≤ 6 / r (w.d + i) → g k ≤ M) →
      ∀ (t : ℝ) (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
        (B.spectral completedSectors).P (Iic t) v = v →
        let F := broadReference C w hD i
        (B.spectral completedSectors).P (Iic (t + 2 * M)) (F v) = F v := by
  intro B g hB hRad hNonneg M hSmall t n v hv hIn F
  let S := completedSectors
  let s := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  let E (a : ℕ) : Op completedHilbert := orderedCount S a
  let P := (B.spectral S).P (Iic t)
  let X := (B.spectral S).P (Ioi (t+2*M))
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hN (a : ℕ) : Commute X (E a) :=
    wickVertexDyadic_observable_event_comp S B ShellObservable.number measurableSet_Ioi (measurableSet_singleton _)
  have hN' (a : ℕ) : Commute (E a) P :=
    wickVertexDyadic_observable_event_comp S ShellObservable.number B (measurableSet_singleton _) measurableSet_Iic
  have hQ : Commute X Q :=
    wickVertexDyadic_observable_event_comp S B (ShellObservable.charge c.hbar)
      measurableSet_Ioi (measurable_fst measurableSet_Iic)
  have hQ' : Commute Q P :=
    wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar) B
      (measurable_fst measurableSet_Iic) measurableSet_Iic
  have hBlocks (a b : ℕ) : X * (E a * F * E b) * P = 0 := by
    by_cases hab : ∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)
    · obtain ⟨m, hm⟩ := hab
      obtain ⟨T, hT, hBlock⟩ := idealColourCut_reference_plane C (ramp c)
        (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w S D i m
        (broadReferenceRow C w hD i) (broad_reference_row C w hD i)
      let V := wickVertexDyadic_physicalSymmetry S T
      have hZero : X * V * P = 0 :=
        globalPlane_symmetry_block (m := m) C c (ramp c) (profile c) ℓ hs (w.I i) S
          B hB hRad hNonneg hSmall t T hT
      have hEq : E a * F * E b = E a * (Q * V * Q) * E b := by
        rw [mul_assoc (E a) F (E b), mul_assoc (E a) (Q * V * Q) (E b), mul_assoc Q V Q]
        exact hBlock a b hm
      rw [hEq]
      calc
        _ = (X * (E a * Q)) * V * ((Q * E b) * P) := by simp only [mul_assoc]
        _ = (E a * Q) * (X * V * P) * (Q * E b) := by
          rw [((hN a).mul_right hQ).eq, (hQ'.mul_left (hN' b)).eq]
          simp only [mul_assoc]
        _ = 0 := by rw [hZero, mul_zero, zero_mul]
    · have hZero : E a * F * E b = 0 := by
        rw [mul_assoc]
        change (E a).comp (F.comp (E b)) = 0
        exact wickVertexDyadic_projectedWindow_nonadjacent C c (ramp c) (profile c) s ℓ
          (w.I i) S (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i)
          D (w.C₁/s) (w.C₂/s^2) (broadReferenceRow C w hD i) (broad_reference_row C w hD i) hab
      rw [hZero, mul_zero, zero_mul]
  have hLow : v ∈ orderedLow S n := (field_count_iff (x := base c) S rfl).mpr hv
  have hAll (a : ℕ) : E a (X (F v)) = 0 := by
    have hComm : E a (X (F v)) = X (E a (F v)) :=
      DFunLike.congr_fun (hN a).eq.symm (F v)
    rw [hComm]
    have hSum : ∑ b ∈ Finset.range (n+1), E b (P v) = v := by
      rw [show P v = v from hIn]
      exact orderedLow_sum S hLow
    calc
      X (E a (F v)) = X (E a (F (∑ b ∈ Finset.range (n+1), E b (P v)))) := by rw [hSum]
      _ = 0 := by
        simp only [map_sum]
        apply Finset.sum_eq_zero
        intro b _
        exact DFunLike.congr_fun (hBlocks a b) v
  have hOut : X (F v) = 0 := by
    apply S.ext
    intro a
    have hWave := orderedCount_wave_same S a (X (F v))
    rw [show orderedCount S a (X (F v)) = 0 from hAll a] at hWave
    exact hWave.symm
  have hCompl := project_add_compl B (U := Iic (t+2*M)) measurableSet_Iic (F v)
  rw [compl_Iic, show (B.spectral completedSectors).P (Ioi (t+2*M)) (F v) = 0 from hOut,
    add_zero] at hCompl
  exact hCompl

end QG.Scalar.Dynamics.Radiation
