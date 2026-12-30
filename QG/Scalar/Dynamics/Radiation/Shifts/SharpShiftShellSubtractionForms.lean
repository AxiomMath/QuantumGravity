import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionReachTail
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActive

/-! Weighted form estimates reduce to the two literal finite generator
sums on the same bounded-energy and count-finite input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private shell_subtraction_outside_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

/-- The finite cutoffs are those read from the generator on the input
core. Summable row prices give an identical bound at each cutoff. -/
theorem shell_subtraction_form_from_rows
    {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (g : Interval c s visible first stage K near T C I)
    (W : Op completedHilbert) (hW : Commute ((base c).F.energy.P I) W)
    (f k : ℕ → ℝ) (hf : Summable f) (hk : Summable k)
    (hf₀ : ∀ j, 0 ≤ f j) (hk₀ : ∀ j, 0 ≤ k j)
    (hCommon : ∀ j ≥ visible, ∀ n (w : completedHilbert.E),
      (base c).F.energy.P I w = w → finiteCount (base c) n w →
      |(⟪W w,W (Complex.I • commonTerm c visible stage K n j w)⟫_ℂ).re| ≤ f j * ‖W w‖^2)
    (hSub : ∀ j ≥ first, ∀ n (w : completedHilbert.E),
      (base c).F.energy.P I w = w → finiteCount (base c) n w →
      |(⟪W w,W (Complex.I • subtractedTerm c s visible stage near (middle c visible stage) T j w)⟫_ℂ).re|
        ≤ k j * ‖W w‖^2)
    (v : completedHilbert.E) (hv : v ∈ collisionCore (base c))
    (y : completedHilbert.E) (hy : Graph g.generator.operator v y) :
    |(⟪W v,W (Complex.I • y)⟫_ℂ).re| ≤ ((∑' j, f j) + ∑' j, k j) * ‖W v‖^2 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P I
  let w := P v
  obtain ⟨n, D, hD, hn⟩ := hv
  obtain ⟨d, hd⟩ := exists_nat_ge D
  let a (j : ℕ) := commonTerm c visible stage K n j w
  let b (j : ℕ) := subtractedTerm c s visible stage near (middle c visible stage) T j w
  let U := commonIndices c visible d
  let V := subtractedIndices c first d
  have hRead : Graph g.generator.operator v (P ((∑ j ∈ U, a j) + ∑ j ∈ V, b j)) :=
    (g.series.readback hI) d n v (boundedEnergy_mono hd hD) hn
  have hy' : y = P ((∑ j ∈ U, a j) + ∑ j ∈ V, b j) := by
    obtain ⟨hy₁, hy₂⟩ := hy
    obtain ⟨hr₁, hr₂⟩ := hRead
    exact hy₂.symm.trans hr₂
  have hP : P.adjoint = P := E.symm I hI
  have hw : P w = w := by
    change (E.P I * E.P I) v = E.P I v
    rw [← E.inter _ _ hI hI, inter_self]
  have hwN : finiteCount (base c) n w := outer_energy_project_finiteCount hI hn
  have hComm (z : completedHilbert.E) : P (W z) = W (P z) := DFunLike.congr_fun hW.eq z
  have hPair (z : completedHilbert.E) : ⟪W v,W (Complex.I • P z)⟫_ℂ =
      ⟪W w,W (Complex.I • z)⟫_ℂ := by
    rw [← map_smul P, ← hComm, ← P.adjoint_inner_left, hP, hComm]
  have hNorm : ‖W w‖ ≤ ‖W v‖ := by
    rw [show W w = W (P v) from rfl, ← hComm]
    exact impulse_shell_projection_norm E hI (W v)
  let q (z : completedHilbert.E) : ℝ := (⟪W w,W (Complex.I • z)⟫_ℂ).re
  have hAdd (u z : completedHilbert.E) : q (u+z) = q u + q z := by
    simp only [q, smul_add, map_add, inner_add_right, Complex.add_re]
  have hSum (F : Finset ℕ) (z : ℕ → completedHilbert.E) : q (∑ j ∈ F, z j) = ∑ j ∈ F, q (z j) := by
    classical
    induction F using Finset.induction_on with
    | empty => simp [q]
    | insert i F hi ih => rw [Finset.sum_insert hi, hAdd, ih, Finset.sum_insert hi]
  rw [hy', hPair]
  change |q ((∑ j ∈ U, a j) + ∑ j ∈ V, b j)| ≤ _
  rw [hAdd, hSum, hSum]
  have hfFin : ∑ j ∈ U, f j ≤ ∑' j, f j := hf.sum_le_tsum U (fun j _ => hf₀ j)
  have hkFin : ∑ j ∈ V, k j ≤ ∑' j, k j := hk.sum_le_tsum V (fun j _ => hk₀ j)
  calc
    _ ≤ |∑ j ∈ U, q (a j)| + |∑ j ∈ V, q (b j)| := abs_add_le _ _
    _ ≤ (∑ j ∈ U, |q (a j)|) + ∑ j ∈ V, |q (b j)| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j ∈ U, f j * ‖W w‖^2) + ∑ j ∈ V, k j * ‖W w‖^2 :=
      add_le_add (Finset.sum_le_sum fun j hj => hCommon j (Finset.mem_Ico.mp hj).1 n w hw hwN)
        (Finset.sum_le_sum fun j hj => hSub j (Finset.mem_Ico.mp hj).1 n w hw hwN)
    _ ≤ ((∑' j, f j) + ∑' j, k j) * ‖W w‖^2 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add hfFin hkFin) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
      (add_nonneg (tsum_nonneg hf₀) (tsum_nonneg hk₀))

end QG.Scalar.Dynamics.Radiation
