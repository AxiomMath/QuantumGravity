import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionForms
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsRows
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

/-! The weighted finite generator estimate uses the original carrier
orthogonality and the fourfold overlap of the polarized windows. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)

namespace QG.Scalar.Dynamics.Radiation

open private wideSupport wideProjection_sq_sum from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private visibleProjection_star from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

theorem shell_subtraction_real_form_le_commutator {H : Hilbert} (W T : Op H) (v : H.E)
    (hReal : (⟪W v,T (W v)⟫_ℂ).im = 0) :
    |(⟪W v,W (Complex.I • T v)⟫_ℂ).re| ≤
      ‖⟪W v,W (T v) - T (W v)⟫_ℂ‖ := by
  rw [map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, abs_neg, inner_sub_right]
  have h := Complex.abs_im_le_norm (⟪W v,W (T v)⟫_ℂ - ⟪W v,T (W v)⟫_ℂ)
  rwa [Complex.sub_im, hReal, sub_zero] at h

private theorem shell_subtraction_visible_bessel (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (I : Finset ℕ) (v : completedHilbert.E) :
    ∑ i ∈ I, ‖outerVisibleCarrierProjection completedSectors c visible i stage v‖^2 ≤ ‖v‖^2 := by
  let P (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  have hP (i : ℕ) : IsStarProjection (P i) := visibleProjection_star c visible i stage
  have hApart : Pairwise fun i j => P i * P j = 0 := fun _ _ hij =>
    outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
  have hOrth : Pairwise fun i j => ⟪P i v,P j v⟫_ℂ = 0 := by
    intro i j hij
    rw [← ContinuousLinearMap.adjoint_inner_right, (hP i).isSelfAdjoint.adjoint_eq]
    change ⟪v,(P i * P j) v⟫_ℂ = 0
    rw [hApart hij, zero_apply, inner_zero_right]
  let Q := ∑ i ∈ I, P i
  have hQ : IsStarProjection Q := disjointProjections_sum P hP hApart I
  have hNorm : ‖Q v‖ ≤ ‖v‖ :=
    (Q.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hQ.norm_le _))
  change ∑ i ∈ I, ‖P i v‖^2 ≤ _
  rw [← norm_sum_sq (fun i => P i v) I hOrth, ← sum_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

/-- The exact graph readback combines the two form prices without a
summability assumption on individual physical dyad prices. -/
theorem shell_subtraction_form_from_overlap
    {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (g : Interval c s visible first stage K near T C I)
    (W : Op completedHilbert) (hW : Commute ((base c).F.energy.P I) W)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hCommon : ∀ j ≥ visible, ∀ n (w : completedHilbert.E),
      (base c).F.energy.P I w = w → finiteCount (base c) n w →
      |(⟪W w,W (Complex.I • commonTerm c visible stage K n j w)⟫_ℂ).re| ≤
        L₁ * ‖outerVisibleCarrierProjection completedSectors c visible j stage (W w)‖^2)
    (hSub : ∀ j ≥ first, ∀ n (w : completedHilbert.E),
      (base c).F.energy.P I w = w → finiteCount (base c) n w →
      |(⟪W w,W (Complex.I • subtractedTerm c s visible stage near (middle c visible stage) T j w)⟫_ℂ).re|
        ≤ L₂ * ‖(base c).F.energy.P (wideSupport c j) (W w)‖^2)
    (v : completedHilbert.E) (hv : v ∈ collisionCore (base c))
    (y : completedHilbert.E) (hy : Graph g.generator.operator v y) :
    |(⟪W v,W (Complex.I • y)⟫_ℂ).re| ≤ (L₁+4*L₂) * ‖W v‖^2 := by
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
    obtain ⟨_, hy₂⟩ := hy
    obtain ⟨_, hr₂⟩ := hRead
    exact hy₂.symm.trans hr₂
  have hP : P.adjoint = P := (E.symm I hI).adjoint_eq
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
    exact (fromSpectral E).toEvents.contract hI _
  let q (z : completedHilbert.E) : ℝ := (⟪W w,W (Complex.I • z)⟫_ℂ).re
  have hAdd (u z : completedHilbert.E) : q (u+z) = q u + q z := by
    simp only [q, smul_add, map_add, inner_add_right, Complex.add_re]
  have hSum (F : Finset ℕ) (z : ℕ → completedHilbert.E) : q (∑ j ∈ F, z j) = ∑ j ∈ F, q (z j) := by
    induction F using Finset.induction_on with
    | empty => simp [q]
    | insert i F hi ih => rw [Finset.sum_insert hi, hAdd, ih, Finset.sum_insert hi]
  let p₁ (j : ℕ) := ‖outerVisibleCarrierProjection completedSectors c visible j stage (W w)‖^2
  let p₂ (j : ℕ) := ‖E.P (wideSupport c j) (W w)‖^2
  rw [hy', hPair]
  change |q ((∑ j ∈ U, a j) + ∑ j ∈ V, b j)| ≤ _
  rw [hAdd, hSum, hSum]
  calc
    _ ≤ |∑ j ∈ U, q (a j)| + |∑ j ∈ V, q (b j)| := abs_add_le _ _
    _ ≤ (∑ j ∈ U, |q (a j)|) + ∑ j ∈ V, |q (b j)| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j ∈ U, L₁*p₁ j) + ∑ j ∈ V, L₂*p₂ j :=
      add_le_add (Finset.sum_le_sum fun j hj => hCommon j (Finset.mem_Ico.mp hj).1 n w hw hwN)
        (Finset.sum_le_sum fun j hj => hSub j (Finset.mem_Ico.mp hj).1 n w hw hwN)
    _ = L₁*(∑ j ∈ U, p₁ j) + L₂*(∑ j ∈ V, p₂ j) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ L₁*‖W w‖^2 + L₂*(4*‖W w‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (shell_subtraction_visible_bessel c visible stage U _) hL₁)
        (mul_le_mul_of_nonneg_left (wideProjection_sq_sum c V _) hL₂)
    _ = (L₁+4*L₂) * ‖W w‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (by positivity)

end QG.Scalar.Dynamics.Radiation
