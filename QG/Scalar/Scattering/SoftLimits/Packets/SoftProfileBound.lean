import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandLift
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.Shifts.SoftShiftImage

/-! Uniform bound on the complementary formation multiplier, for arbitrary
Cartesian pair data in the laboratory frame. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

/-- Control both emitting lines on the observed hard pair. The time and
scale of the multiplier are free. -/
theorem hardShift_soft_profile (c : Constants) {U V : Set (Shell 2)} (hUV : Hard U V)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ C ≥ (0:ℝ), ∀ a t : ℝ, ∀ {u : Sector 2}, Ordered (cartesian c u) →
      let w := cartesian c (P.indicator (softShiftProfile c a t u))
      (∀ j, MemLp (fun k => w k j) 2 volume) ∧
        normSector w ≤ C * normSector (cartesian c u) := by
  intro P
  obtain ⟨hP,_,hcone,⟨D,hD,henergy⟩⟩ := softBand_data (R := R) hUV hr
  let A := |c.vertex| / (2 * r)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC,hlift⟩ := softBand_lift c hP hr (fun _ hk => hk.2.1)
    (show 0 ≤ A * (4 * D + 4 * D) by positivity)
  refine ⟨C,hC,fun a t u hu => ?_⟩
  let z : Sector 3 := softShiftProfile c a t (fun _ _ => 1)
  have hz (j) : Measurable (fun k => z k j) :=
    (softShift_measurable c 0 0 a t (u := fun _ _ => 1) (fun _ => measurable_const) j).2
  have hbound (k : Shell 3) (hk : k ∈ P) (j : Spins 3) : ‖z k j‖ ≤ A * (4 * D + 4 * D) := by
    have hp : (total (firstTwo k)).1 ≤ D := by
      have he := henergy k hk
      simp [total, nullVec, firstTwo, Fin.sum_univ_two, Fin.sum_univ_three] at he ⊢
      linarith [norm_nonneg (k 2)]
    have htr (s) := (norm_softTrace_le c a s (firstTwo k) (hcone k hk).2 (j 2)).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
    unfold z
    rw [softShiftProfile,mul_one,norm_mul]
    refine mul_le_mul ?_
      ((norm_sub_le _ _).trans (add_le_add (htr none) (htr (some t)))) (norm_nonneg _) hA
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*‖k 2‖)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hk.2.1 (by norm_num))
  have heq : softShiftProfile c a t u =
      fun k j => z k j * u (firstTwo k) (firstTwo j) := by
    funext k j
    simp only [z,softShiftProfile,mul_one]
  rw [heq]
  exact hlift hz hbound hu

end QG.Scalar.Scattering
