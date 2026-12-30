import QG.Scalar.Scattering.Clustering.FastScalarBranch
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Free-energy and spin support of the sharp scalar opening columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Fields

open private fastScalarBranchFiltered from QG.Scalar.Scattering.Clustering.FastScalarBranch
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject

/-- At occupation three the annular scalar branches have total free energy
at most four times the annular upper radius in physical units. If their
nonzero coefficients carry one tensor, the vector has exactly two scalars. -/
theorem fastScalar_support {c : Constants} (x : Realized c) (v : x.H.E)
    (hn : x.F.number.P {3} v = v) (t : ℝ) (cut : ShearCut) (D : RareGapCut)
    {δ R : ℝ} (_hR : 0 < R) (L : ℝ) {ι : Type} [Fintype ι] (g : ι → Sector 2)
    (hSupport : ∀ b p a, g b p a ≠ 0 → ∀ j, ‖p j‖ ∈ Set.Icc δ R)
    (σ : ι → Equiv.Perm (Fin 3)) (α β : ι → Spins 3 → ℂ) (i j : ι → Spins 3 → Axis)
    (hs : ∀ b a, α b a ≠ 0 ∨ β b a ≠ 0 → spinTensorCount a = 1)
    (hWave : ∀ᵐ k ∂volume, ∀ a, x.F.wave 3 v k a =
      ∑ b, cis (t * rareSplitGap (k (σ b 0), k (σ b 1))) *
        fastScalarBranch c cut D δ R (α b a) (β b a) (i b a) (j b a) L (g b) (k ∘ σ b)) :
    boundedEnergy x (4 * c.hbar * R) v ∧ fastTwoScalars x v = v := by
  classical
  have hOccupied : ∀ᵐ k : Shell 3 ∂volume, ∀ a, x.F.wave 3 v k a ≠ 0 →
      (freeTotal c.hbar k).1 ≤ 4 * c.hbar * R ∧ spinTensorCount a = 1 := by
    filter_upwards [hWave] with k hk a ha
    rw [hk a] at ha
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    let z : Shell 3 := k ∘ σ b
    have hBranch : fastScalarBranch c cut D δ R (α b a) (β b a) (i b a) (j b a) L (g b) z ≠ 0 :=
      right_ne_zero_of_mul hb
    have hTensor : ‖z 0‖ ∈ Set.Icc δ R := by
      by_contra hz
      exact hBranch (by simp [fastScalarBranch, fastScalarBranchFiltered, hz])
    have hInput : g b ![z 0 + z 1, z 2] (fun _ => sc) ≠ 0 := by
      intro hz
      exact hBranch (by simp [fastScalarBranch, fastScalarBranchFiltered, hz])
    have hSpin : α b a ≠ 0 ∨ β b a ≠ 0 := by
      by_contra hz
      obtain ⟨hα, hβ⟩ := not_or.mp hz
      exact hBranch (by simp [fastScalarBranch, fastScalarBranchFiltered, not_ne_iff.mp hα,
        not_ne_iff.mp hβ])
    have hParent : ‖z 0 + z 1‖ ∈ Set.Icc δ R := hSupport b _ _ hInput 0
    have hSpectator : ‖z 2‖ ∈ Set.Icc δ R := hSupport b _ _ hInput 1
    have hScalar : ‖z 1‖ ≤ 2 * R := by
      calc
        ‖z 1‖ = ‖(z 0 + z 1) - z 0‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖z 0 + z 1‖ + ‖z 0‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith only [hParent.2, hTensor.2]
    refine ⟨?_, hs b a hSpin⟩
    calc
      (freeTotal c.hbar k).1 = ∑ l : Fin 3, c.hbar * ‖z l‖ := by
        rw [Boson.freeTotal_time]
        exact (Equiv.sum_comp (σ b) (fun l => c.hbar * ‖k l‖)).symm
      _ = c.hbar * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) := by rw [Fin.sum_univ_three]; ring
      _ ≤ c.hbar * (4 * R) := mul_le_mul_of_nonneg_left
        (by linarith only [hTensor.2, hScalar, hSpectator.2]) c.quantum.le
      _ = 4 * c.hbar * R := by ring
  have hOther {n : ℕ} (h : n ≠ 3) : x.F.wave n v =ᵐ[volume] 0 :=
    fastSharp_other (i := 3) hn h
  constructor
  · unfold boundedEnergy
    apply wave_extensionality x.F
    intro n
    have hEnergy := energy_wave x (E := Set.Iic (4 * c.hbar * R)) measurableSet_Iic n v
    by_cases h : n = 3
    · subst n
      filter_upwards [hEnergy, hOccupied] with k hk hOcc
      rw [hk, Set.mem_Iic]
      by_cases hCap : (freeTotal c.hbar k).1 ≤ 4 * c.hbar * R
      · rw [ite_eq_left hCap]
      · rw [ite_eq_right hCap]
        symm
        funext a
        by_contra hne
        exact hCap (hOcc a hne).1
    · filter_upwards [hEnergy, hOther h] with k hk hZero
      simp only [hk, hZero, Pi.zero_apply, ite_self]
  · apply wave_extensionality x.F
    intro n
    by_cases h : n = 3
    · subst n
      filter_upwards [fastTwoScalars_wave x 3 v, hOccupied] with k hk hOcc
      rw [hk]
      funext a
      by_cases ha : x.F.wave 3 v k a ≠ 0
      · simp [(hOcc a ha).2]
      · simp [not_ne_iff.mp ha]
    · filter_upwards [fastTwoScalars_wave x n v, hOther h] with k hk hZero
      rw [hk, hZero]
      funext a
      simp

end QG.Scalar.Scattering
