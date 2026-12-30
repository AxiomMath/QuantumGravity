import QG.Scalar.Scattering.SoftLimits.Packets.SoftScalarResidue
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalPair
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot

/-! Uniform removal of the angular cutoff in the scaled scalar residue. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private future_smul from QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
open private direction_opposite from QG.Scalar.Scattering.Collision.Angular.PairAngles
open private hardShift_direction_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
open private rest_dilate unitDirection_dilate Tsoft_dilate
  from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-- On a matched hard set, small positive dilation puts the scalar angle
cutoff on its plateau uniformly and leaves exactly the degree-two tree factor. -/
theorem softScalarScaled (A : CollisionData) (c : Constants) {P Q : Set (Shell 2)}
    (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q : Shell 3,
      softNominalPair q ∈ Q → total p = total q →
      total (softNominalPair q) = total q → total (firstTwo q) ∈ futureCone →
      ‖direction q‖ = 1 → q 2 ≠ 0 → ∀ i j : Axis,
      let T := fun z : Shell 2 => ∑ b, Tsoft (nullVec (z b)) (unitDirection (q 2)) i j
      ((Real.sqrt 3 * ‖q 2‖ * softLastScalar A c (a • p) (a • q) i j : ℝ) : ℂ) =
        ((a^2 : ℝ) : ℂ) * (treeEntry c p (softNominalPair q) (fun _ => sc) (fun _ => sc) / 2) *
          ((c.vertex / 2 * (T p - T (softNominalPair q)) : ℝ) : ℂ) := by
  obtain ⟨_, _, δ, _, _, hδ, _, hControl⟩ := scalar_hard_controls c h
  have hMassCont : Continuous (fun p : Shell 2 => invariantMass (total p) / c.mass) := by
    unfold invariantMass total nullVec minkowski
    fun_prop
  obtain ⟨B, hB⟩ := h.1.bddAbove_image hMassCont.continuousOn
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let L := 2 / (4 * δ)
  filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-L)) hM)]
    with a ha p hp q hq hCon hNominalTotal hFirst hn hl i j T
  let y := softNominalPair q
  have hyTotal : total y = total p := hNominalTotal.trans hCon.symm
  have hSigned : ∑ l, signedLegs p y l = 0 := by rw [signedLegs_sum_eq, hyTotal, sub_self]
  obtain ⟨hpCone, _, _, hFloor⟩ := hControl p hp y hq hSigned
  have hqCone : total q ∈ futureCone := hCon ▸ hpCone
  let θ : Angle := ⟨direction q, mem_sphere_zero_iff_norm.mpr hn⟩
  have hy : y = boostedRestPair (total p) θ := by
    change boostedRestPair (total q) θ = _
    rw [hCon]
  let n := unitDirection (rest (total p) (nullVec (p 0))).2
  let b := ⟪n, direction q⟫_ℝ
  have hCos : pairCos p y (fun _ => sc) (fun _ => sc) = b := by
    simp only [pairCos, lead, ne_eq, not_true_eq_false, and_false, ite_false, hy,
      rest_boostedRestPair_spatial _ hpCone,
      direction_opposite _ (invariantMass_pos_of_future _ hpCone), ite_true]
    rfl
  have hAngle : 4 * δ ≤ 1 - b^2 := by
    change δ ≤ (1 - pairCos p y (fun _ => sc) (fun _ => sc)) / 2 *
      (1 - (1 - pairCos p y (fun _ => sc) (fun _ => sc)) / 2) at hFloor
    rw [hCos] at hFloor
    nlinarith only [hFloor]
  have hMass : 0 < invariantMass (total p) := invariantMass_pos_of_future _ hpCone
  have hRatio : invariantMass (total p) / c.mass ≤ M :=
    (hB (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  have hArg : 0 < invariantMass (total (a • p)) / c.mass := by
    rw [total_smul a ha.1.le, invariantMass_smul a ha.1.le]
    exact div_pos (mul_pos ha.1 hMass)
      (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity))
  have hArgLe : invariantMass (total (a • p)) / c.mass ≤ Real.exp (-L) := by
    rw [total_smul a ha.1.le, invariantMass_smul a ha.1.le, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hRatio ha.1.le).trans ((le_div_iff₀ hM).mp ha.2)
  have hLog : L ≤ |Real.log (invariantMass (total (a • p)) / c.mass)| := by
    have hle := (Real.log_le_iff_le_exp hArg).mpr hArgLe
    exact neg_le_neg_iff.mp ((neg_abs_le _).trans hle)
  have hCut : A.χ ((1 - b^2) * (1 + |Real.log (invariantMass (total (a • p)) / c.mass)|)) = 1 := by
    apply A.step.2.2
    calc
      2 = (4 * δ) * L := by dsimp only [L]; field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul hAngle (by linarith only [hLog]) (by dsimp only [L]; positivity)
        (le_trans (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ.le) hAngle)
  have hComplement : total q - nullVec (q 2) = total (firstTwo q) := by
    simp [total, firstTwo, Fin.sum_univ_two, Fin.sum_univ_three]
  have hDirection : direction (a • q) = direction q :=
    hardShift_direction_smul ha.1 q hqCone (hComplement ▸ hFirst)
  have hConScaled : total (a • p) = total (a • q) := by
    simp only [total_smul a ha.1.le, hCon]
  have hIncoming :
      unitDirection (rest (total (a • p)) (nullVec ((a • p) 0))).2 = n := by
    simp only [total_smul a ha.1.le, Pi.smul_apply, nullVec_smul_nonneg ha.1.le,
      rest_dilate ha.1, Prod.smul_snd, unitDirection_dilate ha.1, n]
  have hOutgoing : unitDirection (rest (rest (total (a • p))
        (total (a • p) - nullVec ((a • q) 2)))
        (rest (total (a • p)) (nullVec ((a • q) 0)))).2 = direction q := by
    rw [hConScaled]
    exact hDirection
  have hyScaled : boostedRestPair (total (a • p)) θ = a • y := by
    rw [total_smul a ha.1.le, boostedRestPair_smul ha.1 _ hpCone θ, ← hy]
  have hTensor (z : Shell 2) :
      (∑ b, Tsoft (nullVec ((a • z) b)) (unitDirection ((a • q) 2)) i j) = a * T z := by
    simp only [Pi.smul_apply, nullVec_smul_nonneg ha.1.le, unitDirection_dilate ha.1,
      Tsoft_dilate ha.1, Matrix.smul_apply, smul_eq_mul, T, Finset.mul_sum]
  have hNorm : ‖(a • q) 2‖ = a * ‖q 2‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.1.le]
  have hMark : (a • q) 2 ≠ 0 := by
    rw [Pi.smul_apply]
    exact smul_ne_zero ha.1.ne' hl
  have hResidue := softScalarResidue A c (a • p) (a • q) i j
    (total_smul a ha.1.le p ▸ future_smul hpCone ha.1) hMark
    (by rwa [hOutgoing])
  dsimp only at hResidue
  rw [hIncoming, hOutgoing] at hResidue
  change ((Real.sqrt 3 * ‖(a • q) 2‖ * softLastScalar A c (a • p) (a • q) i j : ℝ) : ℂ) =
    (A.χ ((1 - b^2) * (1 + |Real.log (invariantMass (total (a • p)) / c.mass)|)) : ℂ) *
      (treeEntry c (a • p) (boostedRestPair (total (a • p)) θ) (fun _ => sc) (fun _ => sc) / 2) *
        ((c.vertex / 2 * ((∑ b, Tsoft (nullVec ((a • p) b)) (unitDirection ((a • q) 2)) i j) -
          ∑ b, Tsoft (nullVec (boostedRestPair (total (a • p)) θ b))
            (unitDirection ((a • q) 2)) i j) : ℝ) : ℂ) at hResidue
  rw [hCut, Complex.ofReal_one, one_mul, hyScaled, hTensor p, hTensor y, hNorm,
    treeEntry_dilate c a ha.1] at hResidue
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.1.ne')
  calc
    _ = ((Real.sqrt 3 * (a * ‖q 2‖) * softLastScalar A c (a • p) (a • q) i j : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    _ = _ := by
      rw [hResidue]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]
      ring

end QG.Scalar.Scattering
