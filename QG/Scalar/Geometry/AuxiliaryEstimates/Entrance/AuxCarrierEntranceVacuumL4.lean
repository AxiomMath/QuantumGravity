import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFlatL4
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-! The physical vacuum operator controls second derivatives in `L⁴`. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def testAuxiliarySlots (u : AuxiliarySlot → Test) : Aux :=
  ((u (false,none), fun k => u (false,some k)), (u (true,none), fun k => u (true,some k)))

private def vacuumL4Test (c : Constants) (u : AuxiliarySlot → Test) : AuxiliarySlot → Test
  | (false,none) => (-c.gamma⁻¹) • testLap (u (false,none)) + (-2 / c.gamma) • testLap (u (true,none))
  | (false,some j) => (2 : ℝ) • ((2 * c.gamma) • testVectorLap (fun k => u (false,some k)) j +
      testVectorLap (fun k => u (true,some k)) j)
  | (true,none) => (-2 / c.gamma) • testLap (u (false,none))
  | (true,some j) => (2 : ℝ) • testVectorLap (fun k => u (false,some k)) j

private theorem vacuumL4Test_apply (c : Constants) (u : AuxiliarySlot → Test) (j : AuxiliarySlot) :
    ⇑(vacuumL4Test c u j) = divergence (fun i x => physicalVacuumFlux c (testAuxiliarySlots u) x i j) := by
  have hCont (l : AuxiliarySlot) : ContDiff ℝ 2 (u l) := (u l).smooth'.of_le (by simp)
  have hD (l : AuxiliarySlot) (i : Axis) := partialD_smooth (m := 1) (hCont l) i
  let Y (b : Bool) (i : Axis) : Function3 := u (b,some i)
  have hLong (b : Bool) (i j : Axis) : ContDiff ℝ 1 (longitudinal (Y b) i j) :=
    ((hD (b,some j) i).add (hD (b,some i) j)).sub
      (contDiff_const.mul (divergence_smooth fun l => hCont (b,some l)))
  have hSwap (b : Bool) (i j : Axis) : longitudinal (Y b) i j = longitudinal (Y b) j i := by
    funext x
    simp only [longitudinal, show kr i j = kr j i by simp [kr, eq_comm], add_comm]
  have hDiv (b : Bool) (j : Axis) : divergence (fun i => longitudinal (Y b) i j) = vectorLap (Y b) j := by
    have he : (fun i => longitudinal (Y b) i j) = longitudinal (Y b) j := funext fun i => hSwap b i j
    rw [he]
    exact funext (longitudinal_div (fun l => hCont (b,some l)) j)
  have hAdd {f g : Function3} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Axis) :
      partialD (fun x => f x + g x) i = fun x => partialD f i x + partialD g i x := by
    funext x
    rw [partialD, fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
    rfl
  funext x
  rcases j with ⟨(_ | _), (_ | j)⟩
  · simp only [vacuumL4Test, add_apply, smul_apply, smul_eq_mul, testLap_apply, grad2,
      physicalVacuumFlux, testAuxiliarySlots, divergence, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hAdd (contDiff_const.mul (hD (false,none) i)) (contDiff_const.mul (hD (true,none) i)),
      partialD_scale, partialD_scale]
  · simp only [vacuumL4Test, add_apply, smul_apply, smul_eq_mul, testVectorLap_apply, physicalVacuumFlux,
      testAuxiliarySlots, divergence]
    have hp (i : Axis) :
        partialD (fun p => 2 * ((2 * c.gamma) * longitudinal (Y false) i j p + longitudinal (Y true) i j p)) i x =
          2 * ((2 * c.gamma) * partialD (longitudinal (Y false) i j) i x +
            partialD (longitudinal (Y true) i j) i x) := by
      rw [partialD_scale, hAdd (contDiff_const.mul (hLong false i j)) (hLong true i j), partialD_scale]
    change _ = ∑ i, partialD (fun p => 2 * ((2 * c.gamma) * longitudinal (Y false) i j p +
      longitudinal (Y true) i j p)) i x
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, partialD (longitudinal (Y false) i j) i x) = vectorLap (Y false) j x from congrFun (hDiv false j) x,
      show (∑ i, partialD (longitudinal (Y true) i j) i x) = vectorLap (Y true) j x from congrFun (hDiv true j) x]
  · simp only [vacuumL4Test, smul_apply, smul_eq_mul, testLap_apply, grad2,
      physicalVacuumFlux, testAuxiliarySlots, divergence, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (congrFun (partialD_scale _ _ _) x).symm
  · simp only [vacuumL4Test, smul_apply, smul_eq_mul, testVectorLap_apply, physicalVacuumFlux,
      testAuxiliarySlots, divergence, partialD_scale, ← Finset.mul_sum]
    rw [show (∑ i, partialD (longitudinal (Y false) i j) i x) = vectorLap (Y false) j x from congrFun (hDiv false j) x]

/-- On Schwartz auxiliary cutoffs the sum of physical vacuum source
norms controls each physical second derivative. The constant depends on
the coefficients `c` and the Lebesgue `L⁴` estimate. -/
theorem physicalVacuum_hessian_L4 (c : Constants) : ∃ C : ℝ, 0 < C ∧
    ∀ (u : AuxiliarySlot → Test) (j : AuxiliarySlot) (i k : Axis),
      let a : Aux := ((⇑(u (false,none)), fun l => ⇑(u (false,some l))),
        (⇑(u (true,none)), fun l => ⇑(u (true,some l))))
      lpNorm (partialD (partialD (u j) k) i) 4 volume ≤
        C * ∑ l : AuxiliarySlot, lpNorm (divergence (fun b x => physicalVacuumFlux c a x b l)) 4 volume := by
  obtain ⟨K, hK, hLap⟩ := hessian_L4
  obtain ⟨L, hL, hVector⟩ := vectorLap_test_hessian_L4
  refine ⟨(K + L) * (3 * (1 + |c.gamma|)), by positivity, fun u j i k => ?_⟩
  dsimp only
  let V := vacuumL4Test c u
  let N (f : Test) := lpNorm f 4 volume
  let W := ∑ l : AuxiliarySlot, N (V l)
  have hV (l : AuxiliarySlot) : N (V l) ≤ W :=
    Finset.single_le_sum (fun b _ => (lpNorm_nonneg : 0 ≤ N (V b))) (Finset.mem_univ l)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hnScale (r : ℝ) (f : Test) : N (r • f) = |r| * N f := by
    change lpNorm (r • ⇑f) 4 volume = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  have hnAdd (f g : Test) : N (f + g) ≤ N f + N g := lpNorm_add_le (f.memLp 4 volume) (by norm_num)
  let Y (b : Bool) (i : Axis) := u (b,some i)
  have hGamma : c.gamma ≠ 0 := (gamma_pos c).ne'
  have hS₀ : testLap (u (false,none)) = (-c.gamma / 2) • V (true,none) := by
    ext x
    simp only [V, vacuumL4Test, smul_apply, smul_eq_mul]
    field_simp
  have hS₁ : testLap (u (true,none)) = (-c.gamma / 2) • V (false,none) + (c.gamma / 4) • V (true,none) := by
    ext x
    simp only [V, vacuumL4Test, smul_apply, smul_eq_mul, add_apply]
    field_simp
    ring
  have hT₀ (l : Axis) : testVectorLap (Y false) l = (1 / 2 : ℝ) • V (true,some l) := by
    ext x
    simp only [V, Y, vacuumL4Test, smul_apply, smul_eq_mul]
    ring
  have hT₁ (l : Axis) : testVectorLap (Y true) l = (1 / 2 : ℝ) • V (false,some l) + (-c.gamma) • V (true,some l) := by
    ext x
    simp only [V, Y, vacuumL4Test, smul_apply, smul_eq_mul, add_apply]
    ring
  let A := (1 + |c.gamma|) * W
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hs₀ : N (testLap (u (false,none))) ≤ A := by
    rw [hS₀, hnScale, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (hV _) (by positivity)).trans (by dsimp only [A]; gcongr; linarith [abs_nonneg c.gamma])
  have hs₁ : N (testLap (u (true,none))) ≤ A := by
    rw [hS₁]
    refine (hnAdd _ _).trans ?_
    rw [hnScale, hnScale, abs_div, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      _ ≤ |c.gamma| / 2 * W + |c.gamma| / 4 * W := by gcongr <;> apply hV
      _ ≤ _ := by dsimp only [A]; nlinarith [mul_nonneg (abs_nonneg c.gamma) hW]
  have ht₀ (l : Axis) : N (testVectorLap (Y false) l) ≤ A := by
    rw [hT₀, hnScale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (hV _) (by positivity)).trans (by dsimp only [A]; gcongr; linarith [abs_nonneg c.gamma])
  have ht₁ (l : Axis) : N (testVectorLap (Y true) l) ≤ A := by
    rw [hT₁]
    refine (hnAdd _ _).trans ?_
    rw [hnScale, hnScale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_neg]
    calc
      _ ≤ (1 / 2 : ℝ) * W + |c.gamma| * W := by gcongr <;> apply hV
      _ ≤ _ := by dsimp only [A]; nlinarith [mul_nonneg (abs_nonneg c.gamma) hW]
  have hscalar (b : Bool) : N (testD i (testD k (u (b,none)))) ≤ K * A := by
    have hcut := hLap (u (b,none)) i k
    change N _ ≤ K * N _ at hcut
    exact hcut.trans (mul_le_mul_of_nonneg_left (by cases b; exacts [hs₀, hs₁]) hK.le)
  have hvector (b : Bool) (l : Axis) : N (testD i (testD k (u (b,some l)))) ≤ L * (3 * A) := by
    have hcut := hVector (Y b) l i k
    simp_rw [← testVectorLap_apply] at hcut
    have hSum : (∑ j : Axis, N (testVectorLap (Y b) j)) ≤ 3 * A := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (show N (testVectorLap (Y b) j) ≤ A by
        cases b; exacts [ht₀ j, ht₁ j]))
      simpa [Axis] using h
    exact hcut.trans (mul_le_mul_of_nonneg_left hSum hL.le)
  rw [← show ⇑(testD i (testD k (u j))) = partialD (partialD (u j) k) i by simp only [testD_apply]]
  change N _ ≤ _ * ∑ l, lpNorm (divergence (fun b x => physicalVacuumFlux c (testAuxiliarySlots u) x b l)) 4 volume
  simp_rw [← vacuumL4Test_apply c u]
  change N _ ≤ (K + L) * (3 * (1 + |c.gamma|)) * W
  rcases j with ⟨b, _ | l⟩
  · exact (hscalar b).trans (by dsimp only [A]; nlinarith [mul_nonneg hK.le hA, mul_nonneg hL.le hA])
  · exact (hvector b l).trans (by dsimp only [A]; nlinarith [mul_nonneg hK.le hA])

end QG.Scalar.Geometry.AuxiliaryPrice
