import QG.Scalar.Scattering.Trees.Vertices.Shape

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

private theorem polarization_axis_apply (i j : Axis) :
    axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem traceWith_spatial (T U : Mat3) :
    traceWith (spatialPolarization T).1 (spatialPolarization U).1 =
      ((∑ i, ∑ j, T i j * U i j : ℝ) : ℂ) := by
  simp [traceWith, spatialPolarization, Fin.sum_univ_succ]
  rfl

private theorem traceWith_plus_axis2 (k b : Space3)
    (hk : k 2 = 0) (hb : b 2 = 0)
    (hperp : k 0 * b 0 + k 1 * b 1 = 0) (hunit : b 0 ^ 2 + b 1 ^ 2 = 1) :
    traceWith (basisMode k (tt 2 2)).1 (plusMode (axis 2) b).1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp only [basisMode, tt, plusMode, traceWith_spatial, Complex.ofReal_inj]
  norm_num [TTproject, Project, Matrix.mul_apply, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three, kr, hk, hb, polarization_axis_apply]
  calc
    _ = ((1 + (b 0 ^ 2 + b 1 ^ 2) - (k 0 * b 0 + k 1 * b 1) ^ 2 / ‖k‖ ^ 2) / 2) /
      Real.sqrt 2 := by ring
    _ = _ := by rw [hunit, hperp]; norm_num

private def outgoingScreenAxis (η : ℝ) (l : Fin 3) : Space3 :=
  let a := 1 - η
  let b := fun t : ℝ => (1 + a)⁻¹ • ((1 - a) • axis 0 + t • axis 1)
  ![axis 0, b (2 * Real.sqrt a), b (-2 * Real.sqrt a)] l

private theorem fiveScreen_outgoing (η : ℝ) (l : Fin 3) :
    fiveScreen η (.inr l) = plusMode (axis 2) (outgoingScreenAxis η l) := by
  fin_cases l <;> rfl

/-- The recoil polarization pairs with the projected third-axis tensor
with the same nonzero coefficient at each outgoing leg. -/
theorem traceWith_fiveOut (d η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) (l : Fin 3) :
    traceWith (basisMode (fiveOut d η l) (tt 2 2)).1 (fiveScreen η (.inr l)).1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [fiveScreen_outgoing]
  apply traceWith_plus_axis2
  · fin_cases l <;> norm_num [fiveOut, fiveShape, signedLegs, nullVec, polarization_axis_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · fin_cases l <;> norm_num [outgoingScreenAxis, polarization_axis_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
  · fin_cases l <;> norm_num [fiveOut, fiveShape, signedLegs, nullVec, outgoingScreenAxis,
      polarization_axis_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.neg_apply, smul_eq_mul] <;> ring
  · have hden : (1 + (1 - η)) ≠ 0 := by linarith [hη.2]
    have hroot := Real.sq_sqrt (sub_nonneg.mpr hη.2.le)
    fin_cases l <;> norm_num [outgoingScreenAxis, polarization_axis_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    all_goals
      field_simp [hden]
      nlinarith only [hroot]

theorem traceWith_fiveOut_nonzero (d : ℝ) (_hd : 0 < d) (l : Fin 3) :
    traceWith (basisMode (fiveOut d (199 / 10000) l) (tt 2 2)).1
      (fiveScreen (199 / 10000) (.inr l)).1 ≠ 0 := by
  rw [traceWith_fiveOut d (199 / 10000) (by norm_num [Set.mem_Ioo]) l]
  exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))

theorem fiveOut_injective (d : ℝ) (hd : 0 < d) : Function.Injective (fiveOut d (199 / 10000)) := by
  intro i j hij
  by_contra hne
  have hlegs : (Sum.inr i : PairIndex 2 3) ≠ Sum.inr j := fun h => hne (Sum.inr.inj h)
  have hc := fiveShape_pairs d (199 / 10000) hd (by norm_num [Set.mem_Ioo]) _ _ hlegs
  apply hc
  rw [← fiveShape_signed, squareMass, Finset.sum_pair hlegs]
  change minkowski (-nullVec (fiveOut d (199 / 10000) i) + -nullVec (fiveOut d (199 / 10000) j))
    (-nullVec (fiveOut d (199 / 10000) i) + -nullVec (fiveOut d (199 / 10000) j)) = 0
  rw [hij]
  simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

end QG.Scalar.Scattering
