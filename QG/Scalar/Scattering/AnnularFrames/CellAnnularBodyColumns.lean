import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseRead

/-! Explicit real screened directions of both scalar parities in every body fibre. -/

noncomputable section
open Function
open scoped Classical ComplexConjugate ENNReal Matrix

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open BindingSourceRotation

open private tripleSort_eq_refl from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleChart
open private tripleFrameLegs from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private vacancyAxes from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private tripleMatrixRotation_axis from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin

/-- The first momentum in identity-triad coordinates points along the
first Cartesian axis, on both ordered-length domains. -/
theorem tripleBodyMomentum_first (b : Bool) (d : sortedTriplePieceLengths b) :
    tripleBodyMomentum b d 0 = ‖tripleBodyMomentum b d 0‖ • axis 0 := by
  let q := (sortedTriplePieceChart b).symm (1, d)
  have hs := sortedTriplePiece_subset b q.property
  have h := congrArg Prod.fst ((sortedTriplePieceChart b).apply_symm_apply (1, d))
  rw [sortedTriplePieceChart_apply] at h
  change tripleFrameMatrix q.val = 1 at h
  rw [tripleFrameMatrix, dite_eq_left hs.1.1] at h
  have hf : (tripleFrame ⟨q.val, hs.1.1⟩).val 0 = axis 0 := by
    ext j
    have he := congrArg (fun m : VacancySO3 => m.val j 0) h
    change ((tripleFrame ⟨q.val, hs.1.1⟩).val 0).ofLp j = (1 : Matrix (Fin 3) (Fin 3) ℝ) j 0 at he
    simpa [Matrix.one_apply, axis, Pi.single_apply, eq_comm] using he
  have hn : NormedSpace.normalize (q.val 0) = axis 0 := by
    simpa [tripleFrame, tripleFrameLegs, vacancyAxes, tripleSort_eq_refl hs] using hf
  change q.val 0 = ‖q.val 0‖ • axis 0
  rw [← hn, NormedSpace.norm_smul_normalize]

private def scalarColumn (a : Component) : ℂ := if a = sc then 1 else 0

private def transverseColumn (a : Component) : ℂ :=
  if a = tt 1 1 then 1 else if a = tt 2 2 then -1 else 0

private theorem scalarColumn_screen (q : Space3) : Screen q scalarColumn := by
  simp [scalarColumn, Screen, tt, sc]

private theorem transverseColumn_screen (a : ℝ) : Screen (a • axis 0) transverseColumn := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [transverseColumn, tt]
  · norm_num [transverseColumn, tt, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [transverseColumn, tt, Fin.sum_univ_three, axis, Pi.single_apply]

private def firstColumn (odd : Bool) : Fibre :=
  if odd then scalarColumn else transverseColumn

private theorem firstColumn_screen (odd : Bool) (a : ℝ) : Screen (a • axis 0) (firstColumn odd) := by
  cases odd
  · exact transverseColumn_screen a
  · exact scalarColumn_screen _

/-- A real nonzero spin direction, with two scalar spectators; the first
leg is scalar in odd parity and carries a diagonal TT polarization in even parity. -/
def tripleBodyColumn (odd : Bool) : FixedTotalSpin 1 :=
  WithLp.toLp 2 (fun i => firstColumn odd (i 0) * scalarColumn (i 1) * scalarColumn (i 2))

theorem tripleBodyColumn_screen (b odd : Bool) (d : sortedTriplePieceLengths b) :
    SpinScreened (tripleBodyMomentum b d) (tripleBodyColumn odd).ofLp := by
  intro l i
  fin_cases l
  · have hcol : Screen (tripleBodyMomentum b d 0) (firstColumn odd) := by
      rw [tripleBodyMomentum_first b d]
      exact firstColumn_screen odd _
    change Screen (tripleBodyMomentum b d 0)
      (fun a => (tripleBodyColumn odd).ofLp (Function.update i 0 a))
    have he : (fun a => (tripleBodyColumn odd).ofLp (Function.update i 0 a)) =
        (scalarColumn (i 1) * scalarColumn (i 2)) • firstColumn odd := by
      funext a
      simp [tripleBodyColumn, mul_assoc, mul_comm]
    rw [he]
    exact screen_smul _ hcol
  · change Screen (tripleBodyMomentum b d 1)
      (fun a => (tripleBodyColumn odd).ofLp (Function.update i 1 a))
    have he : (fun a => (tripleBodyColumn odd).ofLp (Function.update i 1 a)) =
        (firstColumn odd (i 0) * scalarColumn (i 2)) • scalarColumn := by
      funext a
      simp [tripleBodyColumn, mul_assoc, mul_left_comm, mul_comm]
    rw [he]
    exact screen_smul _ (scalarColumn_screen _)
  · change Screen (tripleBodyMomentum b d 2)
      (fun a => (tripleBodyColumn odd).ofLp (Function.update i 2 a))
    have he : (fun a => (tripleBodyColumn odd).ofLp (Function.update i 2 a)) =
        (firstColumn odd (i 0) * scalarColumn (i 1)) • scalarColumn := by
      funext a
      simp [tripleBodyColumn, mul_assoc, mul_left_comm, mul_comm]
    rw [he]
    exact screen_smul _ (scalarColumn_screen _)

theorem tripleBodyColumn_ne_zero (odd : Bool) : tripleBodyColumn odd ≠ 0 := by
  intro hz
  cases odd
  · have he := congrArg (fun v : FixedTotalSpin 1 => v.ofLp ![tt 1 1, sc, sc]) hz
    norm_num [tripleBodyColumn, firstColumn, transverseColumn, scalarColumn] at he
  · have he := congrArg (fun v : FixedTotalSpin 1 => v.ofLp (fun _ => sc)) hz
    norm_num [tripleBodyColumn, firstColumn, scalarColumn] at he

theorem tripleBodyColumn_reality (odd : Bool) (i : Spins 3) :
    conj ((tripleBodyColumn odd).ofLp i) = (tripleBodyColumn odd).ofLp i := by
  cases odd <;>
    simp only [tripleBodyColumn, firstColumn, scalarColumn, transverseColumn, WithLp.ofLp_toLp,
      Bool.false_eq_true, ite_false, ite_true, map_mul] <;>
    split_ifs <;> simp

theorem tripleBodyColumn_parity (odd : Bool) (i : Spins 3) :
    RowSign.weight i * (tripleBodyColumn odd).ofLp i =
      (if odd then (-1 : ℂ) else 1) * (tripleBodyColumn odd).ofLp i := by
  by_cases h₁ : i 1 = sc <;> by_cases h₂ : i 2 = sc <;> by_cases h₀ : i 0 = sc <;> cases odd <;>
    simp [RowSign.weight, Fin.prod_univ_three, h₀, h₁, h₂, tripleBodyColumn, firstColumn,
      scalarColumn, transverseColumn, show sc ≠ tt 1 1 by decide, show sc ≠ tt 2 2 by decide]

private abbrev halfTurnEntry := spinEntry (tripleMatrixRotation vacancyFrameHalfTurn).val

private theorem halfTurnEntry_offDiagonal {a b : Component} (h : a ≠ b) :
    halfTurnEntry a b = 0 := by
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨r, s⟩ | b
  · by_cases hi : i = r
    · subst r
      have hj : j ≠ s := fun e => h (by rw [e])
      simp [spinEntry, tripleMatrixRotation_axis, vacancyFrameHalfTurn, hj]
    · simp [spinEntry, tripleMatrixRotation_axis, vacancyFrameHalfTurn, hi]
  · rfl
  · rfl
  · exact (h (congrArg Sum.inr (Subsingleton.elim a b))).elim

private theorem halfTurnEntry_scalar (i : Component) :
    halfTurnEntry i i * scalarColumn i = scalarColumn i := by
  by_cases hi : i = sc
  · subst i
    simp [scalarColumn, spinEntry, sc]
  · simp [scalarColumn, hi]

private theorem halfTurnEntry_transverse (i : Component) :
    halfTurnEntry i i * transverseColumn i = transverseColumn i := by
  by_cases h₁ : i = tt 1 1
  · subst i
    norm_num [transverseColumn, tt, spinEntry, tripleMatrixRotation_axis, vacancyFrameHalfTurn]
  · by_cases h₂ : i = tt 2 2
    · subst i
      norm_num [transverseColumn, h₁, tt, spinEntry, tripleMatrixRotation_axis, vacancyFrameHalfTurn]
    · simp [transverseColumn, h₁, h₂]

private theorem halfTurnEntry_first (odd : Bool) (i : Component) :
    halfTurnEntry i i * firstColumn odd i = firstColumn odd i := by
  cases odd
  · exact halfTurnEntry_transverse i
  · exact halfTurnEntry_scalar i

/-- The spin part of physical reversal fixes the selected column of each
scalar parity. Only the right half-turn on the orientation remains. -/
theorem tripleBodyColumn_halfTurn (odd : Bool) :
    tripleSpinRotate vacancyFrameHalfTurn (tripleBodyColumn odd) = tripleBodyColumn odd := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [tripleSpinRotate, WithLp.ofLp_toLp, spinMix]
  rw [Finset.sum_eq_single i]
  · change (∏ k : Fin 3, halfTurnEntry (i k) (i k)) *
        (firstColumn odd (i 0) * scalarColumn (i 1) * scalarColumn (i 2)) =
      firstColumn odd (i 0) * scalarColumn (i 1) * scalarColumn (i 2)
    rw [Fin.prod_univ_three]
    calc
      _ = (halfTurnEntry (i 0) (i 0) * firstColumn odd (i 0)) *
          (halfTurnEntry (i 1) (i 1) * scalarColumn (i 1)) *
          (halfTurnEntry (i 2) (i 2) * scalarColumn (i 2)) := by ring
      _ = _ := by rw [halfTurnEntry_first, halfTurnEntry_scalar, halfTurnEntry_scalar]
  · intro j _ hji
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! he
      exact hji (funext fun k => (he k).symm)
    rw [spinWeight, Finset.prod_eq_zero (Finset.mem_univ k) (halfTurnEntry_offDiagonal hk), zero_mul]
  · simp

end QG.Scalar.Scattering.AnnularFrame
