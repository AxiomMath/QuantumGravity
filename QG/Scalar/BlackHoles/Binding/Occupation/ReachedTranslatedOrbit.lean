import QG.Scalar.BlackHoles.Records.Release.ReleasedLoadBlocks

/-! The bare translated orbit after activation gives a nearby physical vector
with exactly the advanced native rows. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre bandProject blockVector
open QG.Canonical.BH QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open QG.Scalar.Records
open scoped Classical ComplexConjugate ENNReal InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding.ReachedTranslatedOrbit

open private lineFibre_right_position from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
open private releaseBlockIso releaseBlockIso_adjoint releaseBlockIso_orthogonal
  from QG.Scalar.BlackHoles.Records.Release.ReleasedLoadBlocks

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : IdleLaw.Table B} (D : IdleLaw.Placement Y T)

private theorem translated_eq (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : active R j) (t : ℝ) (v : Letters.E) :
    IdleLaw.translated A i h j t v = f.binding.symm (f.placement.symm
      (B.clock.put j (releaseAdvance B j (t - startTime B R)
        (releaseActivationRow B A i R h j v)))) := by
  rw [IdleLaw.translated, ite_eq_left hj]
  rfl

private theorem translated_is_late (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (hk : active R j)
    (t : ℝ) (hTime : startTime B R ≤ t) (k : Fin 3) :
    D.Q j (IdleLaw.translated A i h j t (ket k)) =
      IdleLaw.translated A i h j t (ket k) := by
  let s := t - startTime B R
  let v := releaseAdvance B j s (releaseActivationRow B A i R h j (ket k))
  let S : Set ℝ := {q | 3 * Δ B.clock.s j < |q|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  obtain ⟨g, _, hg⟩ := releaseActivationRow_lineFibre B A i R h j hj k
  let y (q : ℝ) := B.clock.data.C.bounded (forward 1 s)
    ((Ioi (3 * Δ B.clock.s j)).indicator (fun u => bandProject B.clock.data j (g u))
      (q - clockSpeed B.clock.s j * s))
  have hY : LineFibre B.clock j v y := releaseAdvance_lineFibre B j s hg
  have hz : y = S.indicator y := by
    funext q
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq]
    · have hshift : q - clockSpeed B.clock.s j * s ∉ Ioi (3 * Δ B.clock.s j) := by
        intro hs
        have hs₀ : 0 ≤ s := sub_nonneg.mpr hTime
        have hshift₀ := mul_nonneg (release_clockSpeed_bounds B j).1.le hs₀
        have hq' : 3 * Δ B.clock.s j < q - clockSpeed B.clock.s j * s := hs
        exact hq (lt_of_lt_of_le hq' ((sub_le_self q hshift₀).trans (le_abs_self _)))
      rw [indicator_of_notMem hq]
      dsimp only [y]
      rw [indicator_of_notMem hshift, map_zero]
  have hProj := lineFibre_right_position j hY hS
  rw [← hz] at hProj
  obtain ⟨U, hU⟩ := exists_releaseLineUnitary B.clock j
  have hPa := (hU _ _ hProj.1).mp hProj
  have ha := (hU _ _ hY.1).mp hY
  have hFixed := U.injective (hPa.trans ha.symm)
  rw [D.fullLate, translated_eq B A i R h j hk, QG.Canonical.LateRanges.lateBlock,
    ite_eq_left hj]
  change f.binding.symm (f.placement.symm (B.clock.put j
      ((B.clock.join j).right.pull (B.clock.line.X.P S)
        ((B.clock.put j).toContinuousLinearMap.adjoint
          (f.placement (f.binding (f.binding.symm (f.placement.symm (B.clock.put j v))))))))) =
    f.binding.symm (f.placement.symm (B.clock.put j v))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    adjointIso, hFixed]

/-- Assemble the advanced activation rows in the original physical chart and
bound the distance to the actual bare vector by the translated-orbit residual. -/
theorem exists_translated_bare (A : Occupation B) (i : Bool) (R t : ℝ)
    (h : A.first ≤ R) (hTime : startTime B R ≤ t)
    (hFloor : ∀ j, active R j → B.clock.s.floor ≤ j)
    (δ : ℝ) (m : ℕ) (hOrbit : IdleLaw.translatedOrbit D A i h t δ m (ket 0)) :
    ∃ v : x.H.E, ‖actual B.pair w i R t - v‖ ≤ δ ∧
      ∀ j, blockVector B.clock j v =
        if active R j then releaseAdvance B j (t - startTime B R)
          (releaseActivationRow B A i R h j (ket 0)) else 0 := by
  let z : Letters.E := ket 0
  let v (j : ℕ) := if active R j then releaseAdvance B j (t - startTime B R)
    (releaseActivationRow B A i R h j z) else 0
  let y (j : ℕ) := IdleLaw.translated A i h j t z
  obtain ⟨q, hSum, g, _, hSmall⟩ := hOrbit.1
  have hNorm : ‖actual B.pair w i R t - x.J q‖ ≤ δ := by
    change ‖(A.cols i R h).atTime t (ket 0) - x.J q‖ + ‖g‖ / c.mass ≤ δ at hSmall
    rw [(A.cols i R h).atTime_bare t] at hSmall
    have hc : 0 ≤ c.mass := Real.sqrt_nonneg _
    exact (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hc)).trans hSmall
  have hQ (j : ℕ) : D.Q j (y j) = y j := by
    by_cases hj : active R j
    · exact translated_is_late B D A i R h j (hFloor j hj) hj t hTime 0
    · simp [y, IdleLaw.translated, hj]
  have hPl (j : ℕ) : x.J (f.occupied.symm (D.cosine j (y j)) + D.second j (D.sine j (y j))) =
      releaseBlockIso B j (v j) := by
    rw [← D.assigned, hQ, x.J.apply_symm_apply]
    by_cases hj : active R j
    · dsimp only [y]
      rw [translated_eq B A i R h j hj]
      simp only [Factors.stopped, releaseBlockIso, v, ite_eq_left hj, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      rfl
    · simp [y, IdleLaw.translated, v, hj]
  have hAssemble : HasSum (fun j => releaseBlockIso B j (v j)) (x.J q) :=
    ((hSum.mapL x.J.toLinearIsometry.toContinuousLinearMap).congr_fun fun j => (hPl j).symm)
  refine ⟨x.J q, hNorm, ?_⟩
  intro j
  change blockVector B.clock j (x.J q) = v j
  let L := (releaseBlockIso B j).toContinuousLinearMap.adjoint
  have hMapped := hAssemble.mapL L
  have hSingle : HasSum (fun a => L (releaseBlockIso B a (v a))) (L (releaseBlockIso B j (v j))) := by
    apply hasSum_single j
    intro a hne
    apply ext_inner_left ℂ
    intro p
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    exact releaseBlockIso_orthogonal B hne.symm p (v a)
  exact (releaseBlockIso_adjoint B j _).symm.trans (hMapped.unique hSingle |>.trans (adjointIso _ _))

end QG.Scalar.Binding.ReachedTranslatedOrbit
