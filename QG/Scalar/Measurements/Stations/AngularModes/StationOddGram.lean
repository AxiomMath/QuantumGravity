import QG.Scalar.Measurements.NullFaces.Flux.AngularPatch
import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
import QG.Scalar.Measurements.NullFaces.Flux.PatchLocality
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn

/-! Polynomially weighted Gram pairings of the canonical odd columns. -/

open Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Parseval for the odd columns, including the squared odd angular multiplier
in the polynomial acting on the physical angular potential. -/
theorem stationOddColumn_gram (P : Polynomial ℝ) {g h : Function3}
    (hg : Continuous g) (hh : ContDiff ℝ ∞ h) :
    HasSum (fun j => stationOddColumn Barriers.modes g j *
      (P.eval (angular j) * stationOddColumn Barriers.modes h j))
      (∫ n : Angle, g n.val * QG.Scalar.Laboratory.applyAngularPoly (P * QG.Scalar.Laboratory.angularFactorPoly) h n.val ∂solid) := by
  let e (j : {j : ModeIndex // j.type = .odd}) : QG.Scalar.Laboratory.SolidHarmonicIndex :=
    ⟨j.val.degree, j.val.component⟩
  have he : Injective e := by
    rintro ⟨⟨s, d, i, hs⟩, ho⟩ ⟨⟨s', d', i', hs'⟩, ho'⟩ hij
    change s = Species.odd at ho
    change s' = Species.odd at ho'
    subst s
    subst s'
    change (⟨d, i⟩ : QG.Scalar.Laboratory.SolidHarmonicIndex) = ⟨d', i'⟩ at hij
    cases hij
    rfl
  let F (i : QG.Scalar.Laboratory.SolidHarmonicIndex) := QG.Scalar.Laboratory.solidCoefficient g i *
    ((P * QG.Scalar.Laboratory.angularFactorPoly).eval ((i.1 : ℝ) * (i.1 + 1)) * QG.Scalar.Laboratory.solidCoefficient h i)
  have hF : HasSum F
      (∫ n : Angle, g n.val * QG.Scalar.Laboratory.applyAngularPoly (P * QG.Scalar.Laboratory.angularFactorPoly) h n.val ∂solid) :=
    QG.Scalar.Laboratory.solidAngularPoly_hasSum (P * QG.Scalar.Laboratory.angularFactorPoly) hg hh
  have hLow (i : QG.Scalar.Laboratory.SolidHarmonicIndex) (hi : i ∉ range e) : F i = 0 := by
    have hDegree : i.1 < 2 := by
      by_contra hd
      exact hi ⟨⟨⟨.odd, i.1, i.2, fun _ => Nat.le_of_not_gt hd⟩, rfl⟩, by cases i; rfl⟩
    obtain ⟨d, k⟩ := i
    have hd : d = 0 ∨ d = 1 := by
      dsimp at hDegree
      omega
    rcases hd with rfl | rfl <;> norm_num [F, QG.Scalar.Laboratory.angularFactorPoly, Polynomial.eval_mul]
  let G (j : ModeIndex) := stationOddColumn Barriers.modes g j *
    (P.eval (angular j) * stationOddColumn Barriers.modes h j)
  have hOther (j : ModeIndex)
      (hj : j ∉ range (Subtype.val : {j : ModeIndex // j.type = .odd} → ModeIndex)) : G j = 0 := by
    have hn : j.type ≠ .odd := fun hOdd => hj ⟨⟨j, hOdd⟩, rfl⟩
    simp [G, stationOddColumn, hn]
  apply (Subtype.val_injective.hasSum_iff hOther).mp
  refine ((he.hasSum_iff hLow).mpr hF).congr_fun fun j => ?_
  have hDegree : (2 : ℝ) ≤ j.val.degree := by
    exact_mod_cast j.val.high (by rw [j.property]; decide)
  have hAngular : 2 ≤ angular j.val := by
    unfold angular
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ j.val.degree by positivity) (sub_nonneg.mpr hDegree)]
  have hNonneg : 0 ≤ angular j.val * (angular j.val - 2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hAngular)
  have hRead (q : Function3) : QG.Scalar.Laboratory.solidCoefficient q (e j) =
      readScalar Barriers.modes j.val q := rfl
  symm
  change QG.Scalar.Laboratory.solidCoefficient g (e j) *
      ((P * QG.Scalar.Laboratory.angularFactorPoly).eval (angular j.val) * QG.Scalar.Laboratory.solidCoefficient h (e j)) = G j.val
  rw [hRead g, hRead h]
  simp only [G, Polynomial.eval_mul, QG.Scalar.Laboratory.angularFactorPoly, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C, stationOddColumn, j.property, ↓reduceIte]
  calc
    _ = readScalar Barriers.modes j.val g *
        (P.eval (angular j.val) * (Real.sqrt (angular j.val * (angular j.val - 2))) ^ 2 *
          readScalar Barriers.modes j.val h) := by rw [Real.sq_sqrt hNonneg]
    _ = _ := by ring

/-- Disjoint angular supports make the odd column pairing vanish for every
polynomial weight. -/
theorem stationOddColumn_separated (P : Polynomial ℝ) {g h : Function3}
    (hg : Continuous g) (hh : ContDiff ℝ ∞ h) (hs : Disjoint (tsupport g) (tsupport h)) :
    HasSum (fun j => stationOddColumn Barriers.modes g j *
      (P.eval (angular j) * stationOddColumn Barriers.modes h j)) 0 := by
  have hZero (n : Angle) : g n.val * QG.Scalar.Laboratory.applyAngularPoly (P * QG.Scalar.Laboratory.angularFactorPoly) h n.val = 0 := by
    by_cases hn : n.val ∈ tsupport g
    · have hn' : n.val ∉ tsupport h := fun hn' => Set.disjoint_left.mp hs hn hn'
      rw [QG.Scalar.Laboratory.applyAngularPoly_zero_of_eventually_zero _ (notMem_tsupport_iff_eventuallyEq.mp hn'),
        mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
  simpa only [hZero, integral_zero] using stationOddColumn_gram P hg hh


end QG.Scalar.Measurements.Stations
