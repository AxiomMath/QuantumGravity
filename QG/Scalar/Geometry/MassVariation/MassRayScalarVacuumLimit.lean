import QG.Scalar.Geometry.MassVariation.MassRayPositiveVacuumProfile
import QG.Scalar.Geometry.MassVariation.MassRayScalarTranslationLimit
import QG.Scalar.Geometry.MassVariation.MassRayNoEscape
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates

/-! Every translated weak profile of selected scalar stationarity along
an affine ray is flat in its four primal slots. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private partialD_add_right from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private scalarOrderSixShift dirichletValue_scalarOrderSixShift from QG.Scalar.Geometry.MassVariation.MassRayStrongShift
open private nativeDirichlet_contDiff_two from QG.Scalar.Geometry.MassVariation.MassRayEntranceAction

private theorem partialD_one_add (f : Function3) (i : Axis) :
    partialD (fun x => 1 + f x) i = partialD f i := by
  funext x
  change fderiv ℝ (fun z => 1 + f z) x (axis i) = _
  rw [fderiv_const_add]
  rfl

private theorem spatialDerivative_one_add (f : Function3) (l : List Axis) (hl : l ≠ []) :
    spatialDerivative (fun x => 1 + f x) l = spatialDerivative f l := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons i l ih =>
    cases l with
    | nil => exact partialD_one_add f i
    | cons j l =>
      change partialD (spatialDerivative (fun x => 1 + f x) (j :: l)) i =
        partialD (spatialDerivative f (j :: l)) i
      rw [ih (by simp)]

private theorem scalar_affine_rates_tendsto_zero {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    {t : ℕ → ℝ} {shift : ℕ → Space3} (ht : Tendsto t atTop (𝓝 0))
    (hs : Tendsto shift atTop (Bornology.cobounded Space3)) (x : Space3) :
    Tendsto (fun n => velocity (y + t n • w) sc (x + shift n)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => partialD (position (y + t n • w) sc) i (x + shift n)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n => x + shift n) atTop (Bornology.cobounded Space3) :=
    (tendsto_const_add_cobounded x).comp hs
  have hV (z : Amp) : Tendsto (velocity z sc) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact]
    exact inverseReal_tendsto_cocompact _
  have hD {z : Amp} (hz : SmoothEnergy z) (i : Axis) :
      Tendsto (partialD (position z sc) i) (Bornology.cobounded Space3) (𝓝 0) := by
    have he := (positionDerivative_spectrum (m := 3) (a := [i]) (by simp) hz sc).2
    change partialD (position z sc) i = _ at he
    rw [he, Metric.cobounded_eq_cocompact]
    exact inverseReal_tendsto_cocompact _
  constructor
  · have he (n : ℕ) := freeMassRate_affine hy hw (t n) (.inr (.inr (.inl ()))) (x + shift n)
    simp only [freeMassRate] at he
    exact (by simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((hV y).comp hx).add (ht.mul ((hV w).comp hx)) :
      Tendsto (fun n => velocity y sc (x+shift n) + t n * velocity w sc (x+shift n)) atTop (𝓝 0)).congr
      (fun n => (he n).symm)
  · intro i
    have he (n : ℕ) := freeMassRate_affine hy hw (t n) (.inr (.inr (.inr (.inl i)))) (x + shift n)
    simp only [freeMassRate] at he
    exact (by simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((hD hy i).comp hx).add (ht.mul ((hD hw i).comp hx)) :
      Tendsto (fun n => partialD (position y sc) i (x+shift n) +
        t n * partialD (position w sc) i (x+shift n)) atTop (𝓝 0)).congr (fun n => (he n).symm)

/-- The actual scalar stationary constraints eliminate every escaping
order-six primal profile of a sequence on the given affine ray. -/
theorem scalar_stationary_translated_primal_limit_eq_zero
    {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (shift : ℕ → Space3)
    (hs : Tendsto shift atTop (Bornology.cobounded Space3))
    (a : ℕ → Aux) (ha : ∀ n, Energy.Stationary units (y + t n • w) 0 (a n))
    (hScalar : ∀ n, ScalarOnly (y + t n • w))
    (U : ℕ → AuxiliarySlot → ScalarCompletion 6) (hU : ∀ n, RepresentsStrongAuxiliary (U n) (a n))
    (V : AuxiliarySlot → ScalarCompletion 6) (hLimit : ∀ q (l : List Axis), l.length ≤ 3 →
      ∀ K : Set Space3, IsCompact K → TendstoUniformlyOn
        (fun n => spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) q)) l)
        (spatialDerivative (dirichletValue 4 (V q)) l) atTop K) :
    ∀ k : Option Axis, dirichletValue 4 (V (false,k)) = 0 := by
  let A (n : ℕ) (q : AuxiliarySlot) : Function3 := dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) q)
  let B (q : AuxiliarySlot) : Function3 := dirichletValue 4 (V q)
  let H (n : ℕ) (z : Space3) := 1 + A n (false,none) z
  let Y (n : ℕ) : Vector3 := fun i => A n (false,some i)
  let H₀ (z : Space3) := 1 + B (false,none) z
  let Y₀ : Vector3 := fun i => B (false,some i)
  let π (n : ℕ) (z : Space3) := velocity (y + t n • w) sc (z + shift n)
  let φ (n : ℕ) (i : Axis) (z : Space3) := partialD (position (y + t n • w) sc) i (z + shift n)
  have hA (n : ℕ) (q : AuxiliarySlot) (z : Space3) : A n q z = auxiliarySlot (a n) q (z + shift n) :=
    (dirichletValue_scalarOrderSixShift _ _ _).trans (hU n q _)
  have hH (n : ℕ) : ContDiff ℝ 2 (H n) := contDiff_const.add (nativeDirichlet_contDiff_two _)
  have hH₀ : ContDiff ℝ 2 H₀ := contDiff_const.add (nativeDirichlet_contDiff_two _)
  have hY (n : ℕ) (i : Axis) : ContDiff ℝ 2 (Y n i) := nativeDirichlet_contDiff_two _
  have hY₀ (i : Axis) : ContDiff ℝ 2 (Y₀ i) := nativeDirichlet_contDiff_two _
  have hPt (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 2) (x : Space3) : Tendsto
      (fun n => spatialDerivative (A n q) l x) atTop (𝓝 (spatialDerivative (B q) l x)) :=
    (hLimit q l (by omega) {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hHLim (l : List Axis) (hl : l.length ≤ 2) (x : Space3) : Tendsto
      (fun n => spatialDerivative (H n) l x) atTop (𝓝 (spatialDerivative H₀ l x)) := by
    cases l with
    | nil => exact (hPt (false,none) [] hl x).const_add 1
    | cons i l =>
      simpa only [H, H₀, spatialDerivative_one_add _ (i :: l) (List.cons_ne_nil i l)] using hPt (false,none) (i :: l) hl x
  have hEntry (n : ℕ) (x : Space3) : 0 < 1 + (a n).1.1 x := by
    have hdiag := ((ha n).margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    simpa [spatialMetric, kr, (scalar_tensor_fields (hScalar n) 0 0).1] using hdiag
  let v (n : ℕ) (z : Space3) := (1 + (a n).1.1 z) ^ ((4 : ℝ)⁻¹)
  have hv (n : ℕ) (z : Space3) : 0 ≤ v n z := Real.rpow_nonneg (hEntry n z).le _
  have hvPow (n : ℕ) (z : Space3) : v n z ^ 4 = 1 + (a n).1.1 z := by
    have hz : 0 ≤ 1 + (a n).1.1 z := (hEntry n z).le
    change ((1 + (a n).1.1 z) ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = _
    rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num,
      ← Real.rpow_mul hz, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]
  have haux (n : ℕ) (z : Space3) : (a n).1.1 z = v n z ^ 4 - 1 := by rw [hvPow]; ring
  have hFit (n : ℕ) : H n = fun z => v n (z + shift n)^4 := by
    funext z
    rw [hvPow]
    exact congrArg (1 + ·) (hA n (false,none) z)
  have hYFit (n : ℕ) (i : Axis) : Y n i = fun z => (a n).1.2 i (z + shift n) := funext (hA n (false,some i))
  have hLong (n : ℕ) (z : Space3) : radialLongitudinal (Y n) z =
      spatialMomentum units (y + t n • w) (a n) (z + shift n) := by
    rw [scalar_momentum_longitudinal units (hScalar n)]
    ext i j
    simp only [radialLongitudinal, Matrix.of_apply, hYFit, partialD_add_right]
  have hBound (n : ℕ) (x : Space3) : 1 ≤ H n x := by
    rw [hFit]
    exact one_le_pow₀ (conformal_ge_one_of_scalar_stationary (ha n)
      (fun m => x_add (hy m) (x_smul (t n) (hw m))) (hScalar n) (haux n) (hv n) _)
  have hM (n : ℕ) (i : Axis) (x : Space3) :
      (∑ j, partialD (fun z => (H n z • radialLongitudinal (Y n) z) i j) j x) = π n x * φ n i x / 2 := by
    simp only [hFit, hLong, π, φ]
    let F (j : Axis) (z : Space3) :=
      (v n z ^ 4 • spatialMomentum units (y + t n • w) (a n) z) i j
    change (∑ j, partialD (fun z => F j (z + shift n)) j x) = _
    simp_rw [partialD_add_right]
    exact conformal_shift_equation (ha n) (fun m => x_add (hy m) (x_smul (t n) (hw m)))
      (hScalar n) (haux n) (hv n) i (x + shift n)
  have hL (n : ℕ) (x : Space3) :
      let P := H n x • radialLongitudinal (Y n) x
      3 * (∑ i, (partialD (H n) i x)^2) - 4 * H n x * grad2 (H n) x =
        16 * (Real.pi * (∑ i, (φ n i x)^2) * (H n x)^2 +
          Real.pi * (π n x)^2 + 32 * Real.pi^2 * dot3 P P) := by
    let F (z : Space3) := v n z ^ 4
    have hF : H n = fun z => F (z + shift n) := hFit n
    have hp (i : Axis) : partialD (H n) i = fun z => partialD F i (z + shift n) := by
      rw [hF]
      exact funext (partialD_add_right F i (shift n))
    have hΔ : grad2 (H n) x = grad2 F (x + shift n) := by
      unfold grad2
      simp_rw [hp]
      exact Finset.sum_congr rfl fun j _ => partialD_add_right (partialD F j) j (shift n) x
    simp only [hp, hΔ]
    simp only [hFit, hLong, π, φ]
    exact conformal_polynomial_lapse (ha n) (fun m => x_add (hy m) (x_smul (t n) (hw m)))
      (hScalar n) (haux n) (hv n) rfl (x + shift n)
  obtain ⟨hMomentum,hHam⟩ := conformal_vacuum_constraints_of_jet_limit H Y H₀ Y₀ π φ
    hH hH₀ hY hY₀ hHLim (fun i => hPt (false,some i))
      (fun x => (scalar_affine_rates_tendsto_zero hy hw ht hs x).1)
      (fun i x => (scalar_affine_rates_tendsto_zero hy hw ht hs x).2 i) hM hL
  exact positive_vacuum_primal_profile_eq_zero V
    (fun x => zero_lt_one.trans_le (ge_of_tendsto (hHLim [] (by decide) x) (.of_forall fun n => hBound n x)))
    hMomentum hHam

end QG.Scalar.Geometry.Dirichlet
