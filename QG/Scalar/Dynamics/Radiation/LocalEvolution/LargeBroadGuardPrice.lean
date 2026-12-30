import QG.Scalar.Integration.LocalTests.RegisteredMiddleSeries
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh

/-! The bounded middle row supplies the price of both position guards. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy middle_visible middle_wave subtractionWindow)
open QG.Scalar.Laboratory (newtonColourVisible newtonColourDifference)
open private newton_colour_visible_eq from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem broad_middle_visible_compression (c : Constants) (visible : ℕ)
    {W : Windows} (hW : TrialOnsets W) :
    let stage := fun l => W.stage (r l)
    ∀ᶠ j : ℕ in atTop, ∀ (d : ℝ), c.mass * r j ≤ 8 * d →
      ∀ (K H : ℕ → ℕ → Op completedHilbert) (n : ℕ),
        let M := middle c visible stage j
        middleRow c visible stage K H j n =
          M * (H n j - newtonColourVisible c visible stage K d n) * M := by
  intro stage
  filter_upwards [subtractionWindow W hW.step, eventually_ge_atTop (visible + 7)]
    with j hWindow hj
  intro d hd K H n M
  apply ContinuousLinearMap.ext
  intro v
  have hEnergy : boundedEnergy (base c) (128 * d) (M v) :=
    boundedEnergy_mono (by nlinarith only [hd]) (middle_energy c visible stage j v)
  change middleRow c visible stage K H j n v =
    M (H n j (M v) - newtonColourVisible c visible stage K d n (M v))
  rw [middleRow_series c visible stage K H j (middle_visible c visible stage j (hWindow c visible))
    hj n v, newton_colour_visible_eq visible stage K n hEnergy]

/-- The finite guarded correction is the bounded middle row between the
position operators and the outer subtraction projections. -/
theorem broad_guard_factor (c : Constants) (visible : ℕ) {W : Windows}
    (hW : TrialOnsets W) :
    let stage := fun l => W.stage (r l)
    ∀ᶠ j : ℕ in atTop, ∀ (d : ℝ), c.mass * r j ≤ 8 * d →
      ∀ (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) (n : ℕ),
        let P := outerSubtractionProjection completedSectors c visible (r j)
          ((stage j : ℝ)^(-3/4 : ℝ))
        newtonColourDifference c visible stage K H near d n j =
          P * near j * middleRow c visible stage K H j n * near j * P := by
  intro stage
  filter_upwards [broad_middle_visible_compression c visible hW] with j hMiddle
  intro d hd K H near n P
  rw [hMiddle d hd K H n]
  simp only [newtonColourDifference, P, mul_assoc, neg_div]
  rfl

/-- On columns fixed by the middle projection before and after the row,
the position errors cost the bounded row norm on the input side and a
contraction on the output side. -/
theorem broad_guard_price (c : Constants) (visible : ℕ) {W : Windows} (hW : TrialOnsets W) :
    let stage := fun l => W.stage (r l)
    ∀ᶠ j : ℕ in atTop, ∀ (d : ℝ), c.mass * r j ≤ 8 * d →
      ∀ (K H : ℕ → ℕ → Op completedHilbert) {first : ℕ} {near : ℕ → Op completedHilbert},
        Position c first near → first ≤ j → ∀ (n : ℕ) (B : ℝ),
        (∀ v, finiteCount (base c) n v → ‖middleRow c visible stage K H j n v‖ ≤ B * ‖v‖) →
        ∀ (x : completedHilbert.E), finiteCount (base c) n x →
          let M := middle c visible stage j
          let T := newtonColourVisible c visible stage K d n
          let y := (H n j - T) x
          let R := newtonColourDifference c visible stage K H near d n j
          M x = x → M y = y →
            middleRow c visible stage K H j n x = y ∧
            ‖R x - y‖ ≤ B * ‖near j x - x‖ + ‖near j y - y‖ := by
  intro stage
  filter_upwards [broad_middle_visible_compression c visible hW, broad_guard_factor c visible hW]
    with j hMiddle hFactor
  intro d hd K H first near hNear hj n B hBound x hx M T y R hMx hMy
  let A := middleRow c visible stage K H j n
  let N := near j
  let price := (stage j : ℝ)^(-3/4 : ℝ)
  let G := outerSubtractionObservable c visible (r j) price
  let P := outerSubtractionProjection completedSectors c visible (r j) price
  have hRow : A x = y := by
    change middleRow c visible stage K H j n x = y
    rw [hMiddle d hd K H n]
    change M ((H n j - T) (M x)) = y
    rw [hMx]
    exact hMy
  have hPM (v : completedHilbert.E) : P (M v) = M v := by
    apply completedSectors.ext
    intro m
    filter_upwards [G.spectral_event completedSectors {1}
      (measurableSet_singleton 1) m (M v), middle_wave c visible stage j m v] with k hG hM
    refine hG.trans ?_
    simp only [G, outerSubtraction_mem]
    by_cases he : outerSubtractionEligible c visible (r j) price k
    · exact ite_eq_left he
    · rw [ite_eq_right he]
      exact (hM.trans (ite_eq_right fun h => he h.1)).symm
  have hPx : P x = x := by simpa only [hMx] using hPM x
  have hPy : P y = y := by simpa only [hMy] using hPM y
  have hP (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (fromSpectral (G.spectral completedSectors)).contract (measurableSet_singleton 1) v
  have hR : R x = P (N (A (N x))) := by
    have he := DFunLike.congr_fun (hFactor d hd K H near n) x
    change R x = P (N (A (N (P x)))) at he
    simpa only [hPx] using he
  have hCount : finiteCount (base c) n (N x - x) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    have hNx : Q (N x) = N x := hNear.count j hj n x hx
    change Q (N x - x) = N x - x
    rw [map_sub, hNx, show Q x = x from hx]
  have hRight : ‖P (N (A (N x))) - P (N y)‖ ≤ B * ‖N x - x‖ := by
    rw [← hRow, ← map_sub P, ← map_sub N, ← map_sub A]
    exact (hP _).trans ((hNear.contract j hj _).trans (hBound _ hCount))
  have hLeft : ‖P (N y) - y‖ ≤ ‖N y - y‖ := by
    rw [← show P (N y - y) = P (N y) - y by rw [map_sub, hPy]]
    exact hP _
  refine ⟨hRow, ?_⟩
  rw [hR]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P (N y)) _).trans (add_le_add hRight hLeft)

end QG.Scalar.Dynamics.Radiation
