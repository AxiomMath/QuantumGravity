import QG.Scalar.Integration.ClockLines.RegisteredLineData
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

/-! Transport the positive stopped line before applying its Fourier isometry. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex)
open private release_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {K : Hilbert} {μ : Measure Front.Fine}
    (x : Realized c) (D : LineData x.H K μ) (s : Schedule) (j : ℕ)
    (R : Split x.H x.H x.H) (G : Iso x.H x.H) (put : Iso K x.H)
    (place : ∀ v, put (lineMate x put v) = x.θ.boundary.symmetry.mate (put v))

local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

/-- The stopped input to the Fourier isometry on either original clock sign. -/
def LineData.input (side : Bool) : K.E →L[ℂ] Lp x.H.E 2 release :=
  lineFlightInput x μ K s j side D.coefficient (lineMate x put) (lineFibre x R G D.raw)
    D.norm_le (lineMate_norm x put place) (lineFibre_norm_le x R G D.raw D.contract)
    (lineFlightCoefficients_measurable x R G D.raw μ D.contract D.measurable K s j side
      D.coefficient (lineMate x put))

theorem LineData.input_ae (side : Bool) (v : K.E) :
    D.input x s j R G put place side v =ᵐ[release] fun p =>
      let y := lineFibre x R G D.raw p (D.coefficient (if side then v else lineMate x put v) p)
      QG.Scalar.Binding.OccupiedTrim.w s j p.2.1 • if side then y else x.θ.boundary.symmetry.mate y :=
  lineFlightInput_ae x μ K s j side D.coefficient (lineMate x put) (lineFibre x R G D.raw)
    D.norm_le (lineMate_norm x put place) (lineFibre_norm_le x R G D.raw D.contract)
    (lineFlightCoefficients_measurable x R G D.raw μ D.contract D.measurable K s j side
      D.coefficient (lineMate x put)) v

/-- The positive stopped input inherits the action of the completed read and
the raw travelling row when it commutes with the split and regrouping. -/
theorem LineData.input_action (U : Unitary x.H x.H) (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (D₀ : Space3 ≃ₗᵢ[ℝ] Space3)
    (hPair : ∀ a b, U (R.pair a b) = R.pair (U a) (U b))
    (hRegroup : ∀ z, G (U z) = U (G z))
    (hRaw : ∀ᵐ p : ReleaseIndex ∂release, ∀ z,
      D.raw p (U z) = U (D.raw (T p.1, p.2.1, D₀ p.2.2) z))
    (v w : K.E)
    (hCoefficient : ∀ᵐ p : ReleaseIndex ∂release,
      D.coefficient w p = U (D.coefficient v (T p.1, p.2.1, D₀ p.2.2))) :
    ∀ᵐ p : ReleaseIndex ∂release,
      D.input x s j R G put place true w p =
        U (D.input x s j R G put place true v (T p.1, p.2.1, D₀ p.2.2)) := by
  let P (p : ReleaseIndex) : ReleaseIndex := (T p.1, p.2.1, D₀ p.2.2)
  have hP : MeasurePreserving P release release := release_preserving hT D₀
  filter_upwards [D.input_ae x s j R G put place true w,
    hP.quasiMeasurePreserving.ae (D.input_ae x s j R G put place true v),
    hRaw, hCoefficient] with p hp hq hRaw hCoefficient
  let U₀ := U.toLinearIsometry.toContinuousLinearMap
  have hPull : (R.right.pull (D.raw p)).comp U₀ = U₀.comp (R.right.pull (D.raw (P p))) := by
    apply ContinuousLinearMap.ext_on R.full
    rintro _ ⟨a, b, rfl⟩
    change R.right.pull (D.raw p) (U (R.pair a b)) =
      U (R.right.pull (D.raw (P p)) (R.pair a b))
    rw [hPair, R.second, R.second, hRaw, hPair]
  have hFibre (z : x.H.E) :
      lineFibre x R G D.raw p (U z) = U (lineFibre x R G D.raw (P p) z) := by
    change G (R.right.pull (D.raw p) (U z)) = U (G (R.right.pull (D.raw (P p)) z))
    rw [show R.right.pull (D.raw p) (U z) = U (R.right.pull (D.raw (P p)) z) from
      DFunLike.congr_fun hPull z]
    exact hRegroup _
  simp only [ite_true] at hp hq
  rw [hp, hq, hCoefficient, hFibre]
  simp only [P, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

end QG.Scalar.Integration.RegisteredClockBlocks
