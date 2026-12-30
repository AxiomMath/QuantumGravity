import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateKineticBounds
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedLayout

/-! The actual kinetic filling subspace at each sufficiently large moving cell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical

namespace QG.Scalar.Binding.PrivateKineticInput

open QG.Canonical.BodyPlacement (RotationSinglet)
open QG.Canonical.MovingProduct (Cell)
open PressureFillingOccupationLocalization (test)
open PressureFillingPriceChart (priceChart)
open private chart_pos from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

/-- The calibrated kinetic range has one fixed degree, the physical exterior
estimate, and the joint filling, energy, momentum, and price support. -/
theorem eventually_kinetic_input {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {b lower slack τ r C : ℝ}
    (hb : 0 < b) (hlower : 0 < lower) (hupper : lower < 1) (hSlack : 0 < slack)
    (hτ : 0 < τ) (hr : b < r) (N : ℕ) :
    ∃ K ≥ (0 : ℝ), ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex →
      (∀ D : ℝ, 0 ≤ D → |D - MovingFilling.target p a| ≤ a.scale ^ (-1+2*τ : ℝ) →
        |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5/3+2*τ : ℝ) ∧
        Body.charge p true (a.scale * D) ∈ Icc 0 (4*a.scale)) →
      ∃ (n : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) (S : Submodule ℂ x.H.E),
        FiniteDimensional ℂ S ∧
        (4 * Body.boseScale b / (3 * (Body.kappa p true)^2) - slack) * a.scale^2 ≤
          Real.log (Module.finrank ℂ S : ℝ) ∧
        (lower * a.scale * c.length ≤ ℓ ∧ ℓ ≤ a.scale * c.length) ∧
        (n : ℝ) ≤ K * a.scale^2 ∧
        ∀ v ∈ S, RotationSinglet x v ∧ (∀ j, j ≠ n → x.F.wave j v =ᵐ[volume] 0) ∧
          (∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → PrivateMarkedLayout.base p c a C τ k σ) ∧
          ‖test x hℓ r n v‖ ≤ K / a.scale^N * ‖v‖ := by
  obtain ⟨chartSlack, _, β, hβ, _, D, ξ, hξ, time, displacement, mass, tail,
    ρ, η, penalty, q, pull, bound, _, shellFirst, hShell⟩ :=
    PrivateMovingChart.eventually_localized_kinetic_shell x p hb hlower hupper hSlack hSlack hτ hr
  have hBose : 0 < Body.boseScale b := by
    unfold Body.boseScale
    positivity
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have hTag : 0 < D.tag i := (D.lo_pos i).trans (D.tag_inside i).1
    have hExp := Real.one_lt_exp_iff.mpr (mul_pos (hBose.trans hβ) hTag)
    exact div_nonneg zero_le_one (sub_nonneg.mpr hExp.le)
  obtain ⟨K, hK, boundFirst, hBounds⟩ :=
    PrivateKineticBounds.eventually_kinetic_bounds x p (exteriorRadius := r) D bound hb hlower hξ.2.le hz N
  refine ⟨K, hK, max shellFirst boundFirst, ?_⟩
  intro a ha hPrice
  obtain ⟨O, W, _, _, _, hRank⟩ := hShell a ((le_max_left _ _).trans ha)
  obtain ⟨⟨hRadiusLower, hRadiusUpper⟩, hDegree, hExterior⟩ :=
    hBounds a ((le_max_right _ _).trans ha) O W
  let A := priceChart p true a.mid
  let n := 2 * ∑ i, oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A) i
  let ℓ := A * c.length / W.attained.scale
  have hℓ : 0 < ℓ := div_pos (chart_pos c O.chart_pos) W.attained.scale_positive
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hChartLength : lower * a.scale * c.length ≤ ℓ ∧ ℓ ≤ a.scale * c.length := by
    have hℓEq : ℓ = (A / W.attained.scale) * c.length := by dsimp only [ℓ]; ring
    rw [hℓEq]
    exact ⟨mul_le_mul_of_nonneg_right hRadiusLower hLength,
      mul_le_mul_of_nonneg_right hRadiusUpper hLength⟩
  let : FiniteDimensional ℂ O.selection.range := O.selection.finite
  refine ⟨n, ℓ, hℓ, W.attained.install.toLinearMap.range, inferInstance, hRank, hChartLength,
    hDegree, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine ⟨(W.attained.supported u).1, ?_, ?_, ?_⟩
  · intro j hj
    filter_upwards [(W.attained.supported u).2 j] with k hk
    funext σ
    change x.F.wave j (W.attained.install u) k σ = 0
    by_contra hne
    exact hj (hk σ hne).1.1
  · filter_upwards [(W.attained.supported u).2 n, W.filling u n] with k hKinetic hFilling σ hne
    obtain ⟨_, hEnergy, hMomentum⟩ := hKinetic σ hne
    have hEnergyNonneg : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ =>
      mul_nonneg hLength (norm_nonneg (k i))
    obtain ⟨hPriceError, hPriceGuard⟩ := hPrice (Body.energy c k) hEnergyNonneg hEnergy.le
    exact ⟨hFilling σ hne, hEnergy.le, hMomentum.le, hPriceError, hPriceGuard⟩
  · change ‖test x hℓ r n (W.attained.install u)‖ ≤
      K / a.scale^N * ‖W.attained.install u‖
    rw [W.attained.install.norm_map]
    exact hExterior u


end QG.Scalar.Binding.PrivateKineticInput
