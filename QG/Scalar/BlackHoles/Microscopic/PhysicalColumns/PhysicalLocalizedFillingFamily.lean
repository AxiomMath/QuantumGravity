import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLocalizedFillingInterior
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingAttainedCode

/-! A single shell at each mass with the rank coefficient of the prescribed aperture. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology ENNReal

namespace QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice

open QG.Scalar.Binding.PressureFillingAttainedCode (attainedCoefficients)
open PhysicalFillingGeometry (scale)
open BodyPlacement (nearestScale)
open PhysicalFillingExterior (exteriorShell)

variable {c : Constants} {x : Realized c} {radius : Radius} {p : Body.Calibration radius}

def apertureRate (p : Body.Calibration radius) (aperture : ℝ) : ℝ :=
  4 * Body.boseScale aperture / (3 * (Body.kappa p true) ^ 2)

private theorem continuous_apertureRate (p : Body.Calibration radius) :
    Continuous (apertureRate p) := by
  unfold apertureRate Body.boseScale
  exact (continuous_const.mul ((Real.continuous_rpow_const (q := 1/4)).comp
    (by fun_prop))).div_const _

/-- Use the first prescribed finite orthonormal coordinates of the genuine
coefficient space. Their span keeps the same translated number-graph estimate. -/
theorem FillingShell.interiorGraph {m τ rate count ext aperture shift δ : ℝ} {bound : ℕ → ℝ}
    (W : FillingShell x p m τ rate count ext bound) (l d : ℕ)
    (hd : d ≤ Module.finrank ℂ W.install.toLinearMap.range)
    (hInterior : W.Interior aperture shift δ l) :
    ∃ J : (Dits d).E →ₗᵢ[ℂ] W.coefficients,
      BodyPlacement.InteriorGraph x (fun i : Fin d => W.install (J (ket i))) aperture shift δ l := by
  let : FiniteDimensional ℂ W.coefficients := W.finite
  have hFit : d ≤ Module.finrank ℂ W.coefficients := by
    rwa [LinearMap.finrank_range_of_inj W.install.injective] at hd
  let J := attainedCoefficients hFit
  refine ⟨J, fun X hX a ha => ?_⟩
  let u : (Dits d).E := WithLp.toLp 2 a
  have hu : ‖u‖ ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    change ‖u‖^2 = ∑ i, ‖a i‖^2 at h
    nlinarith [norm_nonneg u]
  have hsum : (∑ i, a i • W.install (J (ket i))) = W.install (J u) := by
    rw [← (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr u, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, EuclideanSpace.basisFun_repr]
    rfl
  rw [hsum]
  exact hInterior X hX (J u) (by simpa only [J.norm_map] using hu)

/-- The rates are uniform above a fixed physical mass floor. Every graph
order and every decay order use the same shell at that mass. -/
structure Family (x : Realized c) (p : Body.Calibration radius) (τ aperture slack : ℝ) where
  floor : ℝ
  count : ℝ
  count_pos : 0 < count
  exteriorRadius : ℝ
  exteriorRadius_pos : 0 < exteriorRadius
  exteriorRadius_lt : exteriorRadius < aperture
  bound : ℕ → ℝ
  bound_nonneg : ∀ j, 0 ≤ bound j
  shell : ∀ m : Ici floor,
    FillingShell x p m.1 τ (apertureRate p aperture - slack) count exteriorRadius bound
  marker_room : ∀ m : Ici floor, ∀ q : ℕ, 0 < q → scale q = nearestScale m.1 →
    windowWidth m.1 τ < momentumBudget q τ
  interior : ∀ N : ℝ, 0 < N → ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
    ∀ hm : floor ≤ m, ∀ s : IdleLaw.Setting, threshold s ≤ m →
      (shell ⟨m, hm⟩).Interior (aperture*m) ((r s.1)^(1/4:ℝ)) (m^(-N)) l

/-- The filling rate can approach the Bose coefficient of the requested
physical aperture, while leaving fixed spatial collars and half the plateau
radius for the total-momentum mask. -/
theorem exists_family (x : Realized c) (p : Body.Calibration radius) {τ aperture slack : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hAperture : 0 < aperture) (hSlack : 0 < slack) :
    Nonempty (Family x p τ aperture slack) := by
  let level := apertureRate p aperture - slack/2
  have hOpen : IsOpen (apertureRate p ⁻¹' Ioi level) :=
    isOpen_Ioi.preimage (continuous_apertureRate p)
  have hMem : aperture ∈ apertureRate p ⁻¹' Ioi level := by
    change level < apertureRate p aperture
    dsimp [level]
    linarith
  obtain ⟨lo, hi, ⟨hlo, hhi⟩, hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hOpen.mem_nhds hMem)
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hlo hAperture)
  have hb₀ : 0 < b := (le_max_right _ _).trans_lt hb
  have hRate := hSub (show b ∈ Ioo lo hi from ⟨(le_max_left _ _).trans_lt hb, hb'.trans hhi⟩)
  change level < apertureRate p b at hRate
  let ext := (b + aperture)/2
  have hExt₀ : 0 < ext := by dsimp [ext]; positivity
  have hExt₁ : b < ext := by dsimp [ext]; linarith
  have hExt₂ : ext < aperture := by dsimp [ext]; linarith
  obtain ⟨count, hCount, bound, hBound, hShell⟩ :=
    eventually_hard_price x p hb₀ hExt₁ (half_pos hSlack) hτ
  obtain ⟨floor, hFloor⟩ := eventually_atTop.mp (hShell.and (eventually_width_lt_budget hτ hτ'))
  let shell (m : Ici floor) : FillingShell x p m.1 τ
      (apertureRate p aperture - slack) count ext bound := by
    let W := Classical.choice (hFloor m.1 m.2).1
    refine { W with rank := ?_ }
    have h := mul_le_mul_of_nonneg_right
      (show apertureRate p aperture - slack ≤ apertureRate p b - slack/2 by dsimp [level] at hRate; linarith)
      (sq_nonneg m.1)
    exact h.trans W.rank
  refine ⟨⟨floor, count, hCount, ext, hExt₀, hExt₂, bound, hBound, shell,
    fun m => (hFloor m.1 m.2).2, ?_⟩⟩
  intro N hN l
  filter_upwards [eventually_interior x p hCount.le hBound hExt₀ hExt₂ hN l
    (τ := τ) (rate := apertureRate p aperture - slack)]
    with m hM hm s hThreshold
  exact hM (shell ⟨m, hm⟩) s hThreshold

end QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice
