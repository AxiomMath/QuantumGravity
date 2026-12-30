import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralBand
import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralMesh
import QG.Scalar.Measurements.Stations.Rays.StationPolarBand
import QG.Scalar.Measurements.Stations.Rays.StationPolarPlane
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneApproximation

/-! Finite plane approximation on positive spectral bands and endpoint spaces. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped ClosedSubmodule InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationSpectralApprox_meshSize {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 2 / (c ^ 2 * m) ≤ 1 / 2 ∧
      1152 * ((k : ℝ) * m) * (2 / (c ^ 2 * m)) ^ 2 ≤ δ ^ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 / c ^ 2) (4608 * (k : ℝ) / (δ ^ 2 * c ^ 4)))
  have hmSize : 4 / c ^ 2 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmPos : 0 < (m : ℝ) := (by positivity : 0 < 4 / c ^ 2).trans hmSize
  have hDen : 0 < c ^ 2 * (m : ℝ) := by positivity
  have hSize : 4 < c ^ 2 * (m : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ (by positivity : 0 < c ^ 2)).mp hmSize
  refine ⟨m, Nat.cast_pos.mp hmPos, (div_le_iff₀ hDen).mpr (by linarith), ?_⟩
  have hmError : 4608 * (k : ℝ) / (δ ^ 2 * c ^ 4) < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hError : 4608 * (k : ℝ) < δ ^ 2 * (c ^ 4 * (m : ℝ)) := by
    simpa only [mul_comm (m : ℝ), mul_assoc] using
      (div_lt_iff₀ (by positivity : 0 < δ ^ 2 * c ^ 4)).mp hmError
  calc
    _ = 4608 * (k : ℝ) / (c ^ 4 * m) := by
      field_simp [hc.ne', hmPos.ne']
      ring
    _ ≤ δ ^ 2 := (div_le_iff₀ (by positivity)).mpr hError.le

/-- A common positive band and finite endpoint spaces supply finite real
planes with the required dimension-weighted complex defect. -/
theorem stationSpectralApprox {H : Hilbert} {X : Type} [MeasurableSpace X]
    (K : ClosedSubmodule ℝ H.E) (E : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    (hr : ∀ t, ((f t).re : ℂ) = f t) (hS : IsSelfAdjoint (E.bounded f))
    (hs : ∀ x, E.bounded f x =
      K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x)
    (D : Submodule ℝ H.E)
    (hList : ∀ s : Finset H.E, (∀ x ∈ s, x ∈ D) →
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ t : Finset H.E,
        (∀ u ∈ t, E.P {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c} u = u) ∧
        ∃ A B : Submodule ℂ H.E, Module.Finite ℂ A ∧ Module.Finite ℂ B ∧
          (∀ y ∈ A, E.bounded f y = y) ∧ (∀ y ∈ B, E.bounded f y = -y) ∧
          ∀ x ∈ s, ∃ u ∈ t, ∃ v ∈ t, ∃ a ∈ A, ∃ b ∈ B,
            K.toSubmodule.starProjection u + K.symplComp.toSubmodule.starProjection v + a + b = x) :
    StationPlaneApproximation K D := by
  intro s hsD δ hδ
  obtain ⟨c, hc, hc', t, ht, A, B, hAFinite, hBFinite, hA, hB, hDecomp⟩ := hList s hsD
  let T := {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c}
  let Uc := LinearMap.ker (E.P T - 1).toLinearMap
  have hFixed (u : H.E) : u ∈ Uc ↔ E.P T u = u := by
    change (E.P T - 1) u = 0 ↔ E.P T u = u
    rw [sub_apply, one_apply_eq_self, sub_eq_zero]
  have hMeas : Measurable (fun t => (f t).re) := Complex.continuous_re.measurable.comp hf.1
  have hT : MeasurableSet T := (measurableSet_le measurable_const hMeas).inter
    (measurableSet_le hMeas measurable_const)
  obtain ⟨hPreserve, hLow, hHigh, hOrth, -⟩ := stationSpectralBand E hf hr hS hc hc'
  have hBand := (stationPolarBand K (E.bounded f) hS hs Uc hc hc'
    (fun u hu => (hFixed _).mpr (hPreserve u ((hFixed _).mp hu)))
    (fun u hu => hLow u ((hFixed _).mp hu)) (fun u hu => hHigh u ((hFixed _).mp hu))).2
  let endpoints := 2 * (Module.finrank ℂ A + Module.finrank ℂ B)
  let k := 4 * t.card + endpoints
  obtain ⟨m, hm, hDefect, hBudget⟩ := stationSpectralApprox_meshSize hc hδ k
  obtain ⟨U, hUFinite, hURank, htU, hUFix, hInv⟩ :=
    stationSpectralMesh E hf hT hc (fun x hx => ⟨hr x, hx⟩) t ht m hm
  let : Module.Finite ℂ A := hAFinite
  let : Module.Finite ℂ B := hBFinite
  let : Module.Finite ℂ U := hUFinite
  have hUOrth (x : H.E) (hx : x ∈ U) (y : H.E)
      (hy : E.bounded f y = y ∨ E.bounded f y = -y) : ⟪x, y⟫_ℝ = 0 := by
    exact congrArg Complex.re (hOrth x (hUFix x hx) y hy)
  obtain ⟨L, G, hLFinite, hGFinite, hL, hG, hRank, hLabels, hPlane⟩ := stationPolarPlane
    K (E.bounded f) hS hs U A B hA hB hc hm hUOrth
    (fun u hu v hv => hBand u ((hFixed _).mpr (hUFix u hu)) v ((hFixed _).mpr (hUFix v hv))) hInv
  refine ⟨L, G, hLFinite, hGFinite, hL, hG, ?_, 2 / (c ^ 2 * m), by positivity, hDefect, hPlane, ?_⟩
  · intro x hx
    obtain ⟨u, hu, v, hv, a, ha, b, hb, rfl⟩ := hDecomp x hx
    exact hLabels u (htU u hu) v (htU v hv) a ha b hb
  · have hEndpoints : endpoints ≤ endpoints * m := by
      have hmOne : 1 ≤ m := Nat.succ_le_iff.mpr hm
      simpa only [mul_one] using Nat.mul_le_mul_left endpoints hmOne
    have hRankNat : Module.finrank ℝ ↥(L ⊔ G) ≤ k * m := calc
      _ ≤ 4 * (m * t.card) + endpoints :=
        hRank.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hURank) endpoints)
      _ ≤ 4 * (m * t.card) + endpoints * m := Nat.add_le_add_left hEndpoints _
      _ = _ := by dsimp only [k]; ring
    have hRankReal : (Module.finrank ℝ ↥(L ⊔ G) : ℝ) ≤ (k : ℝ) * m := by
      exact_mod_cast hRankNat
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRankReal (by positivity))
      (sq_nonneg _)).trans hBudget


end QG.Scalar.Measurements.Stations
