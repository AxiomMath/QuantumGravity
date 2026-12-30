import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExpansionPoly
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMass
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRaw
import Mathlib.Algebra.Order.Chebyshev

/-! Joint differential estimates with a loss depending only on the fixed
coefficient list in a differential expansion. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem solid_sum_sq {J : Type} [Fintype J] (f : J → Function3)
    (hf : ∀ j, Continuous (f j)) :
    (∫ n : Angle, (∑ j, f j n.val)^2 ∂solid) ≤
      (Fintype.card J : ℝ) * ∑ j, ∫ n : Angle, (f j n.val)^2 ∂solid := by
  have h₀ : Integrable (fun n : Angle => (∑ j, f j n.val)^2) solid :=
    solid_continuous_integrable ((continuous_finsetSum _ (fun j _ => hf j)).pow 2)
  have h₁ (j : J) : Integrable (fun n : Angle => (f j n.val)^2) solid :=
    solid_continuous_integrable ((hf j).pow 2)
  have h₂ : Integrable (fun n : Angle => ∑ j, (f j n.val)^2) solid :=
    integrable_finsetSum _ (fun j _ => h₁ j)
  rw [← integral_finsetSum _ (fun j _ => h₁ j), ← integral_const_mul]
  refine integral_mono h₀ (h₂.const_mul _) fun n => ?_
  exact sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => f j n.val)

/-- A degree-d expansion costs at most Rᵈ in L², for one constant
independent of the synthesis size, all phases and the lattice embedding. -/
theorem StationAngularExpansion.mass {O : Disk} {p d : ℕ} {T : StationAngularCutoff O p}
    {F : Function3 → Function3} (h : StationAngularExpansion T.bump d F) :
    ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι] {R : ℝ} {m : ι → ℕ × ℕ},
      Function.Injective m → (∀ i, 0 < (m i).2) → 1 ≤ R →
      (∀ i, |(p:ℝ)*(m i).1| ≤ R ∧ |(p:ℝ)*(m i).2| ≤ R) →
      ∀ θ a : ι → ℝ, (∫ n : Angle, (F (stationAngularWave T.bump p m θ a) n.val)^2 ∂solid) ≤
        C * (R^d)^2 * ∑ i, (a i)^2 := by
  obtain ⟨J,_,B,hB,h⟩ := h
  choose C hC hMass using fun j => T.mass (hB j).1 (hB j).2
  have hC₀ : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => hC j
  refine ⟨(Fintype.card J:ℝ) * ∑ j, C j,by positivity,?_⟩
  intro ι _ R m hi hp hR hm θ a
  obtain ⟨ψ,b,hb,he⟩ := h m hR hm θ a
  let f (j : J) := stationAngularWave (B j) p m (ψ j) (b j)
  have hf (j : J) : Continuous (f j) :=
    (stationAngularWave_smooth (hB j).1 (fun x hx => T.bump_nonzero_first x ((hB j).2 hx))
      p m (ψ j) (b j)).continuous
  have hq (j : J) : ∑ i, (b j i)^2 ≤ (R^d)^2 * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb j i) 2
  simp_rw [he]
  refine (solid_sum_sq f hf).trans ?_
  calc
    _ ≤ (Fintype.card J:ℝ) * ∑ j, C j * ((R^d)^2 * ∑ i, (a i)^2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      exact (hMass j hi hp (ψ j) (b j)).trans (mul_le_mul_of_nonneg_left (hq j) (hC j))
    _ = _ := by rw [← Finset.sum_mul]; ring

end QG.Scalar.Measurements.Stations
