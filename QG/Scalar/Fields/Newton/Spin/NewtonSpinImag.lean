import QG.Scalar.Fields.Newton.Cubic.NewtonCubicImag
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Extension of the finite-cap imaginary-part estimate to the common energy core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

/-- The midpoint power controls the imaginary part on the common core. -/
theorem newton_spin_imaginary (p : ℕ) (hp : 1 ≤ p) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (Q : movingEnergyCore E →ₗ[ℂ] H.E),
      (∀ u v : movingEnergyCore E, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ) →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ b : ℝ, 0 ≤ b → ∀ u : movingEnergyCore E, E.P (Iic b) (u : H.E) = (u : H.E) →
        E.P (Iic (b+d)) (Q u) = Q u ∧ ‖Q u‖ ≤ K*(1+b)*‖(u : H.E)‖) →
      ∀ v : movingEnergyCore E,
        |(⟪movingCorePower E (p+p) v, Q v⟫_ℂ).im| ≤ C*K*‖movingCorePower E p v‖^2 := by
  obtain ⟨C, hC, hImag⟩ := newton_cubic_imaginary_bound p hp d hd
  obtain ⟨A, _, hPower⟩ := newton_cubic_power 0 d hd
  refine ⟨C, hC, ?_⟩
  intro H E hE Q hSym K hK hCap v
  have hDomain (b : ℝ) (hb : 0 ≤ b) (u : H.E) (hu : E.P (Iic b) u = u) :
      u ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨y, hy, _⟩ := reached_wait_capped_power E hE hb (Nat.cast_nonneg m) hu
    exact graphExists.mpr ⟨y, hy⟩
  have hNorm (u : movingEnergyCore E) : ‖Q u‖ ≤ A*K*‖movingCorePower E 3 u‖ := by
    obtain ⟨y, hy, hN⟩ := hPower E hE (movingEnergyCore E) hDomain Q hSym hK
      (fun b hb u hu => (hCap b hb u hu).1) (fun b hb u hu => (hCap b hb u hu).2)
      u (movingCorePower_graph E 3 u)
    have hyZero : Graph (E.power 0) (Q u) y := by
      simpa only [Nat.cast_zero] using hy
    rwa [← (powerZero E _ _).mp hyZero] at hN
  let P (n : ℕ) := E.P (Iic (n : ℝ))
  have hFixed (n : ℕ) (u : H.E) : P n (P n u) = P n u := by
    change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) u = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let V (n : ℕ) : movingEnergyCore E :=
    ⟨P n v, hDomain n (Nat.cast_nonneg n) _ (hFixed n v)⟩
  have hCommute (m n : ℕ) :
      movingCorePower E m (V n) = P n (movingCorePower E m v) :=
    graphUnique (movingCorePower_graph E m (V n))
      (projectionGraph measurableSet_Iic (powerMeas _) (movingCorePower_graph E m v))
  have hApprox (m : ℕ) : Tendsto (fun n => movingCorePower E m (V n)) atTop
      (𝓝 (movingCorePower E m v)) :=
    (spectrum_Iic_tendsto E (movingCorePower E m v)).congr fun n => (hCommute m n).symm
  have hOutput : Tendsto (fun n => Q (V n)) atTop (𝓝 (Q v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hApprox 3)).const_mul (A*K)
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using h)
    simpa only [map_sub] using hNorm (V n - v)
  have hFinite (n : ℕ) :
      |(⟪movingCorePower E (p+p) (V n), Q (V n)⟫_ℂ).im| ≤
        C*K*‖movingCorePower E p (V n)‖^2 :=
    hImag E hE (movingEnergyCore E) Q hSym K hK hDomain hCap n (V n) (hFixed n v)
      _ _ (movingCorePower_graph E p (V n))
      (by simpa only [Nat.cast_add] using movingCorePower_graph E (p+p) (V n))
  have hPair := (hApprox (p+p)).inner (𝕜 := ℂ) hOutput
  exact le_of_tendsto_of_tendsto ((Complex.continuous_im.tendsto _).comp hPair).abs
    (((hApprox p).norm.pow 2).const_mul (C*K)) (Eventually.of_forall hFinite)

end QG.Scalar.Fields
