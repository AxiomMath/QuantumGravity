import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! The Newton strong centre stays in a common order-two ball along the
registered signed Einstein flow. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness QG.Approximation
open QG.Scalar.Geometry (lower_X solveEinsteinFlow xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A common order-two bound for the sheared initial and propagated amplitudes. -/
def OrbitCap {c : Constants} {X : Realized c} (e : Canonical.Background X) : Prop :=
  ∀ {u : Amp}, SmoothEnergy u → xNorm 6 u ≤ e.small →
    xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c u) ≤ 1/4 ∧
    ∀ {t : ℝ}, 0 < xNorm 6 u → |t| * xNorm 6 u ≤ e.time →
      xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c (e.flow u t)) ≤ 1/4

theorem registered_orbit_cap (c : Constants) :
    ∃ δ > 0, ∃ τ > 0, ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon),
      cap ≤ δ → horizon ≤ τ → ∀ {P : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
      (o : OperatingData completedHilbert), OrbitCap (D.background F p o) := by
  obtain ⟨C, hC, hCentre⟩ := QG.Scalar.Laboratory.newton_strong_centre c
  let ρ : ℝ := (1/4) / (1 + C)
  have hDen : 0 < 1 + C := by positivity
  have hρ : 0 < ρ := div_pos (by norm_num) hDen
  have hρOne : ρ ≤ 1 := (div_le_iff₀ hDen).mpr (by linarith only [hC])
  have hShear {y : Amp} (hy : SmoothEnergy y) (hSize : xNorm 6 y ≤ ρ) :
      xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c y) ≤ 1/4 := by
    have hTwo := (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hSize
    have hSq : xNorm 2 y ^ 2 ≤ xNorm 2 y := by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left (hTwo.trans hρOne) (xNorm_nonneg 2 y)
    obtain ⟨hCentreX, _, hDifference⟩ := hCentre (hy 2)
    calc
      _ ≤ xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c y - y) + xNorm 2 y := by
        simpa only [sub_add_cancel] using xNorm_add_le (x_sub hCentreX (hy 2)) (hy 2)
      _ ≤ C * xNorm 2 y ^ 2 + xNorm 2 y := add_le_add hDifference le_rfl
      _ ≤ xNorm 2 y * (1 + C) := by
        rw [mul_add, mul_one, mul_comm (xNorm 2 y) C, add_comm (xNorm 2 y)]
        exact add_le_add (mul_le_mul_of_nonneg_left hSq hC) le_rfl
      _ ≤ 1/4 := (le_div_iff₀ hDen).mp hTwo
  let G := solveEinsteinFlow c
  have hGrowthOne : 1 ≤ G.growth := G.bound_ge_one.trans G.sizes.2.2.1
  have hGrowthPos : 0 < G.growth := zero_lt_one.trans_le hGrowthOne
  let δ := min G.size (ρ / G.growth)
  refine ⟨δ, lt_min G.sizes.1 (div_pos hρ hGrowthPos), G.time, G.sizes.2.1, ?_⟩
  intro r₀ cap horizon D hcap htime P m F p o u hu hSize
  have hInput : xNorm 6 u ≤ δ := hSize.trans (D.size_le.trans hcap)
  have hBudget : xNorm 6 u ≤ ρ / G.growth := hInput.trans (min_le_right _ _)
  refine ⟨hShear hu (hBudget.trans (div_le_self hρ.le hGrowthOne)), ?_⟩
  intro t hPos ht
  have hAdmissible : xNorm 6 u ∈ Ioc 0 G.size := ⟨hPos, hInput.trans (min_le_left _ _)⟩
  have hClock : |t| ≤ 4 * G.time / xNorm 6 u := (le_div_iff₀ hPos).mpr <|
    ht.trans ((D.time_le.trans htime).trans (by linarith only [G.sizes.2.1]))
  obtain ⟨hSolved, hGrowth⟩ := G.solved u hu (xNorm 6 u) le_rfl (G.public_size hAdmissible)
  change xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c (D.e.flow u t)) ≤ 1/4
  rw [D.flow]
  apply hShear (hSolved.2 t (abs_le.mp hClock)).2.1
  exact (hGrowth t hClock).trans (by
    rw [mul_comm]
    exact (le_div_iff₀ hGrowthPos).mp hBudget)

end QG.Scalar.Dynamics.Einstein
