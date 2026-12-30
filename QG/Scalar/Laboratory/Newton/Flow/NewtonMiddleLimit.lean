import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyVariation

/-! The two signed copies have the same scalar and physical gradient limit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The extra signed difference vanishes with its first variation,
using the same chosen stage word for both terms. -/
theorem newton_middle_limit (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → K*t^7 ≤ P.b₀*a^3 →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ (j : ℕ → ℕ) (hj : ∀ n, P.first ≤ j n), Tendsto j atTop atTop →
      (∀ n, 1 ≤ ℓ (j n)) → ∀ {u : ℕ → E} {y : E}, ‖y‖ < t → Tendsto u atTop (𝓝 y) →
        NewtonFirstLimit u (fun n => newtonPhysicalMiddle d P ⟨j n,hj n⟩)
          (c.mass⁻¹^2 * (strongFree y ^ 2 * trialEinsteinPhysicalRemainder c y))
          (c.mass⁻¹^2 • newtonMassLimitGradient c y) := by
  obtain ⟨r,K,hr,hK,copy⟩ := newton_copy_variation c
  refine ⟨r,K,hr,hK,?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hS hb hℓ j hj hjt hWidth u y hy hu
  let p n := (P.words ⟨j n,hj n⟩).saturation
  have hp (n i : ℕ) (hi : i ≤ j n) (v : ℝ) (hv : v ∈ Icc (-(P.b₀*a^3)) (P.b₀*a^3)) :
      |iteratedDeriv i (p n).eval v - iteratedDeriv i id v| ≤
        Real.exp (-8 * (j n : ℝ)^4) * (P.b₀*a^3) := by
    rw [← mul_assoc]
    exact (P.words ⟨j n,hj n⟩).saturation_jets i hi v hv
  have edge {q : ℝ} (hq : 1 ≤ q) := copy a ht htr hS j (fun n => P.start.trans (hj n))
    (fun n => b (j n)) (fun n => ℓ (j n)) (fun n => P.lower _ (hj n))
    (fun n => P.upper _ (hj n)) hWidth hjt (tendsto_natCast_atTop_atTop.comp (hb.comp hjt))
    (hℓ.comp hjt) p hp hq hy hu
  have one := edge (q := 1) le_rfl
  have two := edge (q := 2) (by norm_num)
  have both := one.add ((one.sub two).const_mul (1/7:ℝ))
  simp only [sub_self,mul_zero,smul_zero,add_zero] at both
  exact both

end QG.Scalar.Laboratory
