import QG.Canonical.BlackHoles.Collapse
import QG.Canonical.LapseTest
import QG.Canonical.ShiftTest
import QG.Canonical.RadialFields

/-! Unit-mass radial sections on the actual nonspherical graph.
The Laplacian condition in the conformal representation determines
the integral of the bulk. The two multipliers are tested separately. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

variable {c : Constants} {y : Amp} {a : Aux} {ψ : Function3}

/-- The identity in geometric units before fixing the surface mass. -/
theorem conformal_action (h : Stationary c y 0 a) (hy : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = ψ x ^ 4 - 1) (hn : ∀ x, 0 ≤ ψ x)
    (he : Tendsto ψ (Bornology.cobounded _) (𝓝 1)) (hp : MemLp (ψ - 1) 6 volume)
    (hi : Integrable (grad2 ψ)) :
    c.gamma * action c y 0 a = -8 * ∫ x, grad2 ψ x := by
  obtain ⟨hm, hpos, hψ, hgrad, ⟨hc, hF⟩, hV⟩ := radial_fields h hy hu hn he
  have hl := lapse_integral_zero h hc hF
  have hs (i : Axis) := shift_pairing_zero h i (hV i).1 (hV i).2
  let J : Vector3 := fun i x => (ψ x - 1) * partialD ψ i x
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hj : Current J := fun i =>
    (hψ₁.sub contDiff_const).mul (partialD_smooth (m := 1) hψ i)
  let B := bulk c (data y) (potentials a)
  have eq : (fun x => c.gamma * B x) =ᵐ[volume]
      fun x => -8 * grad2 ψ x - 8 * divergence J x := by
    have hg := divergence_flux_ae_eq h hc
    rw [hm] at hg
    exact hg.symm.trans (.of_forall (divergence_conformal hpos hψ))
  have hb : Integrable B := h.defined.1
  have h8 : Integrable (fun x => 8 * divergence J x) := by
    refine ((hi.const_mul (-8)).sub (hb.const_mul c.gamma)).congr ?_
    filter_upwards [eq] with x hx
    rw [Pi.sub_apply, hx, sub_sub_cancel]
  have hd : Integrable (divergence J) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (8:ℝ) ≠ 0)) _).mp h8
  have hz : (∫ x, divergence J x) = 0 := divergence_zero_mul_memLp hp hgrad hj hd
  have ha : action c y 0 a = (∫ x, B x) := by
    have hoff : source c y 0 a = 0 := funext fun x => source_off _ _ _ _ _ rfl
    simp only [action, functional, multipliers, hl, hs, hoff, Pi.zero_apply, Finset.sum_const_zero,
      integral_zero, add_zero, B]
  rw [ha, ← integral_const_mul, integral_congr_ae eq, integral_sub (hi.const_mul _) h8,
    integral_const_mul, integral_const_mul, hz, mul_zero, sub_zero]

end QG.Canonical.Energy

namespace QG.Canonical.BH
open ScalarModel ScalarModel.BH

theorem represents.energy {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ} {D : Surface g}
    {y : Amp} {a : Aux} (h : represents D y a) : Energy.action units y 0 a = 1 := by
  obtain ⟨hy, _, _, hu, confEq, hs, hp⟩ := h
  obtain ⟨_, hi, hm, _, he⟩ := confEq
  have hz := Energy.conformal_action hs hy (fun x => (hu x).1) (fun _ => Real.sqrt_nonneg _)
    he hp hi
  have hg : units.gamma = 16 * Real.pi := by simp [Constants.gamma, units]
  rw [hg] at hz
  have hπ := Real.pi_pos
  rw [div_eq_iff (by positivity : 2 * Real.pi ≠ 0)] at hm
  apply mul_left_cancel₀ (by positivity : 16 * Real.pi ≠ 0)
  linarith only [hz, hm]

end QG.Canonical.BH
