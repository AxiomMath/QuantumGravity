import QG.Scalar.Scattering.DatedPackets.DatedFlightInputs
import QG.Scalar.Scattering.DatedPackets.DatedFlightBall
import QG.Scalar.Scattering.DatedPackets.DatedFlightCompression
import QG.Scalar.Scattering.DatedPackets.DatedFlightInvariant
import QG.Scalar.Scattering.DatedPackets.DatedFlightLegCut
import QG.Scalar.Scattering.DatedPackets.DatedFlightDaughters
import QG.Scalar.Scattering.DatedPackets.DatedFlightOccupations

/-! The physical polynomial is supported on a shrinking energy interval.
The projection on every leg passes through all ordered removals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

open private tensorMap_ext from QG.Scalar.Scattering.Products.OrderedCrossing

private theorem legCut_opening {R : ℝ} {P : Op x.H}
    (hP : ∀ v, boundedEnergy x (c.hbar * R) v → P v = v)
    {r : x.H.E}
    (ho : let Q := x.F.energy.P (Iic (c.hbar * R))
          orderedTensorMap Q Q (orderedOpening S T r) = orderedOpening S T r) :
    orderedTensorMap P P (orderedOpening S T r) = orderedOpening S T r := by
  let Q := x.F.energy.P (Iic (c.hbar * R))
  have hPQ (v : x.H.E) : P (Q v) = Q v := by
    apply hP
    unfold Q
    rw [boundedEnergy, ← mul_apply_eq_comp,
      ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have he : orderedTensorMap P P ∘L orderedTensorMap Q Q = orderedTensorMap Q Q := by
    apply tensorMap_ext
    intro u v
    rw [ContinuousLinearMap.comp_apply, orderedTensorMap_pure, orderedTensorMap_pure,
      hPQ u, hPQ v]
  have h := DFunLike.congr_fun he (orderedOpening S T r)
  rw [ContinuousLinearMap.comp_apply, ho] at h
  exact h

/-- The same scale and threshold work for all weights and dates. -/
theorem DatedFlightColumns.support (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        boundedEnergy x (((n+k : ℕ) : ℝ) * (c.hbar * L ^ (-1+ε))) (D.C k t u) := by
  filter_upwards [datedFlight_daughters_local p hT hF hε, datedFlight_adjoint_local p hT hF hε,
    eventually_ge_atTop (1 : ℝ)] with L hd ha hL k t u hu hs
  let R := L ^ (-1+ε)
  let P := datedFlightLegCut S R
  obtain ⟨hp,hid,h0,hsp,hfix,he⟩ :=
    datedFlight_leg_cut p S hF (R := R) (Real.rpow_nonneg (zero_le_one.trans hL) _)
  refine he _ _ (D.low hu t k) ?_
  let F := P - ContinuousLinearMap.id ℂ x.H.E
  change P (D.C k t u) = D.C k t u
  apply sub_eq_zero.mp
  refine datedFlight_vanish_ball (fun v => F (D.C k t v))
    (B := ‖F‖ * D.price k) ?_ ?_ ?_ hu hs
  · intro v hv
    rw [mul_assoc]
    exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.bound k t v hv) (norm_nonneg _))
  · intro v d hv hd' b
    rw [D.linear k t v d hv hd' b, map_add, map_smul]
  · intro g hg hb
    let q := fun i => freeFlight t (z.undo (j i) (g i))
    have hq := fun i => datedFlight_inputs z S hF (j i) t (hg i) (hb i)
    have hband := mul_le_mul_of_nonneg_left (datedFlight_radius hL hε.le) c.quantum.le
    have hweight := datedFlightWeight_fixed S T P (2*n+6)
      (fun i => p.single (q i)) (fun i => markComplex (j i) (orderedShift S) (q i))
      hp hid h0 hsp (fun i => hfix _ (boundedEnergy_mono hband (hq i).1))
      (fun i => legCut_opening hfix (hd _ (hq i).2))
      (fun i y => hfix _ (ha _ y (hq i).2)) Finset.univ k
    rw [D.product k t g hg]
    simp only [F, sub_apply, ContinuousLinearMap.id_apply,
      datedFlightProduct, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    rw [hweight, sub_self, smul_zero]

end QG.Scalar.Scattering
