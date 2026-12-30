import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! Read the integrated displacement field through the registered map. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

/-- The literal `Kpair` graph in `RareReturnClosingNonlinearPhysical`.
The installed bound is required only on the displacement difference of
the exact bare pair, at one fixed incident graph order. -/
theorem rareReturn_closing_pair_price_of_scaled_carry (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0))
    (hCarry : ∃ p C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let u := rareReturn_closing_pairDisplacementDifference A S B z T (L n) (b n)
      let D := (x.F.scaling (L n)).symm
      ∀ {y : x.H.E}, Graph (x.F.energy.power p) (D u) y →
        x.F.energy.graphBound (1/2) (D (x.energyMap (x.J u))) (C*‖y‖)) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      let t := L n*T
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let q := freeFlight t g
      let τ := -1 / c.hbar
      let X := configuration ((A.form (shift q)).drift (-τ)) +
        freeFlight t (configuration ((A.form (shift g)).drift τ))
      let P := S.displacement (((b n^2 : ℝ) : ℂ) • X)
      let D := (x.F.scaling (L n)).symm
      let V := (x.J.trans x.energyMap).trans D
      let pair := D.symm (rareReturn_centeredFreeColumn A S B z T (L n))
      x.F.energy.graphBound (1/2) (V (P pair) - V pair) (E n * countScale L b n) := by
  obtain ⟨p, C, hC, hCarry⟩ := hCarry
  obtain ⟨m, hm⟩ := exists_nat_ge p
  obtain ⟨E, hE, hDisplace⟩ := rareReturn_closing_pair_displacement_graph A S B hF hx
    z hz hscalar T L b hsmall hcount m
  have hConst : subpower atTop L (fun _ => C) 0 :=
    fun ε hε => hsmall.1.eventually ((radialSubpower_const C) ε hε)
  refine ⟨fun n => C*E n, closing_pair_subpower_mul hsmall.1 hConst hE, ?_⟩
  filter_upwards [hDisplace, hCarry] with n hDisp hMap
  obtain ⟨y, hy, hyN⟩ := hDisp
  obtain ⟨v, hv, hvN⟩ := powerMono (freeOrbit x.F c.quantum).positive hm hy
  obtain ⟨w, hw, hwN⟩ := hMap hv
  refine ⟨w, ?_, (hwN.trans (mul_le_mul_of_nonneg_left (hvN.trans hyN) hC)).trans_eq (by ring)⟩
  simpa only [rareReturn_closing_pairDisplacementDifference, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, map_sub] using hw

end QG.Scalar.Fields
