import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives
import QG.Scalar.Integration.Placement.RelativeOrders

/-! The ordinary power cost of a signed kick in placed coordinates. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration (PowerOrderOn)

namespace QG.Scalar.Dynamics.Radiation

open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false

/-- Apply the signed generator between the two placement maps, then lower
the output power from the integer generator order. -/
private theorem placed_kick_order {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) (V : Unitary x.H x.H)
    {p q : ℝ} (m : ℕ) (hIn : PowerOrderOn x.F.energy V.symm univ p ((m+1 : ℕ) : ℝ))
    (hOut : PowerOrderOn x.F.energy V univ m m) (hq : q ≤ m) (z : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power p) v y →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (x.J (V.symm v)) d ∧
        x.F.energy.graphBound q (V (x.J.symm d)) (C*L^(3/2 : ℝ)*‖y‖) := by
  obtain ⟨I, _, hUndo⟩ := hIn
  obtain ⟨O, hO, hRestore⟩ := hOut
  obtain ⟨G, hG, hKick⟩ := mid_kick_generator w a S B hx hF z m
  let C := max 1 (O*G*I)
  refine ⟨C, le_max_left .., fun {L} hL t ht {v y} hy => ?_⟩
  obtain ⟨u, hu, huN⟩ := hUndo v (mem_univ v) y hy
  have hu' : Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm (x.J (V.symm v))) u := by
    rwa [x.J.symm_apply_apply]
  obtain ⟨d, hd, hGraph⟩ := hKick hL t ht hu'
  obtain ⟨b, hb, hbN⟩ := graphBound_apply hO hRestore (mem_univ (x.J.symm d)) hGraph
  obtain ⟨e, he, heN⟩ := powerMono (freeOrbit x.F c.quantum).positive hq hb
  refine ⟨d, hd, e, he, (heN.trans hbN).trans ?_⟩
  have hLpow := Real.rpow_nonneg (zero_le_one.trans hL) (3/2 : ℝ)
  calc
    _ ≤ O * (G * L^(3/2 : ℝ) * (I*‖y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huN (mul_nonneg hG hLpow)) hO
    _ = (O*G*I)*L^(3/2 : ℝ)*‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hLpow) (norm_nonneg _)

/-- Undo placement at order three, apply the actual Stone generator, and
restore placement on its output before lowering the power to `23/15`. -/
theorem placed_kick_ordinary {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) (V : Unitary x.H x.H)
    (hIn : PowerOrderOn x.F.energy V.symm univ (46/15) 3)
    (hOut : PowerOrderOn x.F.energy V univ 2 2) (z : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power (46/15)) v y →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (x.J (V.symm v)) d ∧
        x.F.energy.graphBound (23/15) (V (x.J.symm d)) (C*L^(3/2 : ℝ)*‖y‖) :=
  placed_kick_order w a S B hx hF V 2
    (by simpa only [show ((2+1 : ℕ) : ℝ) = 3 by norm_num] using hIn)
    hOut (by norm_num) z

/-- An order-six input pays for the restored first generator column at
order `46/15`, using the order-four generator graph. -/
theorem placed_kick_higher {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) (V : Unitary x.H x.H)
    (hIn : PowerOrderOn x.F.energy V.symm univ 6 5)
    (hOut : PowerOrderOn x.F.energy V univ 4 4) (z : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power 6) v y →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (x.J (V.symm v)) d ∧
        x.F.energy.graphBound (46/15) (V (x.J.symm d)) (C*L^(3/2 : ℝ)*‖y‖) :=
  placed_kick_order w a S B hx hF V 4
    (by simpa only [show ((4+1 : ℕ) : ℝ) = 5 by norm_num] using hIn)
    hOut (by norm_num) z

end QG.Scalar.Dynamics.Radiation
