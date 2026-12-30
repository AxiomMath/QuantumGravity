import QG.ScalarModel.Waves
import QG.Scalar.Scattering.Trees.Vertices.Bracket
import QG.Scalar.Scattering.Collision.Angular.PacketNorm

/-! Cubic error estimates for the two unmarked dated readings. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x}
variable {f : Factors x} {w : Field x} {z : Residues p f w}

/-- Ordered pair and triple trials lie in orthogonal occupations. -/
theorem fastTrial_orthogonal (p : Packets x) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) {a : ℝ} (ha : 0 < a) :
    ⟪p.trial a v, p.trial a u⟫_ℂ = 0 :=
  inject_orthogonal p (by decide) (ordered_rescale c a ha v hv) (ordered_rescale c a ha u hu)

private theorem fastDirect_norm_div_sub (Z T : ℂ) :
    ‖Z / Complex.I - T‖ = ‖Z - Complex.I * T‖ := by
  have hDiv : Z / Complex.I - T = (Z - Complex.I * T) / Complex.I := by
    rw [sub_div, mul_comm Complex.I T, mul_div_cancel_right₀ _ Complex.I_ne_zero]
  rw [hDiv, norm_div, Complex.norm_I, div_one]

/-- The two half-entry bounds and the two order-dependent remainders control
both actual dated errors with the same cubic budget. -/
theorem fastDirect_error (m : Ends z) (u : Sector 2) (v : Sector 3) (a : ℝ)
    (t : Dates) (α β : ℂ) {ε : ℝ} (horth : ⟪p.trial a v, p.trial a u⟫_ℂ = 0)
    (hin : ‖α + (-Complex.I) / 2 * ((a ^ 3 : ℝ) • bracketTree p u v)‖ < ε / 3 * a ^ 3)
    (hout : ‖β + Complex.I / 2 * ((a ^ 3 : ℝ) • bracketTree p u v)‖ < ε / 3 * a ^ 3)
    (h₁ : ‖tested m none none (rescalePacket a u) (rescalePacket a v) (some t) - (α - β)‖ <
      ε / 3 * a ^ 3)
    (h₂ : ‖conj (tested m none none (rescalePacket a v) (rescalePacket a u) (some t)) -
      (β - α)‖ < ε / 3 * a ^ 3) :
    hardError m none none u v a (some t) < ε * a ^ 3 ∧
      hardError m none none v u a (some t) < ε * a ^ 3 := by
  let T := (a ^ 3 : ℝ) • bracketTree p u v
  let Z := tested m none none (rescalePacket a u) (rescalePacket a v) (some t)
  let W := tested m none none (rescalePacket a v) (rescalePacket a u) (some t)
  let q := ε / 3 * a ^ 3
  have hScale : ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v = T := by
    dsimp only [T]
    rw [Complex.real_smul]
  have hReverseScale : ((a ^ 3 : ℝ) : ℂ) * bracketTree p v u = conj T := by
    rw [bracketTree_adjoint p (by decide) (by decide)]
    dsimp only [T]
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hOrthRev : ⟪p.trial a u, p.trial a v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hDifference : ‖α - β - Complex.I * T‖ < q + q := by
    calc
      _ = ‖(α + (-Complex.I) / 2 * T) - (β + Complex.I / 2 * T)‖ := by
        congr 1
        ring
      _ ≤ ‖α + (-Complex.I) / 2 * T‖ + ‖β + Complex.I / 2 * T‖ := norm_sub_le _ _
      _ < _ := add_lt_add hin hout
  have hReverseDifference : ‖β - α - -(Complex.I * T)‖ < q + q := by
    rw [show β - α - -(Complex.I * T) = -(α - β - Complex.I * T) by ring, norm_neg]
    exact hDifference
  have hForward : ‖Z - Complex.I * T‖ < ε * a ^ 3 := by
    calc
      _ ≤ ‖Z - (α - β)‖ + ‖α - β - Complex.I * T‖ := by
        simpa only [dist_eq_norm] using dist_triangle Z (α - β) (Complex.I * T)
      _ < q + (q + q) := add_lt_add h₁ hDifference
      _ = _ := by dsimp only [q]; ring
  have hReverse : ‖conj W - -(Complex.I * T)‖ < ε * a ^ 3 := by
    calc
      _ ≤ ‖conj W - (β - α)‖ + ‖β - α - -(Complex.I * T)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (conj W) (β - α) (-(Complex.I * T))
      _ < q + (q + q) := add_lt_add h₂ hReverseDifference
      _ = _ := by dsimp only [q]; ring
  constructor
  · change ‖(Z - ⟪p.trial a v, p.trial a u⟫_ℂ) / Complex.I -
      ((a ^ 3 : ℝ) : ℂ) * bracketTree p u v‖ < ε * a ^ 3
    rw [horth, sub_zero, hScale, fastDirect_norm_div_sub]
    exact hForward
  · change ‖(W - ⟪p.trial a u, p.trial a v⟫_ℂ) / Complex.I -
      ((a ^ 3 : ℝ) : ℂ) * bracketTree p v u‖ < ε * a ^ 3
    rw [hOrthRev, sub_zero, hReverseScale, fastDirect_norm_div_sub]
    rw [← Complex.norm_conj (W - Complex.I * conj T), map_sub, map_mul,
      Complex.conj_I, Complex.conj_conj, neg_mul]
    exact hReverse

end QG.Scalar.Scattering
