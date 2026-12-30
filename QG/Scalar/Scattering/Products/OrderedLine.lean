import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedLift
import QG.Scalar.Scattering.Products.OrderedVertex
import QG.Boson.Generator

/-! The ordered expansion of the cut field derivative. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson InnerProductSpace

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H) (T : Op x.H)

/-- The ordinary line and the three quadratic terms of the shear line. -/
def orderedLine (g : Amp) : ℕ → Op x.H :=
  let X := p.single g
  let d := orderedShift S g
  let q := T d
  let B := (orderedOpening S T).adjoint.comp (orderedInsert d)
  orderedLift S 1 0 (rankOne ℂ X S.vac) - orderedLift S 0 1 (rankOne ℂ S.vac X) +
    Complex.I • (orderedLift S 2 0 (rankOne ℂ q S.vac) +
      orderedLift S 0 2 (rankOne ℂ S.vac q) - orderedLift S 1 1 B)

private theorem orderedLine_cross_pair {A : Shear c} (hT : OrderedVertex S A T)
    (r u v : realFrameSpace) :
    ⟪orderedPower S 1 u, (orderedOpening S T).adjoint
      (orderedPure (orderedPower S 1 r) (orderedPower S 1 v))⟫_ℂ =
        6 / (c.hbar : ℂ) * A.A r u v := by
  have hReal : ⟪u, orderedLeg A r v⟫_ℝ = (6 / c.hbar) * A.A r u v :=
    (real_inner_comm _ _).trans ((orderedLeg_inner A r v u).trans
      (congrArg ((6 / c.hbar) * ·) (A.swap₂ r v u)))
  calc
    _ = ⟪orderedPower S 1 u, orderedPower S 1 (orderedLeg A r v)⟫_ℂ :=
      congrArg (fun w => ⟪orderedPower S 1 u, w⟫_ℂ) (hT.crossed r v)
    _ = (⟪u, orderedLeg A r v⟫_ℝ : ℂ) := by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        orderedPower_inner S 1 u (orderedLeg A r v)
    _ = _ := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hReal

private theorem orderedLine_coefficients (p q x y z h : ℂ) :
    p + (-1 : ℂ) * q + Complex.I * (3 / h * x + 3 / h * y + (-1 : ℂ) * (6 / h * z)) =
      Complex.I * (-Complex.I * (p-q) + 3 / h * (x+y-2*z)) := by
  conv_rhs => rw [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  ring

private theorem orderedLine_symbol (A : Shear c) (g : Amp) (u v : realFrameSpace) :
    pairAmp (configuration u) g + (-1 : ℂ) * pairAmp g (configuration v) +
      Complex.I * (3 / (c.hbar : ℂ) * A.A (shift g) u u +
        3 / (c.hbar : ℂ) * A.A (shift g) v v +
        (-1 : ℂ) * (6 / (c.hbar : ℂ) * A.A (shift g) u v)) =
      Complex.I * A.symbol g u v := by
  have hPoly : A.A (shift g) (v-u) (v-u) =
      A.A (shift g) u u + A.A (shift g) v v - 2 * A.A (shift g) u v := by
    simp only [map_sub, sub_apply, A.swap₂ (shift g) v u]
    ring
  have hPolyC :
      (A.A (shift g) (v-u) (v-u) : ℂ) =
        (A.A (shift g) u u : ℂ) + (A.A (shift g) v v : ℂ) - 2 * (A.A (shift g) u v : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal hPoly
  exact (orderedLine_coefficients (pairAmp (configuration u) g) (pairAmp g (configuration v))
      (A.A (shift g) u u) (A.A (shift g) v v) (A.A (shift g) u v) c.hbar).trans
    (congrArg (fun w : ℂ =>
      Complex.I * (-Complex.I * (pairAmp (configuration u) g - pairAmp g (configuration v)) +
        3 / (c.hbar : ℂ) * w)) hPolyC.symm)

theorem orderedLine_expansion (hF : x.F = S.fock c.hbar) {A : Shear c}
    (hT : OrderedVertex S A T) {g : Amp} (hg : Amplitude g) :
    OrderedExpansion S (orderedLine p S T g) (fun u v => Complex.I * A.symbol g u v) := by
  let X := p.single g
  let d := orderedShift S g
  let q := T d
  let B := (orderedOpening S T).adjoint.comp (orderedInsert d)
  have h₁ := orderedLift_expansion S (r := 1) (by decide) 0 (rankOne ℂ X S.vac)
  have h₂ := orderedLift_expansion S (r := 0) (by decide) 1 (rankOne ℂ S.vac X)
  have h₃ := orderedLift_expansion S (r := 2) (by decide) 0 (rankOne ℂ q S.vac)
  have h₄ := orderedLift_expansion S (r := 0) (by decide) 2 (rankOne ℂ S.vac q)
  have h₅ := orderedLift_expansion S (r := 1) (by decide) 1 B
  have h := (h₁.add (h₂.smul (-1))).add
    (((h₃.add h₄).add (h₅.smul (-1))).smul Complex.I)
  have hSymbol : (fun u v : realFrameSpace =>
      ⟪orderedPower S 1 u, rankOne ℂ X S.vac (orderedPower S 0 v)⟫_ℂ +
      (-1 : ℂ) * ⟪orderedPower S 0 u, rankOne ℂ S.vac X (orderedPower S 1 v)⟫_ℂ +
      Complex.I * (⟪orderedPower S 2 u, rankOne ℂ q S.vac (orderedPower S 0 v)⟫_ℂ +
        ⟪orderedPower S 0 u, rankOne ℂ S.vac q (orderedPower S 2 v)⟫_ℂ +
        (-1 : ℂ) * ⟪orderedPower S 1 u, B (orderedPower S 1 v)⟫_ℂ)) =
      (fun u v => Complex.I * A.symbol g u v) := by
    funext u v
    have hXu : ⟪orderedPower S 1 u, X⟫_ℂ = pairAmp (configuration u) g :=
      orderedPower_single_pair p S hF u hg
    have hXv : ⟪X, orderedPower S 1 v⟫_ℂ = pairAmp g (configuration v) := by
      change ⟪p.single g, orderedPower S 1 v⟫_ℂ = _
      rw [orderedPower_single p S hF v, single_inner p hg (config_valid v)]
    have hqu : ⟪orderedPower S 2 u, q⟫_ℂ = 3 / (c.hbar : ℂ) * A.A (shift g) u u :=
      hT.diagonal (shift g) u
    have hqv : ⟪q, orderedPower S 2 v⟫_ℂ = 3 / (c.hbar : ℂ) * A.A (shift g) v v := by
      change ⟪T (orderedPower S 1 (shift g)), orderedPower S 2 v⟫_ℂ = _
      rw [← inner_conj_symm, hT.diagonal]
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
    have hB : ⟪orderedPower S 1 u, B (orderedPower S 1 v)⟫_ℂ =
        6 / (c.hbar : ℂ) * A.A (shift g) u v := by
      exact orderedLine_cross_pair S T hT (shift g) u v
    simp only [inner_right_rankOne_apply, orderedPower_zero, S.vac_unit, mul_one, one_mul,
      hXu, hXv, hqu, hqv, hB]
    exact orderedLine_symbol A g u v
  rw [hSymbol] at h
  simpa only [orderedLine, X, d, q, B, sub_eq_add_neg, neg_one_smul] using h

end QG.Scalar.Scattering
