import QG.Scalar.Fields.Transfers.MovingHardSpectatorAdjoint
import QG.Scalar.Fields.Transfers.MovingHardSpectatorOrbit

/-! The two separated spectator factors of a several-leg collision. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.LogMass

variable {a b l : ℕ}

/-- The normalized several-leg block with its two exterior maps.
Specifying a Bose-screen projection for each map puts both at their
physical ends of the separated collision word. -/
def hardSpectatorCollisionBlock (r : ℝ)
    (I : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l)
    (O : HardSpectatorL2 b l →L[ℂ] HardSpectatorL2 b l)
    (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l) :
    HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l :=
  (↑(Real.sqrt ((((a+1)+l).choose (a+1) : ℝ) *
      (((b+1)+l).choose (b+1) : ℝ))) : ℂ) •
    O.comp ((hardSpectatorSeparatedProduct b l r).comp
      (A.comp ((hardSpectatorSeparatedProduct a l r).comp I)))

/-- Reversal interchanges the two exterior maps and the adjoint middle.
The spectator products are the original self-adjoint factors on each side. -/
theorem hardSpectatorCollisionBlock_adjoint (r : ℝ)
    (I : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l)
    (O : HardSpectatorL2 b l →L[ℂ] HardSpectatorL2 b l)
    (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l) :
    (hardSpectatorCollisionBlock r I O A).adjoint =
      hardSpectatorCollisionBlock r O.adjoint I.adjoint A.adjoint := by
  have h (j : ℕ) : (hardSpectatorSeparatedProduct j l r).adjoint =
      hardSpectatorSeparatedProduct j l r :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (hardSpectatorSeparatedProduct_selfAdjoint j l r)
  simp only [hardSpectatorCollisionBlock, map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.comp_assoc]
  rw [mul_comm]

/-- Both signs and both cuts have the same bounded-list constant. It is
independent of radius, with the spectator price raised to twice the
actual spectator count. -/
theorem hardSpectatorCollisionBlock_norm (r : ℝ)
    (I : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l)
    (O : HardSpectatorL2 b l →L[ℂ] HardSpectatorL2 b l)
    (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l)
    (hI : ‖I‖ ≤ 1) (hO : ‖O‖ ≤ 1) :
    ‖hardSpectatorCollisionBlock r I O A‖ ≤
      Real.sqrt ((((a+1)+l).choose (a+1) : ℝ) * (((b+1)+l).choose (b+1) : ℝ)) *
      ((1 + ∫ q, ‖hardSpectatorAngularEta q‖)^(l+l) * ‖A‖) := by
  let K := (1 + ∫ q, ‖hardSpectatorAngularEta q‖)^l
  have hK : 0 ≤ K := by
    have h : 0 ≤ ∫ q, ‖hardSpectatorAngularEta q‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp [K]
    positivity
  have ha : ‖hardSpectatorSeparatedProduct a l r‖ ≤ K :=
    hardSpectatorSeparatedProduct_norm a l r
  have hb : ‖hardSpectatorSeparatedProduct b l r‖ ≤ K :=
    hardSpectatorSeparatedProduct_norm b l r
  simp only [hardSpectatorCollisionBlock, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖O‖ * (‖hardSpectatorSeparatedProduct b l r‖ *
        (‖A‖ * (‖hardSpectatorSeparatedProduct a l r‖ * ‖I‖))) := by
      apply (O.opNorm_comp_le _).trans
      gcongr
      apply ((hardSpectatorSeparatedProduct b l r).opNorm_comp_le _).trans
      gcongr
      apply (A.opNorm_comp_le _).trans
      gcongr
      exact (hardSpectatorSeparatedProduct a l r).opNorm_comp_le _
    _ ≤ 1 * (K * (‖A‖ * (K * 1))) := by gcongr
    _ = _ := by
      rw [pow_add]
      dsimp only [K]
      ring

variable {n m : ℕ} {R B : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}

/-- Both exterior restrictions and the left spectator product preserve
free escape of the exact compact middle. The right exterior map acts
on the original free input when it commutes with its free multiplier. -/
theorem hardSpectatorCollisionBlock_cartesian_decay (c : Constants) (hE : Measurable E)
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hB : ∀ d e z, ‖K d e z‖ ≤ B)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (r : ℝ) (ϑ : Cutoff)
    (I : HardSpectatorL2 (n+1) l →L[ℂ] HardSpectatorL2 (n+1) l)
    (O : HardSpectatorL2 m l →L[ℂ] HardSpectatorL2 m l)
    (hI : ∀ t v, I (hardSpectatorOriginalFree c ((n+2)+l) t v) =
      hardSpectatorOriginalFree c ((n+2)+l) t (I v)) (u : HardSpectatorL2 (n+1) l) :
    Tendsto (fun t => hardSpectatorCollisionBlock r I O
      (hardSpectatorCartesianRow c hE hR hmK hB hK) (hardSpectatorOriginalFree c ((n+2)+l) t u))
        (cocompact ℝ) (𝓝 0) := by
  let W := O.comp (hardSpectatorSeparatedProduct m l r)
  have h := (W.continuous.tendsto 0).comp
    (hardSpectatorCartesianRow_separated_decay c hE hR hmK hB hK r ϑ (I u))
  rw [map_zero] at h
  have h' := h.const_smul
    (↑(Real.sqrt ((((n+2)+l).choose (n+2) : ℝ) * (((m+1)+l).choose (m+1) : ℝ))) : ℂ)
  rw [smul_zero] at h'
  exact h'.congr fun t => by
    simp only [Function.comp_apply, W, hardSpectatorCollisionBlock, smul_apply,
      ContinuousLinearMap.comp_apply, hI]

end QG.Scalar.Fields
