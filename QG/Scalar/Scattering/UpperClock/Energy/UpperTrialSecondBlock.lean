import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedSpectrum

/-! The bounded second-block perturbation uses the full output of the
interaction and the free-energy leakage from the row. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open FixedSpectrumAssembly (restrictOp restrictOp_apply)

variable {H : Hilbert}

/-- The Gram perturbation keeps the interaction column before compressing
its output. The second column is the bounded form of `[E,U]U`. -/
def secondTrialGram (U E C : Op H) : Op H :=
  star (C * U) * (C * U) + star ((1 - U) * E * U) * ((1 - U) * E * U)

/-- A bounded representative for the second trial operator on a coarse
row. Here `E` and `C` must agree with free energy and the trial interaction
on the input row when used for the physical construction. -/
def secondTrialBlock (U E C : Op H) (s : ℝ) : Op H :=
  U * (E + C) * U + (s : ℂ) • secondTrialGram U E C

theorem secondTrialBlock_leakage {U : Op H} (hU : IsStarProjection U) (E : Op H) :
    (1 - U) * E * U = (E * U - U * E) * U := by
  rw [sub_mul, sub_mul, sub_mul, one_mul, mul_assoc E U U, hU.isIdempotentElem.eq]

theorem secondTrialGram_nonneg (U E C : Op H) : 0 ≤ secondTrialGram U E C :=
  add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

theorem secondTrialBlock_selfAdjoint {U E C : Op H} (hU : IsStarProjection U)
    (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) :
    IsSelfAdjoint (secondTrialBlock U E C s) := by
  change star (secondTrialBlock U E C s) = _
  simp only [secondTrialBlock, secondTrialGram, star_add, star_mul, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_star, hU.isSelfAdjoint.star_eq,
    hE.star_eq, hC.star_eq, mul_assoc]

private theorem secondTrialBlock_mul_row {U : Op H} (hU : IsStarProjection U)
    (E C : Op H) (s : ℝ) :
    secondTrialBlock U E C s * U = secondTrialBlock U E C s := by
  simp only [secondTrialBlock, secondTrialGram, add_mul, smul_mul_assoc, mul_assoc,
    hU.isIdempotentElem.eq]

private theorem secondTrialBlock_reduces_row {U E C : Op H} (hU : IsStarProjection U)
    (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) :
    Commute U (secondTrialBlock U E C s) := by
  have h := secondTrialBlock_mul_row hU E C s
  have h' : U * secondTrialBlock U E C s = secondTrialBlock U E C s := by
    simpa only [star_mul, hU.isSelfAdjoint.star_eq, (secondTrialBlock_selfAdjoint hU hE hC s).star_eq]
      using congrArg star h
  exact h'.trans h.symm

/-- The block inherits commutation with a self-adjoint operator that
commutes with the row and both input columns. -/
theorem secondTrialBlock_commutes {U E C Q : Op H} (hQ : IsSelfAdjoint Q)
    (hU : Commute U Q) (hE : Commute E Q) (hC : Commute C Q) (s : ℝ) :
    Commute (secondTrialBlock U E C s) Q := by
  have gram {K : Op H} (hK : Commute K Q) : Commute (star K * K) Q := by
    apply Commute.mul_left _ hK
    rw [← hQ.star_eq]
    exact hK.star_star
  have h₁ := gram (hC.mul_left hU)
  have h₂ := gram (((Commute.one_left Q).sub_left hU).mul_left hE |>.mul_left hU)
  exact ((hU.mul_left (hE.add_left hC)).mul_left hU).add_left
    ((h₁.add_left h₂).smul_left _)

/-- The row restriction of the second trial operator uses the actual
range of the coarse projection. -/
def secondTrialRowOperator (D : FixedRowHilbertSum H) (i : Option ℕ)
    (E C : Op H) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) :
    Op (D.block i) :=
  restrictOp D (secondTrialBlock (D.projection i) E C s) i
    (secondTrialBlock_reduces_row (D.isStarProjection i) hE hC s)

theorem secondTrialRowOperator_apply (D : FixedRowHilbertSum H) (i : Option ℕ)
    (E C : Op H) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ)
    (v : (D.block i).E) :
    (secondTrialRowOperator D i E C hE hC s v).val = secondTrialBlock (D.projection i) E C s v.val :=
  rfl

theorem secondTrialRowOperator_selfAdjoint (D : FixedRowHilbertSum H) (i : Option ℕ)
    (E C : Op H) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) :
    IsSelfAdjoint (secondTrialRowOperator D i E C hE hC s) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  exact (secondTrialBlock_selfAdjoint (D.isStarProjection i) hE hC s).isSymmetric v.val w.val

theorem secondTrialRowOperator_commutes (D : FixedRowHilbertSum H) (i : Option ℕ)
    {E C Q : Op H} (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ)
    (hQ : IsSelfAdjoint Q) (hUQ : Commute (D.projection i) Q)
    (hEQ : Commute E Q) (hCQ : Commute C Q) :
    Commute (secondTrialRowOperator D i E C hE hC s) (restrictOp D Q i hUQ) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (secondTrialBlock_commutes hQ hUQ hEQ hCQ s).eq v.val

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

/-- The two uncompressed columns `E` and `C` supply the exact second
operators in the clipped joint assembly. The coefficient and the bounded
column representatives are inputs of the physical trial. -/
theorem exists_secondRoundedTrialSpectrum (D : FixedRowHilbertSum x.H) (d : ℕ → ℝ)
    (E C : Option ℕ → Op x.H) (s : Option ℕ → ℝ)
    (hE : ∀ i, IsSelfAdjoint (E i)) (hC : ∀ i, IsSelfAdjoint (C i))
    (hRowA : ∀ i, Commute (D.projection i) A.active)
    (hRowP : ∀ i B, MeasurableSet B →
      Commute (D.projection i) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hEA : ∀ i, Commute (E i) A.active) (hCA : ∀ i, Commute (C i) A.active)
    (hEP : ∀ i B, MeasurableSet B → Commute (E i) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hCP : ∀ i B, MeasurableSet B → Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    let T i := secondTrialRowOperator D i (E i) (C i) (hE i) (hC i) (s i)
    ∃ J : Spectral x.H Four, ∃ R : ∀ i : Option ℕ, Spectral (D.block i) Four,
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
      (∀ B, MeasurableSet B →
        J.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) =
        (QG.Scalar.Binding.BoundedBlockSpectrum.boundedSpectrum (T i)
          (secondTrialRowOperator_selfAdjoint D i (E i) (C i) (hE i) (hC i) (s i))).P U) ∧
      (∀ i B (hB : MeasurableSet B), (R i).P (Prod.snd ⁻¹' B) =
        restrictOp D (x.F.charge.P (Prod.snd ⁻¹' B)) i (hRowP i B hB)) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        D.coordinates (J.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge d i ⁻¹' B) (D.coordinates (A.active v) (some i))) := by
  intro T
  exact exists_roundedTrialSpectrum x A D d T
    (fun i => secondTrialRowOperator_selfAdjoint D i (E i) (C i) (hE i) (hC i) (s i)) hRowA hRowP
    (fun i => secondTrialRowOperator_commutes D i (hE i) (hC i) (s i)
      A.projection.1 (hRowA i) (hEA i) (hCA i))
    (fun i B hB => secondTrialRowOperator_commutes D i (hE i) (hC i) (s i)
      (x.F.charge.symm _ (measurable_snd hB)) (hRowP i B hB) (hEP i B hB) (hCP i B hB))

end QG.Scalar.Scattering
