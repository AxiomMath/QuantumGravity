import QG.Scalar.Fields.Occupation.ScalarConversionFock

/-! The staged tensor pair conversion and its sum with the physical scalar conversion.
The geometric tensor dyad transfers are supplied on the labelled momentum-spin spaces. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredSpeciesConversion

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields
open Fields.ScalarConversion (annulus lowBands_disjoint spectatorFibres
  stageBand stageBand_measurable stageLabels stageScale stageWeight stageWeight_plateau
  stageWeight_zero_outside)

set_option autoImplicit false

/-- The incident tensor tag, low dyad and frequency floor. -/
def pairSourceRegion (c : Constants) (a B : ℝ) (j : ℕ) : Set (Modes 1) :=
  {p | p.2 0 ≠ sc ∧ p.1 0 ∈ stageBand c a B j}

/-- Both tensor daughters lie in the dyad's receiving annulus and above the active floor. -/
def pairTargetRegion (c : Constants) (a B : ℝ) (j : ℕ) : Set (Modes 2) :=
  {p | ∀ i, p.2 i ≠ sc ∧ p.1 i ∈ annulus a j ∧ B ^ (-(1 / 8) : ℝ) ≤ frequency c (p.1 i)}

private theorem pairSourceRegion_measurable (c : Constants) (a B : ℝ) (j : ℕ) :
    MeasurableSet (pairSourceRegion c a B j) :=
  ((measurableSet_singleton sc).preimage ((measurable_pi_apply 0).comp measurable_snd)).compl.inter
    ((stageBand_measurable c a B j).preimage ((measurable_pi_apply 0).comp measurable_fst))

private theorem pairTargetRegion_measurable (c : Constants) (a B : ℝ) (j : ℕ) :
    MeasurableSet (pairTargetRegion c a B j) := by
  have hAnnulus : MeasurableSet (annulus a j) :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  rw [show pairTargetRegion c a B j =
    ⋂ i : Fin 2, {p : Modes 2 |
      p.2 i ≠ sc ∧ p.1 i ∈ annulus a j ∧ B ^ (-(1 / 8) : ℝ) ≤ frequency c (p.1 i)} by
        ext p; simp [pairTargetRegion]]
  apply MeasurableSet.iInter
  intro i
  have hMomentum : Measurable (fun p : Modes 2 => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hSpin : Measurable (fun p : Modes 2 => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((measurableSet_singleton sc).preimage hSpin).compl.inter
    ((hAnnulus.preimage hMomentum).inter (measurableSet_le measurable_const
      (measurable_const.mul hMomentum.norm)))

def pairSourceCut (c : Constants) (a B : ℝ) (j : ℕ) :
    Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 1) :=
  hardModeCut (pairSourceRegion_measurable c a B j)

def pairTargetCut (c : Constants) (a B : ℝ) (j : ℕ) :
    Lp ℂ 2 (dm 2) →L[ℂ] Lp ℂ 2 (dm 2) :=
  hardModeCut (pairTargetRegion_measurable c a B j)

variable (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))

/-- Cut the supplied normalized, conserving geometric transfer at both active ends. -/
def pairDyad (c : Constants) (a B : ℝ) (j : ℕ) :
    Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2) :=
  (pairTargetCut c a B j).comp ((D j).comp (pairSourceCut c a B j))

theorem pairDyad_support (c : Constants) (a B : ℝ) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    ∀ᵐ p ∂dm 2, pairDyad D c a B j u p ≠ 0 → p ∈ pairTargetRegion c a B j := by
  filter_upwards [hardModeCut_ae (pairTargetRegion_measurable c a B j)
    (D j (pairSourceCut c a B j u))] with p hp h
  by_contra hOut
  exact h (hp.trans (indicator_of_notMem hOut _))

theorem pairDyad_adjoint (c : Constants) (a B : ℝ) (j : ℕ) :
    (pairDyad D c a B j).adjoint =
      (pairSourceCut c a B j).comp ((D j).adjoint.comp (pairTargetCut c a B j)) := by
  have h₁ : (pairSourceCut c a B j).adjoint = pairSourceCut c a B j :=
    (hardModeCut_selfAdjoint (pairSourceRegion_measurable c a B j)).star_eq
  have h₂ : (pairTargetCut c a B j).adjoint = pairTargetCut c a B j :=
    (hardModeCut_selfAdjoint (pairTargetRegion_measurable c a B j)).star_eq
  simp only [pairDyad, ContinuousLinearMap.adjoint_comp, h₁, h₂, ContinuousLinearMap.comp_assoc]

def stagePairTransfer (c : Constants) (a B : ℝ) :
    Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2) :=
  ∑ j ∈ stageLabels B, stageWeight B j • pairDyad D c a B j

theorem stagePairTransfer_adjoint (c : Constants) (a B : ℝ) :
    (stagePairTransfer D c a B).adjoint =
      ∑ j ∈ stageLabels B, stageWeight B j • (pairDyad D c a B j).adjoint := by
  simp only [stagePairTransfer, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((stageWeight B j : ℝ) : ℂ) • pairDyad D c a B j).adjoint =
    ((stageWeight B j : ℝ) : ℂ) • (pairDyad D c a B j).adjoint
  rw [map_smulₛₗ, Complex.conj_ofReal]

private theorem pairSourceCut_comp (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    (i j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    pairSourceCut c a B i (pairSourceCut c a B j u) =
      if i = j then pairSourceCut c a B j u else 0 := by
  apply Lp.ext
  filter_upwards [hardModeCut_ae (pairSourceRegion_measurable c a B i) (pairSourceCut c a B j u),
    hardModeCut_ae (pairSourceRegion_measurable c a B j) u, Lp.coeFn_zero ℂ 2 (dm 1)]
    with p hi hj hzero
  change pairSourceCut c a B i (pairSourceCut c a B j u) p =
    (pairSourceRegion c a B i).indicator (pairSourceCut c a B j u) p at hi
  change pairSourceCut c a B j u p = (pairSourceRegion c a B j).indicator u p at hj
  rw [hi]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl]
    by_cases hp : p ∈ pairSourceRegion c a B j
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, hj, indicator_of_notMem hp]
  · rw [ite_eq_right hij, hzero, Pi.zero_apply]
    by_cases hp : p ∈ pairSourceRegion c a B i
    · have hn : p ∉ pairSourceRegion c a B j := fun hp' =>
        Set.disjoint_left.mp (lowBands_disjoint ha hij) hp.2.1 hp'.2.1
      rw [indicator_of_mem hp, hj, indicator_of_notMem hn]
    · rw [indicator_of_notMem hp]

/-- The stage multiplier on one incident dyad is exactly the original scalar weight. -/
theorem stagePairTransfer_onDyad (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    stagePairTransfer D c a B (pairSourceCut c a B j u) =
      stageWeight B j • pairDyad D c a B j u := by
  have hSelf : pairDyad D c a B j (pairSourceCut c a B j u) = pairDyad D c a B j u := by
    rw [pairDyad, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      pairSourceCut_comp c ha, ite_eq_left rfl]
    rfl
  have hOther (i : ℕ) (hi : i ≠ j) :
      pairDyad D c a B i (pairSourceCut c a B j u) = 0 := by
    simp only [pairDyad, ContinuousLinearMap.comp_apply, pairSourceCut_comp c ha, ite_eq_right hi, map_zero]
  simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by rw [hOther i hi, smul_zero])
    (fun hj => by rw [stageWeight_zero_outside hB hj, zero_smul]), hSelf]

theorem stagePairTransfer_plateau (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {j : ℕ} (hj : (2 : ℝ)^j ≤ stageScale B) (u : Lp ℂ 2 (dm 1)) :
    stagePairTransfer D c a B (pairSourceCut c a B j u) = pairDyad D c a B j u := by
  rw [stagePairTransfer_onDyad D c ha hB, stageWeight_plateau hB hj, one_smul]

/-- Apply the same active transfer in each spectator momentum-spin fibre. -/
def pairSpectatorTransfer (c : Constants) (a B : ℝ) (n : ℕ) :
    Lp ℂ 2 (dm (1+n)) →L[ℂ] Lp ℂ 2 (dm (2+n)) :=
  (spectatorFibres 2 n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((stagePairTransfer D c a B).compLpL 2 (dm n)).comp
      (spectatorFibres 1 n).toContinuousLinearEquiv.toContinuousLinearMap)

theorem pairSpectatorTransfer_read (c : Constants) (a B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (dm (1+n))) :
    ∀ᵐ x ∂dm n, spectatorFibres 2 n (pairSpectatorTransfer D c a B n u) x =
      stagePairTransfer D c a B (spectatorFibres 1 n u x) := by
  let w := spectatorFibres 1 n u
  have h : spectatorFibres 2 n (pairSpectatorTransfer D c a B n u) =
      (stagePairTransfer D c a B).compLpL 2 (dm n) w :=
    (spectatorFibres 2 n).apply_symm_apply _
  rw [h]
  exact (stagePairTransfer D c a B).coeFn_compLpL w

/-- One annihilation and two symmetric creations divided by the square root of the pair factorial. -/
def pairBoseCoefficient (n : ℕ) : ℝ :=
  Real.sqrt (((1+n).factorial : ℝ) / n.factorial) *
    Real.sqrt (((2+n).factorial : ℝ) / n.factorial) / Real.sqrt 2

def pairFockRow {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    (a B : ℝ) (n : ℕ) : Op H :=
  pairBoseCoefficient n • hardFockCollision F (pairSpectatorTransfer D c a B n)

theorem pairFockRow_count {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    (a B : ℝ) (n : ℕ) :
    (F.number.P {((2+n : ℕ) : ℝ)}).comp (pairFockRow D c F a B n) = pairFockRow D c F a B n ∧
      (pairFockRow D c F a B n).comp (F.number.P {((1+n : ℕ) : ℝ)}) = pairFockRow D c F a B n := by
  obtain ⟨ho, hi⟩ := hardFockCollision_count F (pairSpectatorTransfer D c a B n)
  simp only [pairFockRow, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ho, hi, and_self]

theorem pairFockRow_adjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    (a B : ℝ) (n : ℕ) :
    (pairFockRow D c F a B n).adjoint =
      pairBoseCoefficient n • hardFockCollision F (pairSpectatorTransfer D c a B n).adjoint := by
  change (((pairBoseCoefficient n : ℝ) : ℂ) • hardFockCollision F
    (pairSpectatorTransfer D c a B n)).adjoint =
      ((pairBoseCoefficient n : ℝ) : ℂ) • hardFockCollision F (pairSpectatorTransfer D c a B n).adjoint
  rw [map_smulₛₗ, Complex.conj_ofReal, hardFockCollision_adjoint]

/-- Keep exactly the TT raising rows whose incident count is at most B⁴. -/
def pairFockTransfer {H : Hilbert} (c : Constants) (F : Fock H c.hbar) (a B : ℝ) : Op H :=
  ∑ n ∈ Finset.range ⌊B ^ 4⌋₊, pairFockRow D c F a B n

theorem pairFockTransfer_adjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    (a B : ℝ) :
    (pairFockTransfer D c F a B).adjoint =
      ∑ n ∈ Finset.range ⌊B ^ 4⌋₊,
        pairBoseCoefficient n • hardFockCollision F (pairSpectatorTransfer D c a B n).adjoint := by
  simp only [pairFockTransfer, _root_.map_sum, pairFockRow_adjoint]

theorem pairFockTransfer_count {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    (a B : ℝ) (n : ℕ) (v : H.E) :
    pairFockTransfer D c F a B (F.number.P {((1+n : ℕ) : ℝ)} v) =
      if n < ⌊B ^ 4⌋₊ then pairFockRow D c F a B n v else 0 := by
  have hRow (k : ℕ) :
      pairFockRow D c F a B k (F.number.P {((1+n : ℕ) : ℝ)} v) =
        if k = n then pairFockRow D c F a B k v else 0 := by
    simp only [pairFockRow, _root_.smul_apply, hardFockCollision, ContinuousLinearMap.comp_apply,
      hardFockColumn_count, Nat.add_left_cancel_iff]
    split <;> simp
  simp only [pairFockTransfer, _root_.sum_apply, hRow]
  by_cases hn : n < ⌊B ^ 4⌋₊
  · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right hk]
  · rw [ite_eq_right hn, Finset.sum_eq_zero]
    intro k hk
    apply ite_eq_right
    intro h
    subst k
    exact hn (Finset.mem_range.mp hk)

/-- The one-to-many transfer contains both the tensor pair and scalar triple rows. -/
def stageFockTransfer {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) : Op H :=
  pairFockTransfer D c F a B + ScalarConversion.stageFockTransfer c F ha B

theorem stageFockTransfer_adjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) :
    (stageFockTransfer D c F ha B).adjoint =
      (pairFockTransfer D c F a B).adjoint + (ScalarConversion.stageFockTransfer c F ha B).adjoint :=
  map_add ContinuousLinearMap.adjoint _ _

def pairFockHamiltonian {H : Hilbert} (c : Constants) (F : Fock H c.hbar) (a B : ℝ) : Op H :=
  ((c.hbar * Real.pi / 2 : ℝ) : ℂ) •
    (Complex.I • (pairFockTransfer D c F a B - (pairFockTransfer D c F a B).adjoint))

/-- The generator with the Book I sign and the original ħπ/2 factor. -/
def stageFockHamiltonian {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) : Op H :=
  ((c.hbar * Real.pi / 2 : ℝ) : ℂ) •
    (Complex.I • (stageFockTransfer D c F ha B - (stageFockTransfer D c F ha B).adjoint))

theorem stageFockHamiltonian_sum {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) :
    stageFockHamiltonian D c F ha B =
      pairFockHamiltonian D c F a B + ScalarConversion.stageFockHamiltonian c F ha B := by
  rw [stageFockHamiltonian, stageFockTransfer_adjoint, stageFockTransfer, add_sub_add_comm]
  simp only [pairFockHamiltonian, ScalarConversion.stageFockHamiltonian, smul_add]

theorem stageFockHamiltonian_selfAdjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) :
    IsSelfAdjoint (stageFockHamiltonian D c F ha B) := by
  rw [IsSelfAdjoint, stageFockHamiltonian, star_smul, star_smul, star_sub]
  change star ((c.hbar * Real.pi / 2 : ℝ) : ℂ) •
    (star Complex.I • ((stageFockTransfer D c F ha B).adjoint -
      ((stageFockTransfer D c F ha B).adjoint).adjoint)) = _
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    ContinuousLinearMap.adjoint_adjoint, neg_smul, ← smul_neg, neg_sub]

end QG.Scalar.Integration.RegisteredSpeciesConversion
