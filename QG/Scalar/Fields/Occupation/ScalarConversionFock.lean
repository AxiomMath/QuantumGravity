import QG.Scalar.Fields.Occupation.ScalarConversionStage
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

/-! Scalar conversion with arbitrary unchanged spectators on the physical
Fock slots. The fraction of the generator used in an outer window is
bounded after the count cap below. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields.ScalarConversion

open QG.Boson QG.Boson.Removal
open QG.Scalar.Binding.BindingSourceFubini (productFubini ae_productFubini_coe)
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

set_option maxHeartbeats 1000000

def scalarSpin (n : ℕ) : Spins n := fun _ => sc

private def scalarKet (n : ℕ) : Lp ℂ 2 (count : Measure (Spins n)) :=
  indicatorConstLp 2 (measurableSet_singleton (scalarSpin n)) (by simp) (1 : ℂ)

private def extractSpin (n : ℕ) : Lp ℂ 2 (count : Measure (Spins n)) →L[ℂ] ℂ :=
  innerSL ℂ (scalarKet n)

private theorem extractSpin_apply (n : ℕ) (u : Lp ℂ 2 (count : Measure (Spins n))) :
    extractSpin n u = u (scalarSpin n) := by
  rw [extractSpin, innerSL_apply_apply, L2.inner_def, integral_count]
  have hket (i : Spins n) : scalarKet n i = ({scalarSpin n} : Set (Spins n)).indicator 1 i :=
    ae_count_iff.mp (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton (scalarSpin n))
      (hμs := by simp) (c := (1 : ℂ))) i
  rw [Finset.sum_eq_single (scalarSpin n)]
  · rw [hket, indicator_of_mem (mem_singleton (scalarSpin n)), Pi.one_apply]
    simp [RCLike.inner_apply]
  · intro i _ hi
    rw [hket, indicator_of_notMem (by simpa using hi), inner_zero_left]
  · simp

def modeScalar (n : ℕ) : Lp ℂ 2 (dm n) →L[ℂ] Lp ℂ 2 (volume : Measure (Shell n)) :=
  ((extractSpin n).compLpL 2 volume).comp
    (productFubini volume (count : Measure (Spins n))).toContinuousLinearEquiv.toContinuousLinearMap

theorem modeScalar_read (n : ℕ) (u : Lp ℂ 2 (dm n)) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), modeScalar n u k = u (k, scalarSpin n) := by
  let v := productFubini volume (count : Measure (Spins n)) u
  have hv := ae_productFubini_coe u
  filter_upwards [(extractSpin n).coeFn_compLpL v, hv] with k hk he
  change (extractSpin n).compLpL 2 volume v k = _
  rw [hk, extractSpin_apply]
  exact ae_count_iff.mp he (scalarSpin n)

def shellOne : Lp ℂ 2 (volume : Measure (Shell 1)) ≃ₗᵢ[ℂ] MomentumL2 :=
  (trialLpReindex (MeasurableEquiv.funUnique (Fin 1) Space3)
    (volume_preserving_funUnique (Fin 1) Space3)).symm

/-- A conversion imposes the scalar tag on all three daughter modes and
reads only the scalar component of the incident mode. -/
def stageModeTransfer (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 3) :=
  (modeScalar 3).adjoint.comp ((stageTransfer c ha B).comp
    (shellOne.toContinuousLinearEquiv.toContinuousLinearMap.comp (modeScalar 1)))

theorem stageModeTransfer_pair (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    (u : Lp ℂ 2 (dm 1)) (v : Lp ℂ 2 (dm 3)) :
    ⟪stageModeTransfer c ha B u, v⟫_ℂ =
      ⟪stageTransfer c ha B (shellOne (modeScalar 1 u)), modeScalar 3 v⟫_ℂ := by
  change ⟪(modeScalar 3).adjoint (stageTransfer c ha B (shellOne (modeScalar 1 u))), v⟫_ℂ = _
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

private def spectatorChart (d n : ℕ) : Modes n × Modes d ≃ᵐ Modes (d + n) :=
  (MeasurableEquiv.prodComm : Modes n × Modes d ≃ᵐ Modes d × Modes n).trans (joinEquiv d n)

private theorem spectatorChart_preserving (d n : ℕ) :
    MeasurePreserving (spectatorChart d n) ((dm n).prod (dm d)) (dm (d + n)) := by
  have h : (spectatorChart d n : Modes n × Modes d → Modes (d + n)) =
      Function.uncurry (@join d n) ∘ Prod.swap := by
    funext p
    change joinEquiv d n p.swap = _
    rw [joinEquiv_apply]
    rfl
  rw [h]
  exact (join_preserving d n).comp (measurePreserving_swap (μ := dm n) (ν := dm d))

private instance (n : ℕ) : IsSeparable (dm n) := by
  unfold dm
  exact isSeparable_of_sigmaFinite _

def spectatorFibres (d n : ℕ) :
    Lp ℂ 2 (dm (d+n)) ≃ₗᵢ[ℂ] Lp (Lp ℂ 2 (dm d)) 2 (dm n) :=
  (trialLpReindex (spectatorChart d n) (spectatorChart_preserving d n)).trans
    (productFubini (dm n) (dm d))

/-- Retain each spectator momentum and spin and apply the same active
conversion to its one-mode section. -/
def stageSpectatorTransfer (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (n : ℕ) :
    Lp ℂ 2 (dm (1+n)) →L[ℂ] Lp ℂ 2 (dm (3+n)) :=
  (spectatorFibres 3 n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((stageModeTransfer c ha B).compLpL 2 (dm n)).comp
      (spectatorFibres 1 n).toContinuousLinearEquiv.toContinuousLinearMap)

theorem stageSpectatorTransfer_read (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (dm (1+n))) :
    ∀ᵐ x ∂dm n, spectatorFibres 3 n (stageSpectatorTransfer c ha B n u) x =
      stageModeTransfer c ha B (spectatorFibres 1 n u x) := by
  let w := spectatorFibres 1 n u
  have he : spectatorFibres 3 n (stageSpectatorTransfer c ha B n u) =
      (stageModeTransfer c ha B).compLpL 2 (dm n) w :=
    (spectatorFibres 3 n).apply_symm_apply _
  rw [he]
  exact (stageModeTransfer c ha B).coeFn_compLpL w

def boseCoefficient (n : ℕ) : ℝ :=
  Real.sqrt (((1+n).factorial : ℝ) / n.factorial) *
    Real.sqrt (((3+n).factorial : ℝ) / n.factorial) / Real.sqrt 6

/-- A single physical Fock raising row, from occupation 1+n to occupation
3+n. The adjoint of the outgoing Fock column performs the normalized
Bose screening. -/
def stageFockRow {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) (n : ℕ) : Op H :=
  boseCoefficient n • hardFockCollision F (stageSpectatorTransfer c ha B n)

theorem stageFockRow_count {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) (n : ℕ) :
    (F.number.P {((3+n : ℕ) : ℝ)}).comp (stageFockRow c F ha B n) = stageFockRow c F ha B n ∧
      (stageFockRow c F ha B n).comp (F.number.P {((1+n : ℕ) : ℝ)}) = stageFockRow c F ha B n := by
  obtain ⟨ho, hi⟩ := hardFockCollision_count F (stageSpectatorTransfer c ha B n)
  simp only [stageFockRow, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ho, hi, and_self]

theorem stageFockRow_adjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) (n : ℕ) :
    (stageFockRow c F ha B n).adjoint =
      boseCoefficient n • hardFockCollision F (stageSpectatorTransfer c ha B n).adjoint := by
  change (((boseCoefficient n : ℝ) : ℂ) • hardFockCollision F
    (stageSpectatorTransfer c ha B n)).adjoint =
      ((boseCoefficient n : ℝ) : ℂ) • hardFockCollision F (stageSpectatorTransfer c ha B n).adjoint
  rw [map_smulₛₗ, Complex.conj_ofReal, hardFockCollision_adjoint]

/-- Terms with incident count above the original B⁴ cap lie outside the
finite raising sum; the adjoint contains the reverse rows of that same sum. -/
def stageFockTransfer {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) : Op H :=
  ∑ n ∈ Finset.range ⌊B ^ 4⌋₊, stageFockRow c F ha B n

def stageFockHamiltonian {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) : Op H :=
  ((c.hbar * Real.pi / 2 : ℝ) : ℂ) •
    (Complex.I • (stageFockTransfer c F ha B - (stageFockTransfer c F ha B).adjoint))

theorem stageFockHamiltonian_selfAdjoint {H : Hilbert} (c : Constants) (F : Fock H c.hbar)
    {a : ℝ} (ha : 0 < a) (B : ℝ) : IsSelfAdjoint (stageFockHamiltonian c F ha B) := by
  rw [IsSelfAdjoint, stageFockHamiltonian, star_smul, star_smul, star_sub]
  change star ((c.hbar * Real.pi / 2 : ℝ) : ℂ) •
    (star Complex.I • ((stageFockTransfer c F ha B).adjoint -
      ((stageFockTransfer c F ha B).adjoint).adjoint)) = _
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    ContinuousLinearMap.adjoint_adjoint, neg_smul, ← smul_neg, neg_sub]

end QG.Scalar.Fields.ScalarConversion
