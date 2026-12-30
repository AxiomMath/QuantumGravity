import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionFibres
import QG.Scalar.Integration.Splitting.RegisteredScalarMotion

/-! Active source and target cuts for the installed TT-pair and scalar-triple conversions. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSpeciesConversion
open ScalarConversion (annulus annulusLower annulusUpper annulusWidth lowLower lowUpper lowBand
  stageBand stageWeight stageLabels stageDyad stageTransfer stageSource_ae
  stageModeTransfer modeScalar shellOne scalarSpin)
open private lowUpper_le from QG.Scalar.Fields.Occupation.ScalarConversion
open private incident_read modeScalar_adjoint_read from QG.Scalar.Integration.Splitting.RegisteredScalarMotion
open private pairSourceRegion_measurable pairTargetRegion_measurable from QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion
open private conversion_fock_intertwines conversion_fibre_intertwines from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionFibres

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private abbrev ModeLp (n : ℕ) := Lp ℂ 2 (dm n)

private def conversionLowModes (c : Constants) (T : ℝ) (n : ℕ) : Set (Modes n) :=
  {p | ∀ i, frequency c (p.1 i) ≤ T}

private theorem conversionLowModes_measurable (c : Constants) (T : ℝ) (n : ℕ) :
    MeasurableSet (conversionLowModes c T n) := by
  rw [show conversionLowModes c T n = ⋂ i : Fin n, {p : Modes n | frequency c (p.1 i) ≤ T} from
    Set.ofPred_forall (fun (i : Fin n) (p : Modes n) => frequency c (p.1 i) ≤ T)]
  refine MeasurableSet.iInter (fun i => measurableSet_le ?_ measurable_const)
  exact measurable_const.mul (((measurable_pi_apply i).comp measurable_fst).norm)

private theorem conversion_stageBand_low {c : Constants} {a T B : ℝ} (ha : 0 < a)
    (hT : c.length * (6*a) ≤ T) {j : ℕ} {p : Space3} (hp : p ∈ stageBand c a B j) :
    frequency c p ≤ T :=
  (mul_le_mul_of_nonneg_left (hp.1.2.le.trans ((lowUpper_le ha j).trans (by linarith)))
    (Real.sqrt_nonneg _)).trans hT

private theorem conversion_annulus_low {c : Constants} {a T : ℝ} (ha : 0 < a)
    (hT : c.length * (6*a) ≤ T) {j : ℕ} {p : Space3} (hp : p ∈ annulus a j) :
    frequency c p ≤ T := by
  have hLow : 0 ≤ lowLower a j := by unfold lowLower; positivity
  have hPow : (2 : ℝ)⁻¹ ^ (j+4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hExp : Real.exp (-(2 : ℝ) ^ (j+1)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hWidth : annulusWidth a j ≤ a := by
    unfold annulusWidth
    exact (mul_le_of_le_one_right (by positivity) hExp).trans (mul_le_of_le_one_right ha.le hPow)
  have hBound : ‖p‖ ≤ 6*a := by
    have h := hp.2.le
    change ‖p‖ ≤ 5*a - lowLower a j + annulusWidth a j at h
    linarith
  exact (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)).trans hT

private theorem conversion_mode_cuts {n : ℕ} {R S : Set (Modes n)} (hR : MeasurableSet R)
    (hS : MeasurableSet S) (hSub : R ⊆ S) (u : ModeLp n) :
    hardModeCut hR (hardModeCut hS u) = hardModeCut hR u ∧
      hardModeCut hS (hardModeCut hR u) = hardModeCut hR u := by
  constructor
  · apply Lp.ext
    filter_upwards [hardModeCut_ae hR (hardModeCut hS u), hardModeCut_ae hR u, hardModeCut_ae hS u]
      with p h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp, indicator_of_mem hp, h₃, indicator_of_mem (hSub hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  · apply Lp.ext
    filter_upwards [hardModeCut_ae hS (hardModeCut hR u), hardModeCut_ae hR u] with p h₁ h₂
    rw [h₁]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, h₂, indicator_of_notMem (fun h => hp (hSub h))]

private theorem conversion_pair_active_cut (D : ℕ → ModeLp 1 →L[ℂ] ModeLp 2)
    {c : Constants} {a T : ℝ} (ha : 0 < a) (hT : c.length * (6*a) ≤ T) (B : ℝ) :
    (∀ u, stagePairTransfer D c a B (hardModeCut (conversionLowModes_measurable c T 1) u) =
      stagePairTransfer D c a B u) ∧
    (∀ u, hardModeCut (conversionLowModes_measurable c T 2) (stagePairTransfer D c a B u) =
      stagePairTransfer D c a B u) := by
  have hS (j : ℕ) : pairSourceRegion c a B j ⊆ conversionLowModes c T 1 := by
    intro p hp i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact conversion_stageBand_low ha hT hp.2
  have hR (j : ℕ) : pairTargetRegion c a B j ⊆ conversionLowModes c T 2 :=
    fun _ hp i => conversion_annulus_low ha hT (hp i).2.1
  constructor
  · intro u
    simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hCut := (conversion_mode_cuts (pairSourceRegion_measurable c a B j)
      (conversionLowModes_measurable c T 1) (hS j) u).1
    simp only [pairDyad, ContinuousLinearMap.comp_apply, pairSourceCut, hCut]
  · intro u
    simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact congrArg ((stageWeight B j) • ·) ((conversion_mode_cuts (pairTargetRegion_measurable c a B j)
      (conversionLowModes_measurable c T 2) (hR j) (D j (pairSourceCut c a B j u))).2)

private theorem conversion_scalar_source {c : Constants} {a T : ℝ}
    (ha : 0 < a) (hT : c.length * (6*a) ≤ T) (B : ℝ) (j : ℕ) (u : ModeLp 1) :
    stageDyad c ha B j (shellOne (modeScalar 1 (hardModeCut (conversionLowModes_measurable c T 1) u))) =
      stageDyad c ha B j (shellOne (modeScalar 1 u)) := by
  let u' := hardModeCut (conversionLowModes_measurable c T 1) u
  let η := shellOne (modeScalar 1 u)
  let η' := shellOne (modeScalar 1 u')
  have hU := (Measure.ae_ae_of_ae_prod (hardModeCut_ae (conversionLowModes_measurable c T 1) u)).mono
    (fun k hk => ae_count_iff.mp hk (scalarSpin 1))
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have hU' := ((volume_preserving_funUnique (Fin 1) Space3).symm e).quasiMeasurePreserving.ae hU
  have hSrc : ScalarConversion.stageSource c a B j η' = ScalarConversion.stageSource c a B j η := by
    apply Lp.ext
    filter_upwards [stageSource_ae c a B j η', stageSource_ae c a B j η, incident_read u',
      incident_read u, hU'] with p hp hp' hη' hη hCut
    rw [hp, hp']
    by_cases hb : p ∈ stageBand c a B j
    · have hlow : ((fun _ => p), scalarSpin 1) ∈ conversionLowModes c T 1 :=
        fun _ => conversion_stageBand_low ha hT hb
      change u' ((fun _ => p), scalarSpin 1) =
        (conversionLowModes c T 1).indicator u ((fun _ => p), scalarSpin 1) at hCut
      rw [indicator_of_mem hlow] at hCut
      rw [indicator_of_mem hb, indicator_of_mem hb, hη', hη, hCut]
    · rw [indicator_of_notMem hb, indicator_of_notMem hb]
  change stageDyad c ha B j η' = stageDyad c ha B j η
  unfold stageDyad
  exact congrArg ((ScalarConversion.isometry ha j).toContinuousLinearMap)
    (Subtype.ext hSrc)

private theorem conversion_scalar_target {c : Constants} {a T : ℝ}
    (ha : 0 < a) (hT : c.length * (6*a) ≤ T) (B : ℝ) (u : ModeLp 1) :
    hardModeCut (conversionLowModes_measurable c T 3) (stageModeTransfer c ha B u) =
      stageModeTransfer c ha B u := by
  let η := shellOne (modeScalar 1 u)
  let ξ := stageTransfer c ha B η
  have hξ : ∀ᵐ k : Shell 3 ∂volume, ξ k ≠ 0 → ∀ i, frequency c (k i) ≤ T := by
    have hξsum : ξ = ∑ j ∈ stageLabels B, (stageWeight B j) • stageDyad c ha B j η := by
      simp only [ξ, stageTransfer, _root_.sum_apply, _root_.smul_apply]
    have hSum := Lp.coeFn_fun_finsetSum (stageLabels B) (fun j => stageWeight B j • stageDyad c ha B j η)
    have hTerms := ae_all_iff.mpr fun j => Lp.coeFn_smul (stageWeight B j) (stageDyad c ha B j η)
    have hSup := ae_all_iff.mpr fun j => ScalarConversion.stageDyad_support c ha B j η
    rw [← hξsum] at hSum
    filter_upwards [hSum,hTerms,hSup] with k hsum hterms hsup hk i
    by_contra hno
    apply hk
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hzero : stageDyad c ha B j η k = 0 := by
      by_contra hn
      exact hno (conversion_annulus_low ha hT ((hsup j hn).2 i).1)
    rw [hterms j, Pi.smul_apply, hzero, smul_zero]
  apply Lp.ext
  have hg := modeScalar_adjoint_read 3 ξ
  have hAll := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins 3)))).ae (hg.and hξ)
  filter_upwards [hardModeCut_ae (conversionLowModes_measurable c T 3) (stageModeTransfer c ha B u), hAll]
    with p hp hq
  rw [hp]
  by_cases hpR : p ∈ conversionLowModes c T 3
  · rw [indicator_of_mem hpR]
  · rw [indicator_of_notMem hpR]
    have hz : ξ p.1 = 0 := by by_contra hn; exact hpR (hq.2 hn)
    change 0 = (modeScalar 3).adjoint ξ p
    rw [hq.1 p.2, hz]
    split_ifs <;> rfl

private theorem conversion_scalar_active_cut {c : Constants} {a T : ℝ}
    (ha : 0 < a) (hT : c.length * (6*a) ≤ T) (B : ℝ) :
    (∀ u, stageModeTransfer c ha B (hardModeCut (conversionLowModes_measurable c T 1) u) =
      stageModeTransfer c ha B u) ∧
    (∀ u, hardModeCut (conversionLowModes_measurable c T 3) (stageModeTransfer c ha B u) =
      stageModeTransfer c ha B u) := by
  refine ⟨?_, conversion_scalar_target ha hT B⟩
  intro u
  simp only [stageModeTransfer, ContinuousLinearMap.comp_apply, stageTransfer, _root_.sum_apply, _root_.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun w : ScalarConversion.ThreeScalarL2 => stageWeight B j • w)
    (conversion_scalar_source ha hT B j u)

/-- Removing all active legs below the threshold leaves an exterior
observable unchanged, including when the spectator tuple contains more low legs. -/
def SharpConversionIgnores {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) (c : Constants) (T : ℝ) : Prop :=
  ∀ {d n : ℕ} (p : Modes d) (x : Modes n), (∀ i, frequency c (p.1 i) ≤ T) →
    A.value (join p x).1 (join p x).2 = A.value x.1 x.2

/-- The actual TT pair and scalar triple transfers and their adjoints
preserve exterior events, with every spectator kept in the original fibre. -/
theorem sharp_conversion_stage_commutes {Y : Type} [MeasurableSpace Y]
    (D : ℕ → ModeLp 1 →L[ℂ] ModeLp 2) {c : Constants} {a T : ℝ}
    (ha : 0 < a) (hT : c.length * (6*a) ≤ T) (B : ℝ) (A : SpinShellObservable Y)
    (hA : SharpConversionIgnores A c T) {F : Set Y} (hF : MeasurableSet F) :
    Commute ((A.spectral completedSectors).P F)
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B) := by
  let P := (A.spectral completedSectors).P F
  let G := completedSectors.fock c.hbar
  obtain ⟨hPI,hPO⟩ := conversion_pair_active_cut D ha hT B
  obtain ⟨hSI,hSO⟩ := conversion_scalar_active_cut ha hT B
  have hProw (n : ℕ) : Commute P (pairFockRow D c G a B n) := by
    unfold pairFockRow
    refine (conversion_fock_intertwines A hF c.hbar _ ?_).smul_right _
    exact conversion_fibre_intertwines A hF (conversionLowModes_measurable c T 1)
      (conversionLowModes_measurable c T 2) (fun p hp x => hA p x hp) (fun p hp x => hA p x hp)
      _ hPI hPO _ (pairSpectatorTransfer_read D c a B n)
  have hSrow (n : ℕ) : Commute P (ScalarConversion.stageFockRow c G ha B n) := by
    unfold ScalarConversion.stageFockRow
    refine (conversion_fock_intertwines A hF c.hbar _ ?_).smul_right _
    exact conversion_fibre_intertwines A hF (conversionLowModes_measurable c T 1)
      (conversionLowModes_measurable c T 3) (fun p hp x => hA p x hp) (fun p hp x => hA p x hp)
      _ hSI hSO _ (ScalarConversion.stageSpectatorTransfer_read c ha B n)
  have hPsum : Commute P (pairFockTransfer D c G a B) :=
    Commute.sum_right _ _ P fun n _ => hProw n
  have hSsum : Commute P (ScalarConversion.stageFockTransfer c G ha B) :=
    Commute.sum_right _ _ P fun n _ => hSrow n
  have hStage : Commute P (stageFockTransfer D c G ha B) := hPsum.add_right hSsum
  have hPself : star P = P := ((A.spectral completedSectors).symm F hF).star_eq
  have hAdj : Commute P (stageFockTransfer D c G ha B).adjoint := by
    have hs := congrArg star hStage.eq
    rw [star_mul, star_mul, hPself] at hs
    exact hs.symm
  exact (((hStage.sub_right hAdj).smul_right Complex.I).smul_right _)

end QG.Scalar.Dynamics.Radiation
