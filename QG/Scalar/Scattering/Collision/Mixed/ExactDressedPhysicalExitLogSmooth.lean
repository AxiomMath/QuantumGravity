import QG.Scalar.Scattering.Collision.Mixed.TrialAngularHigherLogJets

/-! Joint finite-order smoothness of the exact signed dressed column. -/

noncomputable section
open MeasureTheory Set NormedSpace Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private markedExitMass continuous_markedExitMass from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal

private local instance : IsBoundedSMul ℝ (ExitColumn →L[ℂ] ExitColumn) :=
  IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le

private def exitOperatorRestrictScalars {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  (show (E →L[ℂ] E) →ₗ[ℝ] (E →L[ℝ] E) from
    { toFun := fun U => U.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun U => by
    rw [one_mul]
    exact (ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) U).le

private theorem contDiff_exitOperatorRestrictScalars {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (m : ℕ) :
    ContDiff ℝ m (exitOperatorRestrictScalars (E := E)) := by
  let f : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) := exitOperatorRestrictScalars
  have hf : ContDiff ℝ m f := f.contDiff
  exact hf

/-- The bounded angular exponential occurring at the physical signed endpoint. -/
def signedPhysicalAngularDressing (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (x s : ℝ) : ExitColumn →L[ℂ] ExitColumn :=
  exp (s • (Complex.I •
    (trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)).columnOperator angularPhase))

private theorem contDiff_exp_exitOperator (m : ℕ) :
    ContDiff ℝ m (exp : (ExitColumn →L[ℂ] ExitColumn) → ExitColumn →L[ℂ] ExitColumn) :=
  (show AnalyticOnNhd ℝ (exp : (ExitColumn →L[ℂ] ExitColumn) → ExitColumn →L[ℂ] ExitColumn)
    univ from fun z _ => exp_analytic z).contDiff

private theorem isOpen_dressedExitLogChart (c : Constants) (a : ℝ) :
    IsOpen {x | Real.exp x < a ∧ markedExitMass c x < 1} :=
  (isOpen_lt Real.continuous_exp continuous_const).inter
    (isOpen_lt (continuous_markedExitMass c) continuous_const)

set_option maxHeartbeats 2200000 in
/-- The weighted bare jets and the signed physical endpoint share a common
finite-order reserve. Smoothness of the dressed endpoint is joint in log
mass and signed time on the small positive rest chart. -/
theorem exists_exact_dressedPhysicalExit_contDiff (A₀ : CollisionData) (m : ℕ)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants), OrderedChargeEquation c A →
        ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)),
          ContDiff ℝ m (fun y => β (Real.exp y)) →
        ∃ a ∈ Ioc (0 : ℝ) 1, ∀ (α : ℝ) (hα : 0 ≤ α) (hA : A.Rs ≤ 1/2),
          ∃ hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2),
          let S := {x | Real.exp x < a ∧ markedExitMass c x < 1}
          let J := weightedPhysicalExitLogJet A c α hA hR
          let U := signedPhysicalAngularDressing A c β hβ
          (∀ k ≤ m, ∀ x ∈ S, HasDerivAt (J k) (J (k+1) x) x) ∧
          (∀ x ∈ S, ∀ s, (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
            fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s) ∧
          ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2) (Prod.fst ⁻¹' S) ∧
          ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) ∧
          ContDiffOn ℝ m (fun p : ℝ × ℝ =>
            fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c p.1) p.2)
            (Prod.fst ⁻¹' S) := by
  obtain ⟨R,hRa,hRp,hRc,hBare⟩ := exists_weightedPhysicalExitLogJets A₀ m cap hcap
  refine ⟨R,hRa,hRp,hRc,?_⟩
  intro A hχ hR c hCharge β hβ hβLog
  obtain ⟨a,ha,K,hZero,_,_,hK⟩ := exists_trialAngularOperatorLogJets A c hCharge β hβ m hβLog
  refine ⟨a,ha,?_⟩
  intro α hα hA
  obtain ⟨hCut,hJet,hDecode,hColumn⟩ := hBare A hχ hR c α hα hA
  refine ⟨hCut,?_⟩
  intro S J U
  have hEq (x : ℝ) (hx : x ∈ S) (s : ℝ) :
      (fixedTotalWeightDecode α hα).compLp (U x s (J 0 x)) =
        fixedTotalDressedPhysicalMixedColumn A c β hβ (physicalRestLogCentre c x) s :=
    fixedTotalDressedPhysicalMixedColumn_decode A c β hβ (physicalRestLogCentre c x) s hα (J 0 x)
      (hDecode x hx.2)
  have hK' : ContDiffOn ℝ m (fun p : ℝ × ℝ => (K 0 p.1).columnOperator (H := RestHilbert.E)
      angularPhase) (Prod.fst ⁻¹' S) :=
    hK.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  let I := ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ (ExitColumn →L[ℂ] ExitColumn)).restrictScalars ℝ
  have hI := I.contDiff.contDiffOn.comp hK' (mapsTo_univ _ _)
  have hU : ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2) (Prod.fst ⁻¹' S) := by
    have ht : ContDiffOn ℝ m (fun p : ℝ × ℝ => p.2) (Prod.fst ⁻¹' S) := contDiff_snd.contDiffOn
    have h := (contDiff_exp_exitOperator m).comp_contDiffOn (ht.smul hI)
    refine h.congr ?_
    intro p _
    change U p.1 p.2 = exp (p.2 • I ((K 0 p.1).columnOperator angularPhase))
    rw [hZero]
    rfl
  have hc : ContDiffOn ℝ m (fun p : ℝ × ℝ => J 0 p.1) (Prod.fst ⁻¹' S) :=
    hColumn.comp contDiff_fst.contDiffOn (fun _ hp => hp.2)
  let Res : (ExitColumn →L[ℂ] ExitColumn) →L[ℝ] (ExitColumn →L[ℝ] ExitColumn) :=
    exitOperatorRestrictScalars
  have hRes : ContDiff ℝ m Res := contDiff_exitOperatorRestrictScalars m
  have hReal : ContDiffOn ℝ m (fun p : ℝ × ℝ => Res (U p.1 p.2)) (Prod.fst ⁻¹' S) :=
    hRes.comp_contDiffOn hU
  have hWeighted : ContDiffOn ℝ m (fun p : ℝ × ℝ => U p.1 p.2 (J 0 p.1)) (Prod.fst ⁻¹' S) :=
    hReal.clm_apply hc
  let D := ((fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα).compLpL
    2 angularPhase).restrictScalars ℝ
  exact ⟨fun k hk x hx => hJet k hk x hx.2, hEq, hU, hWeighted,
    (D.contDiff.comp_contDiffOn hWeighted).congr fun p hp => (hEq p.1 hp p.2).symm⟩

end QG.Scalar.Scattering
