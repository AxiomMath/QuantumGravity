import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnSelfAdjoint
import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-! The Duhamel correction bounds on the normalized physical columns. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private fixedTotalCrossingMiddle_norm_le from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMeasuredMiddle
open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel

private theorem trialMixedRestColumnOperator_selfAdjoint (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) :
    IsSelfAdjoint ((trialMixedRestFibreKernel A c β hβ P).columnOperator
      (H := RestHilbert.E) angularPhase) := by
  apply BoundedFibreKernel.columnOperator_selfAdjoint
  intro x y
  change trialMixedRestAngularKernel A c β P x.1 y.1 x.2 y.2 =
    conj (trialMixedRestAngularKernel A c β P y.1 x.1 y.2 x.2)
  unfold trialMixedRestAngularKernel
  rw [map_mul, map_ofNat]
  congr 1
  exact symmetric_trialPrescribedBlock A c β 2 2 _ _ _ _
    ((total_boostedRestPair P P.property x.1).trans (total_boostedRestPair P P.property y.1).symm)

/-- Both signed angular dressings preserve the Hilbert–Schmidt norm of
the physical exit. -/
theorem norm_fixedTotalDressedPhysicalMixedColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) (s : ℝ) :
    ‖fixedTotalDressedPhysicalMixedColumn A c β hβ P s‖ =
      ‖fixedTotalPhysicalMixedColumnLp A c P‖ :=
  norm_exp_imag_selfAdjoint_apply _ (trialMixedRestColumnOperator_selfAdjoint A c β hβ P) _ _

/-- The isolated angular operator in the physical column difference uses
only the profile value at the full invariant mass. -/
theorem exists_norm_trialMixedRestColumnOperator_sub_le (A : CollisionData) (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
      (hγ : ContinuousOn γ (Ioi 0)) (P : futureCone),
      let t := c.G * invariantMass P ^ 2 / c.hbar
      ‖(trialMixedRestFibreKernel A c β hβ P).columnOperator (H := RestHilbert.E) angularPhase -
        (trialMixedRestFibreKernel A c γ hγ P).columnOperator angularPhase‖ ≤ C * (t * |β t - γ t|) := by
  obtain ⟨C, hC, hb⟩ := trialPairCorrection_pointwise A c
  refine ⟨2 * C * angularPhase.real univ, by positivity, ?_⟩
  intro β γ hβ hγ P t
  let K := trialMixedRestFibreKernel A c β hβ P
  let L := trialMixedRestFibreKernel A c γ hγ P
  let B := 2 * (C * (t * |β t - γ t|))
  have hB : 0 ≤ B := by
    have ht : 0 ≤ t := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
    exact mul_nonneg (by norm_num) (mul_nonneg hC (mul_nonneg ht (abs_nonneg _)))
  have hPoint (x y : AngularIndex) : ‖K.value x y - L.value x y‖ ≤ B := by
    change ‖trialMixedRestAngularKernel A c β P x.1 y.1 x.2 y.2 -
      trialMixedRestAngularKernel A c γ P x.1 y.1 x.2 y.2‖ ≤ B
    have hh := congrFun (congrFun (congrFun (congrFun
      (trialPrescribedBlock_sub A c β γ 2 2) (boostedRestPair P y.1)) (boostedRestPair P x.1))
      (![sc, Sum.inl y.2] : Spins 2)) (![sc, Sum.inl x.2] : Spins 2)
    change _ - _ = trialPairCorrection A c (β-γ) (boostedRestPair P y.1)
      (boostedRestPair P x.1) ![sc, Sum.inl y.2] ![sc, Sum.inl x.2] at hh
    simp only [trialMixedRestAngularKernel, ← mul_sub, hh, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hb (β-γ) P P.property y.1 x.1 _ _) (by norm_num)
  refine (BoundedFibreKernel.norm_columnOperator_sub_le angularPhase K L).trans ?_
  calc
    _ ≤ Real.sqrt (∫ _ : AngularIndex × AngularIndex, B ^ 2 ∂angularPhase.prod angularPhase) := by
      apply Real.sqrt_le_sqrt
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (hPoint z.2 z.1) 2)
    _ = (2 * C * angularPhase.real univ) * (t * |β t - γ t|) := by
      have hm : (angularPhase.prod angularPhase) univ = angularPhase univ * angularPhase univ :=
        by rw [← univ_prod_univ, Measure.prod_prod]
      rw [integral_const, Measure.real, hm, ENNReal.toReal_mul, smul_eq_mul]
      rw [show (angularPhase univ).toReal * (angularPhase univ).toReal * B^2 =
        ((angularPhase univ).toReal * B)^2 by ring,
        Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg hB)]
      dsimp only [B, Measure.real]
      ring

/-- The endpoint variation is linear in elapsed time and in the change of
the angular generator at that total. -/
theorem norm_fixedTotalDressedPhysicalMixedColumn_sub_le (A : CollisionData) (c : Constants)
    (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (hγ : ContinuousOn γ (Ioi 0))
    (P : futureCone) (s : ℝ) :
    let K := (trialMixedRestFibreKernel A c β hβ P).columnOperator (H := RestHilbert.E) angularPhase
    let L := (trialMixedRestFibreKernel A c γ hγ P).columnOperator (H := RestHilbert.E) angularPhase
    ‖fixedTotalDressedPhysicalMixedColumn A c β hβ P s -
      fixedTotalDressedPhysicalMixedColumn A c γ hγ P s‖ ≤
      |s| * ‖K-L‖ * ‖fixedTotalPhysicalMixedColumnLp A c P‖ := by
  intro K L
  let V (M : ExitColumn →L[ℂ] ExitColumn) := exp (s • (Complex.I • M))
  let f := fixedTotalPhysicalMixedColumnLp A c P
  change ‖(V K - V L) f‖ ≤ _
  exact ((V K - V L).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (norm_exp_imag_selfAdjoint_sub_le K L (trialMixedRestColumnOperator_selfAdjoint A c β hβ P)
      (trialMixedRestColumnOperator_selfAdjoint A c γ hγ P) s) (norm_nonneg _))

/-- The physical two-crossing term is bounded by two copies of the
unweighted exit norm. The estimate uses the full unitary middle evolution. -/
theorem norm_fixedTotalPhysicalMixedDuhamel_le (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    ‖fixedTotalPhysicalMixedDuhamel A c β hβ P G hω hM hωB‖ ≤
      M * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 * mixedDuhamelMeasure.real univ := by
  let B := ‖fixedTotalPhysicalMixedColumnLp A c P‖
  have h := norm_mixedRestDuhamelKernel_le
    (fixedTotalCrossingMiddle P P.property G)
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1))
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1)
    hω hM (C := 1) (B := B) (D := B) zero_le_one (norm_nonneg _) hωB fun s _ =>
      ⟨fixedTotalCrossingMiddle_norm_le P P.property G s,
        (norm_fixedTotalDressedPhysicalMixedColumn A c β hβ P _).le,
        (norm_fixedTotalDressedPhysicalMixedColumn A c β hβ P _).le⟩
  exact h.trans_eq (by dsimp only [B]; ring)

private theorem mixedDuhamelTimes_compact : IsCompact mixedDuhamelTimes := by
  have hclosed : IsClosed mixedDuhamelTimes :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact ((Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset
    hclosed ?_
  intro s hs
  exact ⟨⟨hs.1, hs.2.1.trans hs.2.2⟩, ⟨hs.1.trans hs.2.1, hs.2.2⟩⟩

private theorem integrable_fixedTotalPhysicalMixedDuhamel_integrand (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    Integrable (fun s : ℝ × ℝ => crossingKernelLp (fixedTotalCrossingMiddle P P.property G s)
      (fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1))
      (fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1) hω hM hωB) mixedDuhamelMeasure := by
  have h := continuous_crossingKernelLp_of_strong
    (fun v => ((fixedTotalRestGroup P P.property G).continuous v).comp (continuous_snd.sub continuous_fst))
    (fixedTotalCrossingMiddle_norm_le P P.property G)
    ((continuous_fixedTotalDressedPhysicalMixedColumn_time A c β hβ P).comp (continuous_snd.sub (continuous_const (y := (1 : ℝ)))))
    ((continuous_fixedTotalDressedPhysicalMixedColumn_time A c β hβ P).comp continuous_fst) hω hM hωB
  exact h.continuousOn.integrableOn_compact mixedDuhamelTimes_compact

/-- Changing the trial profile affects the two angular endpoints at its
value on the total, and affects the intervening full group on all submasses. -/
theorem norm_fixedTotalPhysicalMixedDuhamel_sub_le (A : CollisionData) (c : Constants)
    (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (hγ : ContinuousOn γ (Ioi 0))
    (P : futureCone) (G G' : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M)
    (hG : ∀ s ∈ mixedDuhamelTimes,
      ‖fixedTotalCrossingMiddle P P.property G s - fixedTotalCrossingMiddle P P.property G' s‖ ≤ ε) :
    let K := (trialMixedRestFibreKernel A c β hβ P).columnOperator (H := RestHilbert.E) angularPhase
    let L := (trialMixedRestFibreKernel A c γ hγ P).columnOperator (H := RestHilbert.E) angularPhase
    ‖fixedTotalPhysicalMixedDuhamel A c β hβ P G hω hM hωB -
      fixedTotalPhysicalMixedDuhamel A c γ hγ P G' hω hM hωB‖ ≤
      M * (ε + 2 * ‖K-L‖) * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 * mixedDuhamelMeasure.real univ := by
  intro K L
  let B := ‖fixedTotalPhysicalMixedColumnLp A c P‖
  let V := ‖K-L‖ * B
  have hV : 0 ≤ V := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDiff (u : ℝ) (hu : |u| ≤ 1) :
      ‖fixedTotalDressedPhysicalMixedColumn A c β hβ P u -
        fixedTotalDressedPhysicalMixedColumn A c γ hγ P u‖ ≤ V :=
    (norm_fixedTotalDressedPhysicalMixedColumn_sub_le A c β γ hβ hγ P u).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by rw [one_mul]))
  unfold fixedTotalPhysicalMixedDuhamel
  refine (norm_mixedRestDuhamelKernel_sub_le _ _ _ _ _ _ hω
    (C := 1) (B := B) (D := B) (F := V) (G := V)
    hM zero_le_one (norm_nonneg _) (norm_nonneg _) hε hV hV hωB
    (integrable_fixedTotalPhysicalMixedDuhamel_integrand A c β hβ P G hω hM hωB)
    (integrable_fixedTotalPhysicalMixedDuhamel_integrand A c γ hγ P G' hω hM hωB) ?_).trans_eq ?_
  · intro s hs
    exact ⟨hG s hs, fixedTotalCrossingMiddle_norm_le P P.property G' s,
      (norm_fixedTotalDressedPhysicalMixedColumn A c β hβ P _).le,
      (norm_fixedTotalDressedPhysicalMixedColumn A c γ hγ P _).le,
      (norm_fixedTotalDressedPhysicalMixedColumn A c β hβ P _).le,
      hDiff _ (abs_le.mpr ⟨by linarith [hs.1.trans hs.2.1], by linarith [hs.2.2]⟩),
      hDiff _ (abs_le.mpr ⟨by linarith [hs.1], hs.2.1.trans hs.2.2⟩)⟩
  · dsimp only [V, B]
    ring

end QG.Scalar.Scattering
