import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityRegularCopies

/-! Measure-preserving actions on the full velocity-extended rest cut. -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame QG.Scalar.Binding

open private velocityCut_rotation velocityCut_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityRegularCopies
open private tripleMatrixRotation_mul tripleMatrixRotation_one tripleMatrixRotation_coord
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private measurable_sectionLp from QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns

set_option maxHeartbeats 1100000

variable {X H K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Apply a semilinear isometry to (L^2) coefficients. -/
def annularMapLp (μ : Measure X) {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (L : H →ₛₗᵢ[σ] K) : Lp H 2 μ →ₛₗᵢ[σ] Lp K 2 μ where
  toLinearMap := L.toContinuousLinearMap.compLpₗ 2 μ
  norm_map' f := by
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    exact (L.toContinuousLinearMap.coeFn_compLp' f).mono fun x hx =>
      (congrArg norm hx).trans (L.norm_map (f x))

theorem ae_annularMapLp (μ : Measure X) {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (L : H →ₛₗᵢ[σ] K) (f : Lp H 2 μ) :
    ⇑(annularMapLp μ L f) =ᵐ[μ] fun x => L (f x) :=
  L.toContinuousLinearMap.coeFn_compLp' f

private def velocityRotateMap (b : Bool) (h : VacancySO3) (U : H ≃ₗᵢ[ℂ] H) :
    RestVelocityCut b H →ₗᵢ[ℂ] RestVelocityCut b H :=
  (annularMapLp (restVelocityCutMeasure b) U.toLinearIsometry).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (velocityCut_rotation b (tripleMatrixRotation h⁻¹).val))

private theorem ae_velocityRotateMap (b : Bool) (h : VacancySO3) (U : H ≃ₗᵢ[ℂ] H)
    (f : RestVelocityCut b H) :
    ⇑(velocityRotateMap b h U f) =ᵐ[restVelocityCutMeasure b]
      fun u => U (f ((tripleMatrixRotation h⁻¹).val u)) := by
  let hP := velocityCut_rotation b (tripleMatrixRotation h⁻¹).val
  filter_upwards [ae_annularMapLp (restVelocityCutMeasure b) U.toLinearIsometry
      (Lp.compMeasurePreserving _ hP f), Lp.coeFn_compMeasurePreserving f hP] with u h₁ h₂
  rw [show (velocityRotateMap b h U f) u = _ from h₁, h₂]
  rfl

/-- The rest rotation of both arguments is onto on the selected velocity cut. -/
def restVelocityRotation (b : Bool) (h : VacancySO3) (U : H ≃ₗᵢ[ℂ] H) :
    RestVelocityCut b H ≃ₗᵢ[ℂ] RestVelocityCut b H := by
  apply LinearIsometryEquiv.ofSurjective (velocityRotateMap b h U)
  intro f
  let g := velocityRotateMap b h⁻¹ U.symm f
  refine ⟨g, ?_⟩
  apply Lp.ext
  let hP := velocityCut_rotation b (tripleMatrixRotation h⁻¹).val
  filter_upwards [ae_velocityRotateMap b h U g,
      hP.quasiMeasurePreserving.ae (ae_velocityRotateMap b h⁻¹ U.symm f)] with u h₁ h₂
  rw [h₁, show g ((tripleMatrixRotation h⁻¹).val u) = _ from h₂, U.apply_symm_apply, inv_inv,
    ← LinearIsometryEquiv.trans_apply, ← tripleMatrixRotation_mul, mul_inv_cancel]
  rw [tripleMatrixRotation_one]
  rfl

theorem ae_restVelocityRotation (b : Bool) (h : VacancySO3) (U : H ≃ₗᵢ[ℂ] H)
    (f : RestVelocityCut b H) :
    ⇑(restVelocityRotation b h U f) =ᵐ[restVelocityCutMeasure b]
      fun u => U (f ((tripleMatrixRotation h⁻¹).val u)) := ae_velocityRotateMap b h U f

theorem restVelocityRotation_mul (b : Bool) (U : VacancySO3 → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ h k x, U (h * k) x = U h (U k x))
    (h k : VacancySO3) (f : RestVelocityCut b H) :
    restVelocityRotation b (h*k) (U (h*k)) f =
      restVelocityRotation b h (U h) (restVelocityRotation b k (U k) f) := by
  apply Lp.ext
  let hP := velocityCut_rotation b (tripleMatrixRotation h⁻¹).val
  filter_upwards [ae_restVelocityRotation b (h*k) (U (h*k)) f,
    ae_restVelocityRotation b h (U h) (restVelocityRotation b k (U k) f),
    hP.quasiMeasurePreserving.ae (ae_restVelocityRotation b k (U k) f)] with u h₁ h₂ h₃
  rw [h₁, h₂, show restVelocityRotation b k (U k) f ((tripleMatrixRotation h⁻¹).val u) = _ from h₃,
    mul_inv_rev, tripleMatrixRotation_mul, LinearIsometryEquiv.trans_apply, hmul]

private def velocityMateMap (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H) :
    RestVelocityCut b H →ₛₗᵢ[starRingEnd ℂ] RestVelocityCut b H :=
  (annularMapLp (restVelocityCutMeasure b) C.toLinearIsometry).comp
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (velocityCut_neg b))

private theorem ae_velocityMateMap (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H) (f : RestVelocityCut b H) :
    ⇑(velocityMateMap b C f) =ᵐ[restVelocityCutMeasure b] fun u => C (f (-u)) := by
  filter_upwards [ae_annularMapLp (restVelocityCutMeasure b) C.toLinearIsometry
    (Lp.compMeasurePreserving Neg.neg (velocityCut_neg b) f),
    Lp.coeFn_compMeasurePreserving f (velocityCut_neg b)] with u h₁ h₂
  exact h₁.trans (congrArg C h₂)

private theorem velocityMateMap_involutive (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : Involutive C) : Involutive (velocityMateMap b C) := by
  intro f
  apply Lp.ext
  filter_upwards [ae_velocityMateMap b C (velocityMateMap b C f),
    (velocityCut_neg b).quasiMeasurePreserving.ae (ae_velocityMateMap b C f)] with u h₁ h₂
  rw [h₁, show velocityMateMap b C f (-u) = C (f (-(-u))) from h₂, neg_neg, hC]

/-- Momentum negation on the velocity cut accompanies the coefficient antiunitary. -/
def restVelocityMate (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H) (hC : Involutive C) :
    RestVelocityCut b H ≃ₗᵢ⋆[ℂ] RestVelocityCut b H :=
  LinearIsometryEquiv.ofSurjective (velocityMateMap b C) (velocityMateMap_involutive b C hC).surjective

theorem ae_restVelocityMate (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H) (hC : Involutive C) (f : RestVelocityCut b H) :
    ⇑(restVelocityMate b C hC f) =ᵐ[restVelocityCutMeasure b] fun u => C (f (-u)) :=
  ae_velocityMateMap b C f

theorem restVelocityMate_involutive (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : Involutive C) : Involutive (restVelocityMate b C hC) :=
  velocityMateMap_involutive b C hC

theorem restVelocityMate_commutes (b : Bool) (h : VacancySO3) (U : H ≃ₗᵢ[ℂ] H)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C) (hC : Function.Commute C U) :
    Function.Commute (restVelocityMate b C hCC) (restVelocityRotation b h U) := by
  intro f
  apply Lp.ext
  let R := (tripleMatrixRotation h⁻¹).val
  filter_upwards [ae_restVelocityMate b C hCC (restVelocityRotation b h U f),
    ae_restVelocityRotation b h U (restVelocityMate b C hCC f),
    (velocityCut_neg b).quasiMeasurePreserving.ae (ae_restVelocityRotation b h U f),
    (velocityCut_rotation b R).quasiMeasurePreserving.ae (ae_restVelocityMate b C hCC f)] with u h₁ h₂ h₃ h₄
  rw [h₁, h₂, show restVelocityRotation b h U f (-u) = U (f (R (-u))) from h₃,
    show restVelocityMate b C hCC f (R u) = C (f (-R u)) from h₄, map_neg]
  exact hC (f (-R u))

instance restVelocityCutSigmaFinite (b : Bool) : SigmaFinite (restVelocityCutMeasure b) := by
  unfold restVelocityCutMeasure velocityMeasure
  infer_instance

instance restVelocityCutMeasurable (b : Bool) : MeasurableSpace (RestVelocityCut b H) := borel _

instance restVelocityCutBorel (b : Bool) : BorelSpace (RestVelocityCut b H) := ⟨rfl⟩

instance restVelocityCutSecondCountable [SecondCountableTopology H] (b : Bool) :
    SecondCountableTopology (RestVelocityCut b H) := by
  let : IsSeparable (restVelocityCutMeasure b) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

private theorem measurable_inverseVelocityRotation :
    Measurable (fun z : VacancySO3 × Space3 => (tripleMatrixRotation z.1⁻¹).val z.2) := by
  refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (Measurable.of_eval fun i => ?_)
  change Measurable (fun z : VacancySO3 × Space3 => (tripleMatrixRotation z.1⁻¹).val z.2 i)
  simp only [tripleMatrixRotation_coord]
  apply Finset.measurable_sum
  intro j _
  have hinv : Measurable (fun z : VacancySO3 × Space3 => z.1⁻¹) :=
    (measurable_fst : Measurable (Prod.fst : VacancySO3 × Space3 → VacancySO3)).inv
  have hentry : Measurable (fun z : VacancySO3 × Space3 => (z.1⁻¹).val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hinv))
  have hcoord : Measurable (fun z : VacancySO3 × Space3 => z.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable.comp measurable_snd
  exact hentry.mul hcoord

/-- Rotation orbits are Borel on the full velocity cut, given Borel coefficient orbits. -/
theorem measurable_restVelocityRotation [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (b : Bool) (U : VacancySO3 → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ x, Measurable (fun h => U h x)) (f : RestVelocityCut b H) :
    Measurable (fun h => restVelocityRotation b h (U h) f) := by
  classical
  let F (z : VacancySO3 × Space3) := U z.1 (f ((tripleMatrixRotation z.1⁻¹).val z.2))
  have hact : Measurable (fun z : H × VacancySO3 => U z.2 z.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun h => (U h).continuous) hU
  have hF : Measurable F :=
    hact.comp (((Lp.stronglyMeasurable f).measurable.comp measurable_inverseVelocityRotation).prodMk
      measurable_fst)
  convert measurable_sectionLp (ν := restVelocityCutMeasure b) hF using 1
  funext h
  symm
  change (if hm : MemLp (fun z => F (h, z)) 2 (restVelocityCutMeasure b) then hm.toLp _ else 0) = _
  have hae : ⇑(restVelocityRotation b h (U h) f) =ᵐ[restVelocityCutMeasure b] fun u => F (h, u) :=
    ae_restVelocityRotation b h (U h) f
  have hmem : MemLp (fun u => F (h, u)) 2 (restVelocityCutMeasure b) := (Lp.memLp _).ae_eq hae
  rw [dite_eq_left hmem]
  exact Lp.ext (hmem.coeFn_toLp.trans hae.symm)

end QG.Scalar.Scattering.AnnularFrame
