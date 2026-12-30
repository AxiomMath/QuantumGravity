import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorMarkUniqueness

/-! The unit-rest coarea law under all spatial orthogonal transformations. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass

open private reserveRotateFour reserve_mass_rotate reserve_boost_rotate reserve_restShape_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private measurePreserving_withDensity_invariant
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorRegularAction
open private fiveActive
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorMarkUniqueness
open private triplePermute from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseSort

private theorem rotateFour_nullVec (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    reserveRotateFour R (nullVec k) = nullVec (R k) := by
  simp [reserveRotateFour, nullVec]

private theorem rotateFour_sub (R : Space3 ≃ₗᵢ[ℝ] Space3) (P Q : Four) :
    reserveRotateFour R (P - Q) = reserveRotateFour R P - reserveRotateFour R Q := by
  simp [reserveRotateFour]

private theorem rotateFour_future (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four) :
    reserveRotateFour R P ∈ futureCone ↔ P ∈ futureCone := by
  change ‖R P.2‖ < P.1 ↔ ‖P.2‖ < P.1
  rw [R.norm_map]

private theorem boostedRestPair_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four) (a : Angle) :
    boostedRestPair (reserveRotateFour R P) (angleIsometry R a) = R ∘ boostedRestPair P a := by
  have ha (j : Fin 2) : opposite (invariantMass P) (angleIsometry R a).val j =
      R (opposite (invariantMass P) a.val j) := by
    fin_cases j
    · exact (map_smul R _ _).symm
    · exact (map_smul R _ _).symm
  funext j
  unfold boostedRestPair
  rw [reserve_mass_rotate, ha, ← rotateFour_nullVec, reserve_boost_rotate]
  rfl

private theorem measurable_shellOrthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    Measurable (fun q : Shell n => R ∘ q) :=
  Measurable.of_eval fun i => R.continuous.measurable.comp (measurable_pi_apply i)

private theorem shellOrthogonal_snoc (R : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ} (p : Shell m) (k : Space3) :
    R ∘ Fin.snoc p k = Fin.snoc (R ∘ p) (R k) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [comp_apply, Fin.snoc_last]
  · simp only [comp_apply, Fin.snoc_castSucc]

private theorem lintegral_boostedRestPair_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a : Angle, F (boostedRestPair (reserveRotateFour R P) a) ∂phaseTwo) =
      ∫⁻ a : Angle, F (R ∘ boostedRestPair P a) ∂phaseTwo := by
  let g : Angle → ℝ≥0∞ := fun a => F (boostedRestPair (reserveRotateFour R P) a)
  have hpair : Measurable (boostedRestPair (reserveRotateFour R P)) := by
    change Measurable ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘
      (fun a : Angle => (reserveRotateFour R P, a)))
    exact measurable_boostedRestPair.comp (measurable_prodMk_left (x := reserveRotateFour R P))
  have hg : Measurable g := hF.comp hpair
  calc
    _ = ∫⁻ a, g (angleIsometry R a) ∂phaseTwo :=
      ((angleIsometry_measurePreserving R).lintegral_comp hg).symm
    _ = _ := lintegral_congr fun a => congrArg F (boostedRestPair_orthogonal R P a)

private theorem occupationFibreIntegral_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral n (reserveRotateFour R P) F =
      occupationFibreIntegral n P (fun p => F (R ∘ p)) := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, rotateFour_future, ite_true]
      exact lintegral_boostedRestPair_orthogonal R P hF
    · simp only [occupationFibreIntegral, hP, rotateFour_future, ite_false]
  | succ n ih =>
    let G (k : Space3) :=
      occupationFibreIntegral n (reserveRotateFour R P - nullVec k) (fun p => F (Fin.snoc p k))
    have hQ : Measurable (fun k : Space3 => reserveRotateFour R P - nullVec k) := by
      unfold nullVec
      fun_prop
    let snocFlip (z : Space3 × Shell (2+n)) : Shell (2+n+1) := Fin.snoc z.2 z.1
    have hsnoc : Measurable snocFlip :=
      (measurable_shell_snoc (2+n)).comp (measurable_snd.prodMk measurable_fst)
    let test (z : Space3 × Shell (2+n)) := F (snocFlip z)
    have htest : Measurable test := hF.comp hsnoc
    have hG : Measurable G := measurable_occupationFibreIntegral_param n hQ htest
    have hR : MeasurePreserving R occupationLegMeasure occupationLegMeasure :=
      measurePreserving_withDensity_invariant R.measurePreserving measurable_occupationLegWeight
        (fun k => by simp [legMeasure])
    have hpoint (k : Space3) :
        G (R k) = occupationFibreIntegral n (P - nullVec k) (fun p : Shell (2+n) =>
          F (R ∘ Fin.snoc p k)) := by
      have hFk : Measurable (fun p : Shell (2+n) => F (Fin.snoc p (R k))) :=
        htest.comp (measurable_prodMk_left (x := R k))
      dsimp only [G]
      rw [← rotateFour_nullVec, ← rotateFour_sub, ih _ hFk]
      apply congrArg (occupationFibreIntegral n (P - nullVec k))
      funext p
      exact congrArg F (shellOrthogonal_snoc R p k).symm
    simp only [occupationFibreIntegral]
    change (∫⁻ k, G k ∂occupationLegMeasure) = _
    exact (hR.lintegral_comp hG).symm.trans (lintegral_congr hpoint)

/-- In particular, the full counted rest carrier admits momentum reversal. -/
theorem occupationRestMeasure_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    MeasurePreserving (fun q : Shell (2+n) => R ∘ q)
      (occupationRestMeasure n) (occupationRestMeasure n) := by
  refine ⟨measurable_shellOrthogonal R _, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have hFR : Measurable (fun p : Shell (2+n) => F (R ∘ p)) :=
    hF.comp (measurable_shellOrthogonal R _)
  rw [lintegral_map hF (measurable_shellOrthogonal R _),
    lintegral_occupationRestMeasure n hFR, lintegral_occupationRestMeasure n hF]
  have h := occupationFibreIntegral_orthogonal R n (1,0) hF
  rw [show reserveRotateFour R (1,0) = (1,0) by simp [reserveRotateFour]] at h
  exact h.symm

end QG.Scalar.Scattering.AnnularFrame
