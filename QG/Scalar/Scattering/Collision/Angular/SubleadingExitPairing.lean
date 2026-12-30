import QG.Scalar.Scattering.Collision.Angular.SubleadingExitColumn

/-! Identify the installed generator's two-particle exit by its fixed-total pairing. -/

noncomputable section

open Filter Function MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private subleadingPair_measurePreserving subleadingScalarSpin subleading_allScalar_iff
  from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private appendSpins_zero from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
open private subleadingEven_measurable from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
open private subleadingEven_integrable subleadingEven_elastic_ae
  from QG.Scalar.Scattering.Collision.Angular.SubleadingGeneratorElastic
open private tensorPair subleadingTrial_exit_split from QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel
open private subleadingExitKernel_bound subleadingExitIntegrand_integrable subleadingExitSlot
  ae_subleadingExitSlot from QG.Scalar.Scattering.Collision.Angular.SubleadingExitColumn
open private BoundedFibreKernel.integrable_row from QG.Scalar.Scattering.Collision.Angular.AngularOperator

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private def pairOccupationWave (P : futureCone) (v : fixedTotalOccupation 0 P P.property)
    (l : Angle) (j : Spins 2) : ℂ :=
  fixedTotalOccupationWave v (boostedRestPair P l) j

private theorem measurable_pairOccupationWave (P : futureCone)
    (v : fixedTotalOccupation 0 P P.property) (j : Spins 2) :
    Measurable (fun l => pairOccupationWave P v l j) :=
  (measurable_fixedTotalOccupationWave v j).comp (subleadingPair_measurePreserving P P.property).measurable

private theorem memLp_pairOccupationWave (P : futureCone)
    (v : fixedTotalOccupation 0 P P.property) (j : Spins 2) :
    MemLp (fun l => pairOccupationWave P v l j) 2 phaseTwo := by
  let h := subleadingPair_measurePreserving P P.property
  have hv : MemLp (fun l => (v.val (boostedRestPair P l)).ofLp j) 2 phaseTwo :=
    MemLp.comp_measurePreserving (MemLp.eval_piLp (Lp.memLp v.val) j) h
  apply MemLp.ae_eq _ hv
  filter_upwards [h.quasiMeasurePreserving.ae (fixedTotalOccupationWave_ae v)] with l hl
  exact (congrFun hl j).symm

private theorem pairOccupation_inner (P : futureCone) (v w : fixedTotalOccupation 0 P P.property) :
    ⟪v,w⟫_ℂ =
      ∑ j : Spins 2, ∫ l, conj (pairOccupationWave P v l j) * pairOccupationWave P w l j ∂phaseTwo := by
  let h := subleadingPair_measurePreserving P P.property
  let F (q : Shell 2) := ⟪v.val q, w.val q⟫_ℂ
  have hF : Measurable F := (Lp.stronglyMeasurable v.val).measurable.inner
    (Lp.stronglyMeasurable w.val).measurable
  change ⟪v.val,w.val⟫_ℂ = _
  rw [L2.inner_def]
  change (∫ q, F q ∂occupationFibreMeasure 0 P) = _
  have hm : AEStronglyMeasurable F (phaseTwo.map (boostedRestPair P)) := h.map_eq.symm ▸ hF.aestronglyMeasurable
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm, ← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [h.quasiMeasurePreserving.ae (fixedTotalOccupationWave_ae v),
      h.quasiMeasurePreserving.ae (fixedTotalOccupationWave_ae w)] with l hl hl'
    simp only [F, PiLp.inner_apply, RCLike.inner_apply', pairOccupationWave, hl, hl']
  · intro j _
    exact (memLp_pairOccupationWave P v j).star.integrable_mul (memLp_pairOccupationWave P w j)

set_option maxHeartbeats 700000 in
private theorem subleadingLifted_pairChart (P : futureCone) (M : BlockLaw)
    (hM : ∀ i j : Spins 2, Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j))
    (u : Lp ℂ 2 phaseTwo) (v : FixedTotalOccupationSum P P.property) :
    fixedTotalLifted M P 0 0 0
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property (subleadingInjection u)))
      (fixedTotalOccupationSumWave v) =
      ∑ j : Spins 2, ∫ z : Angle × Angle, conj (pairOccupationWave P (v 0) z.2 j) *
        M 2 2 (boostedRestPair P z.1) (boostedRestPair P z.2) subleadingScalarSpin j *
          subleadingEven u z.1 ∂phaseTwo.prod phaseTwo := by
  let U := fixedTotalOccupationWave (fixedTotalOccupationSumUnitary P P.property (subleadingInjection u) 0)
  let V := fixedTotalOccupationWave (v 0)
  let F (i j : Spins 2) (z : Shell 2 × Shell 2) := conj (V z.2 j) * M 2 2 z.1 z.2 i j * U z.1 i
  let μ := (occupationFibreMeasure 0 P).prod (occupationFibreMeasure 0 P)
  let hp := subleadingPair_measurePreserving P P.property
  have hPair := hp.prod hp
  have hMap : (phaseTwo.prod phaseTwo).map (Prod.map (boostedRestPair P) (boostedRestPair P)) = μ :=
    hPair.map_eq
  have hF (i j : Spins 2) : Measurable (F i j) := by
    exact ((Complex.continuous_conj.measurable.comp
      ((measurable_fixedTotalOccupationWave (v 0) j).comp measurable_snd)).mul (hM i j)).mul
      ((measurable_fixedTotalOccupationWave
        (fixedTotalOccupationSumUnitary P P.property (subleadingInjection u) 0) i).comp measurable_fst)
  have hFac : (Real.sqrt ((2 + (0 + 0)).factorial * (2+(0+0)).factorial : ℝ) /
      ((0 : ℕ).factorial * Real.sqrt ((2+0).factorial * (2+0).factorial : ℝ))) = 1 := by norm_num
  unfold fixedTotalLifted
  rw [hFac, Complex.ofReal_one, one_mul]
  simp only [fixedTotalEntry, appendSpins_zero, fixedTotalOccupationSumWave,
    spectatorActiveShell, fixedTotalSpectatorMeasure, Nat.add_zero, Fintype.sum_unique]
  change (∑ i, ∑ j, ∫ z, F i j z ∂μ) = _
  have hU := (Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := phaseTwo)).ae
    (ae_subleadingInjection_physicalWave u P P.property)
  have hEntry (i j : Spins 2) : (∫ z, F i j z ∂μ) =
      ∫ z : Angle × Angle, conj (pairOccupationWave P (v 0) z.2 j) *
        M 2 2 (boostedRestPair P z.1) (boostedRestPair P z.2) i j *
          (if allScalar i then subleadingEven u z.1 else 0) ∂phaseTwo.prod phaseTwo := by
    rw [← hMap, integral_map hPair.measurable.aemeasurable (hF i j).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hU] with z hu
    exact congrArg (fun x => conj (pairOccupationWave P (v 0) z.2 j) *
      M 2 2 (boostedRestPair P z.1) (boostedRestPair P z.2) i j * x) (hu i)
  simp only [hEntry, subleading_allScalar_iff]
  rw [Finset.sum_eq_single_of_mem subleadingScalarSpin (Finset.mem_univ _) (by
    intro i _ hi
    simp [hi])]
  simp only [ite_true]

set_option maxHeartbeats 650000 in
private theorem subleadingExit_integral_pairing (A : CollisionData) (c : Constants)
    {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (j : Spins 2)
    (G : Angle → Angle → ℂ) (hGmeas : Measurable (fun z : Angle × Angle => G z.2 z.1))
    (hG : ∀ l a, G l a = subleadingExitKernel A c (c.mass * Real.sqrt ξ) l a j +
      (if allScalar j then (subleadingElasticFibre c A hξ).value l a else 0))
    (V X E : Angle → ℂ) (hVmeas : Measurable V) (hV : MemLp V 2 phaseTwo)
    (hXlp : MemLp X 2 phaseTwo) (hElp : MemLp E 2 phaseTwo)
    (hX : X =ᵐ[phaseTwo] fun l => subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l j)
    (hE : E =ᵐ[phaseTwo] fun l => if allScalar j then
      subleadingEven ((subleadingElasticFibre c A hξ).operator phaseTwo u) l else 0) :
    (∫ z : Angle × Angle, conj (V z.2) * G z.2 z.1 * subleadingEven u z.1 ∂phaseTwo.prod phaseTwo) =
      (∫ l, conj (V l) * X l ∂phaseTwo) + ∫ l, conj (V l) * E l ∂phaseTwo := by
  let K := subleadingElasticFibre c A hξ
  let F (z : Angle × Angle) := conj (V z.2) * G z.2 z.1 * subleadingEven u z.1
  obtain ⟨C,hC,hbound⟩ := subleadingExitKernel_bound A c hξ
  have hGnorm (l a : Angle) : ‖G l a‖ ≤ C + K.bound := by
    rw [hG]
    refine (norm_add_le _ _).trans (add_le_add (hbound l a j) ?_)
    split
    · exact K.entry_le l a
    · simpa only [norm_zero] using K.bound_nonneg
  have hFmeas : Measurable F :=
    ((Complex.continuous_conj.measurable.comp (hVmeas.comp measurable_snd)).mul hGmeas).mul
      ((subleadingEven_measurable u).comp measurable_fst)
  have hL1 : Integrable V phaseTwo := hV.integrable (by norm_num)
  have hF : Integrable F (phaseTwo.prod phaseTwo) := by
    refine ((subleadingEven_integrable u).norm.mul_prod (hL1.norm.mul_const (C + K.bound))).mono'
      hFmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [show ‖F z‖ = ‖V z.2‖ * ‖G z.2 z.1‖ * ‖subleadingEven u z.1‖ by
      simp only [F, norm_mul, RCLike.norm_conj]]
    calc
      _ ≤ ‖V z.2‖ * (C + K.bound) * ‖subleadingEven u z.1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGnorm _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hElastic := subleadingEven_elastic_ae c A hξ u
  have hVx : Integrable (fun l => conj (V l) * X l) phaseTwo := hV.star.integrable_mul hXlp
  have hVe : Integrable (fun l => conj (V l) * E l) phaseTwo := hV.star.integrable_mul hElp
  change (∫ z, F z ∂phaseTwo.prod phaseTwo) =
    (∫ l, conj (V l) * X l ∂phaseTwo) + ∫ l, conj (V l) * E l ∂phaseTwo
  rw [integral_prod_symm _ hF, ← integral_add hVx hVe]
  apply integral_congr_ae
  filter_upwards [hX, hE, hElastic] with l hl he ha
  change subleadingEven (K.operator phaseTwo u) l = K.act phaseTwo (subleadingEven u) l at ha
  simp only [F, mul_assoc, integral_const_mul, hG, hl, he]
  by_cases hj : allScalar j
  · simp only [ite_eq_left hj, add_mul]
    rw [integral_add (subleadingExitIntegrand_integrable A c hξ u l j)
      (BoundedFibreKernel.integrable_row phaseTwo K (subleadingEven_integrable u) l)]
    change conj (V l) * (subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l j +
      K.act phaseTwo (subleadingEven u) l) =
      conj (V l) * subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l j +
        conj (V l) * subleadingEven (K.operator phaseTwo u) l
    rw [ha, mul_add]
  · simp only [ite_eq_right hj, add_zero, mul_zero, subleadingExitAngular]

set_option maxHeartbeats 900000 in
private theorem subleadingTrial_pairChart_inner (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Set.Ioi 0)) {ξ : ℝ} (hξ : 0 < ξ)
    (u : Lp ℂ 2 phaseTwo) (v : FixedTotalOccupationSum (physicalRestCentre c ⟨ξ,hξ⟩)
      (physicalRestCentre c ⟨ξ,hξ⟩).property) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let e := fixedTotalOccupationSumUnitary P P.property
    let B := (subleadingElasticFibre c A hξ).operator phaseTwo
    fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 0
      (fixedTotalOccupationSumWave (e (subleadingInjection u))) (fixedTotalOccupationSumWave v) =
      ⟪v 0, subleadingExitSlot A c hξ u⟫_ℂ + ⟪v 0, e (subleadingInjection (B u)) 0⟫_ℂ := by
  intro P e B
  let M := trialPrescribedBlock A c β
  let E : fixedTotalOccupation 0 P P.property := e (subleadingInjection (B u)) 0
  let X : fixedTotalOccupation 0 P P.property := subleadingExitSlot A c hξ u
  let V₀ : fixedTotalOccupation 0 P P.property := v 0
  let V := pairOccupationWave P V₀
  let G (j : Spins 2) (l a : Angle) :=
    M 2 2 (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j
  let L (W : fixedTotalOccupation 0 P P.property) (j : Spins 2) :=
    ∫ l, conj (V l j) * pairOccupationWave P W l j ∂phaseTwo
  have hEntry (j : Spins 2) :
      (∫ z : Angle × Angle, conj (V z.2 j) * G j z.2 z.1 * subleadingEven u z.1 ∂phaseTwo.prod phaseTwo) =
        L X j + L E j := by
    let aPair (z : Angle × Angle) : Shell 2 × Shell 2 :=
      (boostedRestPair P z.1, boostedRestPair P z.2)
    have hP := (subleadingPair_measurePreserving P P.property).measurable
    have hPair : Measurable aPair := (hP.comp measurable_fst).prodMk (hP.comp measurable_snd)
    have hM : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 subleadingScalarSpin j) :=
      measurable_trialPrescribedBlock A c β hβ subleadingScalarSpin j
    have hG : Measurable (fun z : Angle × Angle => G j z.2 z.1) := by
      change Measurable ((fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 subleadingScalarSpin j) ∘ aPair)
      exact hM.comp hPair
    have hX : (fun l => pairOccupationWave P X l j) =ᵐ[phaseTwo]
        fun l => subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l j := by
      filter_upwards [ae_subleadingExitSlot A c hξ u] with l hl
      exact congrFun hl j
    have hE : (fun l => pairOccupationWave P E l j) =ᵐ[phaseTwo]
        fun l => if allScalar j then subleadingEven (B u) l else 0 := by
      filter_upwards [ae_subleadingInjection_physicalWave (B u) P P.property] with l hl
      exact hl j
    exact subleadingExit_integral_pairing A c hξ u j (G j) hG
      (fun l a => subleadingTrial_exit_split A c β hξ l a j) (fun l => V l j)
      (fun l => pairOccupationWave P X l j) (fun l => pairOccupationWave P E l j)
      (measurable_pairOccupationWave P V₀ j) (memLp_pairOccupationWave P V₀ j)
      (memLp_pairOccupationWave P X j) (memLp_pairOccupationWave P E j) hX hE
  calc
    _ = ∑ j : Spins 2, ∫ z : Angle × Angle, conj (V z.2 j) * G j z.2 z.1 *
        subleadingEven u z.1 ∂phaseTwo.prod phaseTwo := subleadingLifted_pairChart P M
          (fun i j => measurable_trialPrescribedBlock A c β hβ i j) u v
    _ = ∑ j : Spins 2, (L X j + L E j) := Finset.sum_congr rfl fun j _ => hEntry j
    _ = (∑ j : Spins 2, L X j) + (∑ j : Spins 2, L E j) := Finset.sum_add_distrib
    _ = _ := congrArg₂ (· + ·) (pairOccupation_inner P V₀ X).symm (pairOccupation_inner P V₀ E).symm

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The installed exit, after subtraction of the scalar elastic row, has
the exact screened two-particle convolution in the physical occupation. -/
theorem ae_subleadingExit_physicalWave {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let e := fixedTotalOccupationSumUnitary P P.property
    ∀ᵐ l ∂phaseTwo, fixedTotalOccupationWave (e (D.subleadingExit hξ u) 0) (boostedRestPair P l) =
      subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l := by
  intro P e
  let X : fixedTotalOccupation 0 P P.property := subleadingExitSlot A c hξ u
  let Y : fixedTotalOccupation 0 P P.property := e (D.subleadingExit hξ u) 0
  suffices h : Y = X by
    change ∀ᵐ l ∂phaseTwo, fixedTotalOccupationWave Y (boostedRestPair P l) = _
    rw [h]
    exact ae_subleadingExitSlot A c hξ u
  let W : fixedTotalOccupation 0 P P.property := Y - X
  let w : (fixedTotalOccupationHilbert 0 P P.property).E := W
  let v : fixedTotalFiniteOccupations P P.property :=
    ⟨lp.single 2 0 w, ⟨0, fun n hn => lp.single_apply_ne _ _ _ (Nat.ne_of_gt hn)⟩⟩
  have hv (n : ℕ) (hn : n ≠ 0) : v.val n = 0 := lp.single_apply_ne _ _ _ hn
  have h := (D.subleadingGenerator_entry P u v 0 hv).trans
    (subleadingTrial_pairChart_inner A c _
      (continuousOn_mixedAdjustmentProfile _) hξ u v.val)
  let B := (subleadingElasticFibre c A hξ).operator phaseTwo
  change ⟪lp.single 2 0 w, e (D.subleadingGenerator P u)⟫_ℂ =
    ⟪(lp.single 2 0 w : FixedTotalOccupationSum P P.property) 0, X⟫_ℂ +
      ⟪(lp.single 2 0 w : FixedTotalOccupationSum P P.property) 0, e (subleadingInjection (B u)) 0⟫_ℂ at h
  rw [lp.inner_single_left, lp.single_apply_self] at h
  let U : fixedTotalOccupation 0 P P.property := e (D.subleadingGenerator P u) 0
  let E : fixedTotalOccupation 0 P P.property := e (subleadingInjection (B u)) 0
  have hY : Y = U - E := by
    change e (D.subleadingGenerator P u - subleadingInjection (B u)) 0 = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    rfl
  have hPair : ⟪W,U⟫_ℂ = ⟪W,X⟫_ℂ + ⟪W,E⟫_ℂ := h
  apply sub_eq_zero.mp
  change W = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪W, Y - X⟫_ℂ = 0
  rw [hY, inner_sub_right, inner_sub_right, hPair, add_sub_cancel_right, sub_self]

/-- In the chart with total `(c.mass * sqrt ξ, 0)`, tensor-pair components
use the full pair prescription and every component with a scalar leg vanishes. -/
theorem ae_subleadingExit_physicalSpin {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let e := fixedTotalOccupationSumUnitary P P.property
    let m := c.mass * Real.sqrt ξ
    ∀ᵐ l ∂phaseTwo, ∀ j : Spins 2,
      fixedTotalOccupationWave (e (D.subleadingExit hξ u) 0) (boostedRestPair P l) j =
        if ∀ t, j t ≠ sc then
          ∫ a, pairKernel A c true (opposite m a.val) (opposite m l.val) (fun _ => sc) j *
            subleadingEven u a ∂phaseTwo
        else 0 := by
  intro P e m
  filter_upwards [D.ae_subleadingExit_physicalWave hξ u] with l hl
  intro j
  rw [hl]
  unfold subleadingExitAngular
  by_cases hj : ∀ t : Fin 2, j t ≠ sc
  · have ht : tensorPair j := hj
    simp only [subleadingExitKernel, ite_eq_left ht, ite_eq_left hj]
    rfl
  · have ht : ¬ tensorPair j := hj
    simp only [subleadingExitKernel, ite_eq_right ht, ite_eq_right hj, zero_mul, integral_zero]

end SmoothMixedCollision
end QG.Scalar.Scattering
