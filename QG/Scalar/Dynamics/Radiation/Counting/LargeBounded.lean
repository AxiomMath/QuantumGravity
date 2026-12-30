import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestore
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalSpatial
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFittedCentre

/-! Fitted labels and ordinary output band bounds at bounded counts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Scalar.Geometry (x_smul xNorm_zero xNorm_smul xNorm_add_le)
open private strength_tendsto_zero from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFittedCentre
open private normAmp_real_smul normAmp_ae_eq amplitude_of_ae_eq
  from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y : ℕ → Amp} {r : Amp}

private theorem bounded_count_abs (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) :
    ∃ M ≥ (1 : ℝ), ∀ᶠ n in atTop, |countScale L b n| ≤ M := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨max B 1,le_max_right _ _,?_⟩
  filter_upwards [hL.eventually_ge_atTop (0 : ℝ)] with n hLn
  rw [abs_of_nonneg (show 0 ≤ countScale L b n from mul_nonneg hLn (sq_nonneg _))]
  exact (hB n).trans (le_max_left _ _)

private theorem fittedReturn_bounded_limits (h : FittedReturn e d b y)
    (hr : Canonical.ReturnWave e d r) (hb : Tendsto b atTop (𝓝 0)) :
    let l := atTop ⊓ 𝓟 {n | b n ≠ 0}
    let u (n : ℕ) := (b n ^ 2)⁻¹ • y n
    Tendsto (fun n => normAmp (toAmp c (u n) - r)) l (𝓝 0) ∧
      ∀ k, Tendsto (fun n => xNorm k (u n - toEnergy c r)) l (𝓝 0) := by
  intro l u
  have hComp (φ : ℕ → ℕ) (hφ : Tendsto φ atTop l) :=
    show FittedReturn e d (b ∘ φ) (y ∘ φ) ∧ Tendsto (b ∘ φ) atTop (𝓝[≠] 0) from by
      obtain ⟨hφ₁,hφ₂⟩ := tendsto_inf.mp hφ
      constructor
      · refine ⟨fun n => h.1 (φ n), fun k => ?_⟩
        obtain ⟨ε,hε,hPrice⟩ := h.2 k
        exact ⟨ε ∘ φ, hε.comp hφ₁, hφ₁.eventually hPrice⟩
      · have hne : ∀ᶠ n in atTop, b (φ n) ≠ 0 := tendsto_principal.mp hφ₂
        exact tendsto_nhdsWithin_iff.mpr ⟨hb.comp hφ₁, hne⟩
  constructor
  · apply tendsto_iff_seq_tendsto.mpr
    intro φ hφ
    exact ((hComp φ hφ).1.limits hr (hComp φ hφ).2).1.2.2
  · intro k
    apply tendsto_iff_seq_tendsto.mpr
    intro φ hφ
    exact ((hComp φ hφ).1.limits hr (hComp φ hφ).2).2 k

/-- The undilated fitted labels have uniformly bounded weights at each fixed order.
At zero strength the normalized label is zero. -/
theorem FittedReturn.bounded_displacement (h : FittedReturn e d b y)
    (hr : Canonical.ReturnWave e d r) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hy : ∀ n, Amplitude (toAmp c (y n))) :
    let g (n : ℕ) := toAmp c ((b n ^ 2)⁻¹ • y n)
    (∀ n, Amplitude (g n)) ∧
      ∀ k, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
        X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B := by
  intro g
  have hg (n : ℕ) : Amplitude (g n) := by
    dsimp only [g]
    rw [toAmp_smul_eq]
    exact line_valid (hy n) _
  refine ⟨hg,fun k => ?_⟩
  let u (n : ℕ) := (b n ^ 2)⁻¹ • y n
  let B := max (1 + xNorm k (toEnergy c r)) (1 + normAmp r)
  have hB : 0 ≤ B := (add_nonneg zero_le_one (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  obtain ⟨hAmp, hEnergy⟩ := fittedReturn_bounded_limits h hr (strength_tendsto_zero hL hb)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_inf_principal.mp (hAmp.eventually_lt_const zero_lt_one),
    eventually_inf_principal.mp ((hEnergy k).eventually_lt_const zero_lt_one)] with n hAmp hEnergy
  have hEq : xWeight k (u n) =ᵐ[volume] xWeight k (toEnergy c (g n)) :=
    (toEnergy_toAmp c (u n)).symm.mono fun p hp => by simp only [xWeight,weightedAmp,g,u,hp]
  have hX : X k (toEnergy c (g n)) := amplitude_of_ae_eq (h.smooth n k) hEq
  refine ⟨hX,?_⟩
  rw [show xNorm k (toEnergy c (g n)) = xNorm k (u n) from (normAmp_ae_eq hEq).symm]
  by_cases hn : b n = 0
  · have hu : u n = 0 := by simp [u,hn]
    have hg₀ : g n = 0 := by change toAmp c (u n) = 0; rw [hu,toAmp_zero]
    simpa only [hu,hg₀,xNorm_zero,normAmp_zero] using And.intro hB hB
  · have hE := xNorm_add_le (h.difference hr k n) (hr.2.1 k)
    have hA := normAmp_add_bound (amplitude_sub (hg n) hr.1) hr.1
    rw [sub_add_cancel] at hE hA
    exact ⟨hE.trans ((add_le_add (hEnergy hn).le le_rfl).trans (le_max_left _ _)),
      hA.trans ((add_le_add (hAmp hn).le le_rfl).trans (le_max_right _ _))⟩

/-- The scaled label has the centre limit and uniform weights used by pulse comparison. -/
theorem FittedReturn.bounded_pulse_labels (h : FittedReturn e d b y)
    (hr : Canonical.ReturnWave e d r) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hy : ∀ n, Amplitude (toAmp c (y n))) :
    let a (n : ℕ) := countScale L b n • toAmp c ((b n ^ 2)⁻¹ • y n)
    (∀ n, Amplitude (a n)) ∧
      Tendsto (fun n => normAmp (a n - countScale L b n • r)) atTop (𝓝 0) ∧
      ∀ k, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
        X k (toEnergy c (a n)) ∧ xNorm k (toEnergy c (a n)) ≤ B ∧ normAmp (a n) ≤ B := by
  intro a
  obtain ⟨hg,hWeight⟩ := h.bounded_displacement hr hL hb hy
  obtain ⟨M,hM,hCount⟩ := bounded_count_abs hL hb
  have hMp := zero_lt_one.trans_le hM
  refine ⟨fun n => line_valid (hg n) _, ?_, ?_⟩
  · obtain ⟨hAmp,_⟩ := fittedReturn_bounded_limits h hr (strength_tendsto_zero hL hb)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hCount, eventually_inf_principal.mp
      (hAmp.eventually_lt_const (div_pos hε hMp))] with n hn hAmp
    rw [Real.dist_eq,sub_zero,
      abs_of_nonneg (show 0 ≤ normAmp (a n - countScale L b n • r) from Real.sqrt_nonneg _)]
    by_cases hb₀ : b n = 0
    · simpa [a,countScale,hb₀,normAmp_zero] using hε
    · dsimp only [a]
      rw [← smul_sub, normAmp_real_smul _ (amplitude_sub (hg n) hr.1)]
      exact ((mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (hAmp hb₀) hMp)).trans_eq (mul_div_cancel₀ _ hMp.ne')
  · intro k
    obtain ⟨B,hB,hWeight⟩ := hWeight k
    refine ⟨M * B,mul_nonneg hMp.le hB,?_⟩
    filter_upwards [hCount,hWeight] with n hCount ⟨hX,hXN,hgN⟩
    let g := toAmp c ((b n ^ 2)⁻¹ • y n)
    have hE : toEnergy c (a n) = countScale L b n • toEnergy c g := by
      funext p
      change Real.sqrt (c.hbar * ‖p‖) • (countScale L b n • g p) =
        countScale L b n • (Real.sqrt (c.hbar * ‖p‖) • g p)
      exact smul_comm _ _ (g p)
    rw [hE, xNorm_smul _ hX, show normAmp (a n) = |countScale L b n| * normAmp g
      from normAmp_real_smul _ (hg n)]
    exact ⟨x_smul _ hX, mul_le_mul hCount hXN (Real.sqrt_nonneg _) hMp.le,
      mul_le_mul hCount hgN (Real.sqrt_nonneg _) hMp.le⟩

/-- Restore a band bound for the fitted residual to the actual comoving exit.
Removing any scalar phase leaves the graph price unchanged. -/
theorem fittedReturn_bounded_outgoing_band (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hOrder : ∀ m > (0 : ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ m m)
    (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (hy : ∀ n, Amplitude (toAmp c (y n)))
    (γ : ℕ → ℝ)
    (hResidual : ∀ m > (0 : ℝ), ∃ B : ℕ → ℝ, subpower atTop L B 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m
          ((fittedFrame f S (L n) (b n) (y n)).symm
            (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
          (|B n| * ((2 : ℝ)^j)^m * ‖v‖)) :
    ∀ m > (0 : ℝ), ∃ B : ℕ → ℝ, subpower atTop L B 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m (rareReturnOutgoingActual w d L b γ n v)
          (|B n| * ((2 : ℝ)^j)^m * ‖v‖) := by
  intro m hm
  obtain ⟨G,hG,hResidual⟩ := hResidual m hm
  obtain ⟨M,_,hCount⟩ := bounded_count_abs hL hb
  obtain ⟨N,hRestore⟩ := largePhysicalRestore_bounded S hF (M := M) one_pos hm.le hFix (hOrder m hm)
  obtain ⟨hg,hWeight⟩ := h.bounded_displacement hr hL hb hy
  obtain ⟨B,hB,hWeight⟩ := hWeight (N+2)
  obtain ⟨K,hK,hRestore⟩ := hRestore hB
  have hKsub : subpower atTop L (fun _ => K) 0 := by
    intro ε hε
    simpa only [Function.comp_apply,zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |K|
  refine ⟨fun n => K * G n, closing_pair_subpower_mul hL hKsub hG, ?_⟩
  filter_upwards [hCount,hWeight,hL.eventually_gt_atTop (0 : ℝ),hResidual]
    with n hCount ⟨hX,hXN,hgN⟩ hLn hResidual
  intro j hj v hv
  let U := fittedDisplacement (x := x) S (L n) (b n) (y n)
  let J := fittedFrame f S (L n) (b n) (y n)
  let φ := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
  have hRestored := hRestore hLn hCount (hg n) hX hXN hgN (hResidual j hj v hv)
  change x.F.energy.graphBound m ((x.F.scaling (L n)).symm (U.trans f.particle (J.symm φ)))
    (K * (|G n| * ((2 : ℝ)^j)^m * ‖v‖)) at hRestored
  have hJ : U.trans f.particle = J := (particle_frame_eq f hAssigned U).symm
  rw [hJ,J.apply_symm_apply] at hRestored
  have hPhase := graphBound_cis (-γ n) hRestored
  change x.F.energy.graphBound m
    (cis (-γ n) • (x.F.scaling (L n)).symm φ) _
  simpa only [abs_mul, abs_of_nonneg (zero_le_one.trans hK), mul_assoc] using hPhase

end QG.Scalar.Dynamics.Radiation
