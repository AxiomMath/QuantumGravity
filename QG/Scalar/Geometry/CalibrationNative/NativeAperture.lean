import QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity

/-! The actual aperture and first spatial moment on the finite mesh. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry.NativeAperture
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open NativeStageDifferentiation NativeProbeRegularity

open private amplitude_sum amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}

abbrev Coeff (S : Stage s j) := Fin S.modes.d → ℂ

def amplitude (S : Stage s j) (c : Coeff S) : Amp := ∑ i, c i • S.modes.b i

theorem project_eq_amplitude (S : Stage s j) (z : Amp) :
    S.project z = amplitude S (S.mesh.mulVec fun i => pairAmp (S.modes.b i) z) := rfl

theorem amplitude_valid (S : Stage s j) (c : Coeff S) : Amplitude (amplitude S c) :=
  amplitude_sum _ _ fun i _ => amplitude_smul _ (S.modes.valid i)

theorem scalar_L2_le (S : Stage s j) (c d : Coeff S) :
    lpNorm (fun k => amplitude S c k sc - amplitude S d k sc) 2 volume ≤
      ‖c - d‖ * ∑ i, lpNorm (fun k => S.modes.b i k sc) 2 volume := by
  let a (i : Fin S.modes.d) (k : Space3) := S.modes.b i k sc
  have hEq : (fun k => amplitude S c k sc - amplitude S d k sc) =
      ∑ i, (c i - d i) • a i := by
    funext k
    simp [amplitude, a, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, sub_smul]
  rw [hEq, Finset.mul_sum]
  refine (lpNorm_sum_le (fun i _ => ((S.modes.valid i).1 sc).const_smul (c i - d i))
    one_le_two).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [lpNorm_const_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (c - d) i) lpNorm_nonneg

private theorem mesh_pair_translate (S : Stage s j) {f : Amp} (hf : Amplitude f)
    (c : Coeff S) (y : Space3) :
    pairAmp f (DS.translate y (amplitude S c)) =
      ∑ i, c i * pairAmp f (DS.translate y (S.modes.b i)) := by
  have hLin : DS.translate y (amplitude S c) = ∑ i, c i • DS.translate y (S.modes.b i) := by
    funext k a
    simp only [amplitude, DS.translate, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hLin]
  classical
  have h (t : Finset (Fin S.modes.d)) :
      pairAmp f (∑ i ∈ t, c i • DS.translate y (S.modes.b i)) =
        ∑ i ∈ t, c i * pairAmp f (DS.translate y (S.modes.b i)) := by
    induction t using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_right _ _ hf, ih, pair_smul_right]
        · exact amplitude_smul _ (amplitude_translated (S.modes.valid i) y)
        · exact amplitude_sum _ _ fun l _ => amplitude_smul _ (amplitude_translated (S.modes.valid l) y)
  exact h _

private theorem pair_scalar {f : Amp} (hf : scalar f = f) (z : Amp) :
    pairAmp f (scalar z) = pairAmp f z := by
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    apply Finset.sum_congr rfl
    intro a _
    cases a with
    | inl i =>
      have h : f k (.inl i) = 0 := (congrFun (congrFun hf k) (.inl i)).symm
      simp [h]
    | inr i =>
      cases i
      rfl

theorem weight_contDiff (S : Stage s j) (k : ℕ) :
    ContDiff ℝ k (fun p : Coeff S × Space3 => weight S.probe S.cutoff (amplitude S p.1) p.2) := by
  apply (S.cutoffStep.2.1 k).comp
  simp only [probePower]
  have hPair (i : Fin S.count) (p : Coeff S × Space3) :
      pairAmp (S.probe i) (scalar (DS.translate p.2 (amplitude S p.1))) =
        ∑ l, p.1 l * pairAmp (S.probe i) (DS.translate p.2 (S.modes.b l)) := by
    rw [pair_scalar (S.probes i).2]
    exact mesh_pair_translate S (S.probes i).1.1 _ _
  simp_rw [hPair]
  refine ContDiff.sum fun i _ => ContDiff.norm_sq ℂ (ContDiff.sum fun l _ => ?_)
  obtain ⟨a, b, _, _, hs⟩ := (S.probes i).1.2.2
  have hBand (x : Space3) (hx : b < ‖x‖) : S.probe i x = 0 :=
    hs x (fun h => (not_le_of_gt hx) h.2)
  exact ((contDiff_apply ℝ ℂ l).comp contDiff_fst).mul
    ((pair_translate_contDiff_of_band (S.probes i).1.1 (S.modes.valid l) hBand k).comp contDiff_snd)

def aperture (S : Stage s j) (c : Coeff S) : ℝ :=
  normalization S.probe S.cutoff (amplitude S c)

def firstMoment (S : Stage s j) (c : Coeff S) : Space3 :=
  ∫ y, weight S.probe S.cutoff (amplitude S c) y • y

def weightIntegrand (S : Stage s j) (p : Coeff S × Space3) : ℝ :=
  weight S.probe S.cutoff (amplitude S p.1) p.2

def momentIntegrand (S : Stage s j) (p : Coeff S × Space3) : Space3 :=
  weightIntegrand S p • p.2

theorem aperture_commonBall (S : Stage s j) (c₀ : Coeff S) :
    ∃ H > (0 : ℝ), ∀ᶠ c in 𝓝 c₀,
      Function.support (weight S.probe S.cutoff (amplitude S c)) ⊆ closedBall 0 H := by
  let q₀ := amplitude S c₀
  let A (c : Coeff S) (y : Space3) := probePower S.probe (DS.translate y (amplitude S c))
  have hEdge := half_pos S.edgePositive
  have hTail : ∀ᶠ y in cocompact Space3, A c₀ y < S.edge / 2 :=
    (stage_probePower_continuous_tendsto S (amplitude_valid S c₀)).2.eventually (Iio_mem_nhds hEdge)
  obtain ⟨H, hH⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hTail (0 : Space3)
  let C := ∑ i, lpNorm (fun k => S.modes.b i k sc) 2 volume
  let B := lpNorm (fun k => q₀ k sc) 2 volume
  let P := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
  let L (c : Coeff S) := ‖c - c₀‖ * C
  have hCont : Continuous (fun c : Coeff S => L c * (2 * B + L c) * P) := by
    have hL : Continuous L := (continuous_id.sub continuous_const).norm.mul continuous_const
    exact (hL.mul (continuous_const.add hL)).mul continuous_const
  have hSmall := hCont.continuousAt (x := c₀) (Iio_mem_nhds
    (show L c₀ * (2 * B + L c₀) * P < S.edge / 2 by simpa [L] using hEdge))
  refine ⟨max H 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hSmall] with c hSmall
  intro y hy
  by_contra hOutside
  have h₀ : A c₀ y < S.edge / 2 :=
    hH fun h => hOutside ((closedBall_subset_closedBall (le_max_left _ _)) h)
  have hNear : |A c y - A c₀ y| < S.edge / 2 := by
    refine (stage_probePower_sub_bound S (amplitude_valid S c) (amplitude_valid S c₀) y).trans_lt ?_
    refine lt_of_le_of_lt ?_ hSmall
    have hNorm := scalar_L2_le S c c₀
    change lpNorm (fun k => amplitude S c k sc - q₀ k sc) 2 volume ≤ L c at hNorm
    have hNon : 0 ≤ lpNorm (fun k => amplitude S c k sc - q₀ k sc) 2 volume := lpNorm_nonneg
    have hB : 0 ≤ B := lpNorm_nonneg
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hNorm (add_le_add (le_refl (2 * B)) hNorm) (by positivity) (hNon.trans hNorm))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  exact hy (S.cutoffStep.2.2.2.1 _ (by linarith [(abs_lt.mp hNear).2]))

/-- The two canonical aperture integrals agree locally with integrals over
one physical ball. The fixed ball carries the original Lebesgue volume. -/
theorem aperture_eventuallyEq_compact (S : Stage s j) (c₀ : Coeff S) :
    ∃ H > (0 : ℝ),
      aperture S =ᶠ[𝓝 c₀] compactIntegral (closedBall 0 H) (weightIntegrand S) ∧
      firstMoment S =ᶠ[𝓝 c₀] compactIntegral (closedBall 0 H) (momentIntegrand S) := by
  classical
  obtain ⟨H, hH, hg⟩ := aperture_commonBall S c₀
  refine ⟨H, hH, ?_, ?_⟩
  · filter_upwards [hg] with c hc
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => not_not.mp fun h => hy (hc h))
  · filter_upwards [hg] with c hc
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hw : weightIntegrand S (c, y) = 0 :=
      not_not.mp fun h => hy (hc h)
    simp [momentIntegrand, hw]

/-- The exact normalizer and moment are smooth at every coefficient,
including points where the probe has no positive aperture. -/
theorem aperture_contDiff (S : Stage s j) (k : ℕ) :
    ContDiff ℝ k (aperture S) ∧ ContDiff ℝ k (firstMoment S) := by
  have hW : ContDiff ℝ k (weightIntegrand S) := weight_contDiff S k
  simp only [contDiff_iff_contDiffAt]
  constructor
  · intro c
    obtain ⟨H, _, hD, _⟩ := aperture_eventuallyEq_compact S c
    exact (compactIntegral_contDiff (isCompact_closedBall _ H) k hW).contDiffAt.congr_of_eventuallyEq hD
  · intro c
    obtain ⟨H, _, _, hQ⟩ := aperture_eventuallyEq_compact S c
    exact (compactIntegral_contDiff (isCompact_closedBall _ H) k
      (hW.smul contDiff_snd)).contDiffAt.congr_of_eventuallyEq hQ

theorem centre_contDiffAt (S : Stage s j) (c₀ : Coeff S) (hD : aperture S c₀ ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k (fun c => centre S.probe S.cutoff (amplitude S c)) c₀ := by
  obtain ⟨h₁, h₂⟩ := aperture_contDiff S k
  exact (h₁.contDiffAt.inv hD).neg.smul h₂.contDiffAt

/-- The aperture and spatial moment derivatives use the same ball and
the exact partial first derivative in the real mesh coefficients. -/
theorem aperture_hasFDerivAt (S : Stage s j) (c₀ : Coeff S) :
    ∃ H > (0 : ℝ),
      (HasFDerivAt (aperture S) (compactIntegral (closedBall 0 H)
        (partialFirst (weightIntegrand S)) c₀) c₀) ∧
      (HasFDerivAt (firstMoment S) (compactIntegral (closedBall 0 H)
        (partialFirst (momentIntegrand S)) c₀) c₀) := by
  obtain ⟨H, hH, hD, hQ⟩ := aperture_eventuallyEq_compact S c₀
  have hK := isCompact_closedBall (0 : Space3) H
  have hW : ContDiff ℝ 1 (weightIntegrand S) := weight_contDiff S 1
  exact ⟨H, hH, (compactIntegral_hasFDerivAt hW hK c₀).congr_of_eventuallyEq hD,
    (compactIntegral_hasFDerivAt (hW.smul contDiff_snd) hK c₀).congr_of_eventuallyEq hQ⟩

/-- Both derivative costs use the volume of the same spatial support
ball and operator-norm bounds for the respective joint integrands. -/
theorem aperture_and_moment_fderiv_le (S : Stage s j) (c₀ : Coeff S) :
    ∃ H > (0 : ℝ), ∀ B₀ B₁ : ℝ,
      (∀ y ∈ closedBall 0 H, ‖fderiv ℝ (weightIntegrand S) (c₀, y)‖ ≤ B₀) →
      (∀ y ∈ closedBall 0 H, ‖fderiv ℝ (momentIntegrand S) (c₀, y)‖ ≤ B₁) →
      ‖fderiv ℝ (aperture S) c₀‖ ≤ B₀ * volume.real (closedBall (0 : Space3) H) ∧
      ‖fderiv ℝ (firstMoment S) c₀‖ ≤ B₁ * volume.real (closedBall (0 : Space3) H) := by
  obtain ⟨H, hH, hD, hQ⟩ := aperture_hasFDerivAt S c₀
  refine ⟨H, hH, fun B₀ B₁ h₀ h₁ => ?_⟩
  rw [hD.fderiv, hQ.fderiv]
  have hK := isCompact_closedBall (0 : Space3) H
  exact ⟨norm_compactIntegral_partialFirst_le hK c₀ h₀, norm_compactIntegral_partialFirst_le hK c₀ h₁⟩

end QG.Scalar.Geometry.NativeAperture
