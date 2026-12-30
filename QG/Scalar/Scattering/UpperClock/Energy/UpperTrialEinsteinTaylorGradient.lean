import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorStrong

/-! Transfer a physical analytic gradient to uniform gradient and weak
Hessian estimates for the literal, finite stationary Taylor polynomial. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

def trialStrongPoint {y : Amp} (hy : X 2 y) : freeSpace :=
  ⟨coordinates 2 y, coordinates_mem_freeSpace hy⟩

/-- The actual physical pairing, on order-two coordinates. The two
deweightings occur before the real `L²` pairing. -/
def trialWeakPhasePair : freeSpace →L[ℝ] freeSpace →L[ℝ] ℝ :=
  let Q := phaseEquiv.symm.toContinuousLinearMap ∘L trialDeweightCoordinates ∘L freeSpace.subtypeL
  (2 : ℝ) • (innerSL ℝ (E := HilbertPhase)).bilinearComp Q Q

theorem trialWeakPhasePair_physical {u v : Amp} (hu : X 2 u) (hv : X 2 v) :
    trialWeakPhasePair (trialStrongPoint hu) (trialStrongPoint hv) = 2 * (pairAmp u v).re := by
  have hu₀ := trialAmplitude_x_zero (amplitude_norm_of_X hu).1
  have hv₀ := trialAmplitude_x_zero (amplitude_norm_of_X hv).1
  have hpair : trialWeakPhasePair (trialStrongPoint hu) (trialStrongPoint hv) =
      2 * ⟪phaseEquiv.symm (trialDeweightCoordinates (coordinates 2 u)),
           phaseEquiv.symm (trialDeweightCoordinates (coordinates 2 v))⟫_ℝ := rfl
  rw [hpair, trialDeweightCoordinates_physical hu, trialDeweightCoordinates_physical hv]
  congr 1
  let a := phaseEquiv.symm (coordinates 0 u)
  let b := phaseEquiv.symm (coordinates 0 v)
  let f (i : Component) (k : Space3) := ⟪a i k, b i k⟫_ℂ
  have hi (i : Component) : Integrable (f i) volume := L2.integrable_inner (a i) (b i)
  change ⟪a, b⟫_ℝ = _
  rw [PiLp.inner_apply]
  calc
    ∑ i, ⟪a i, b i⟫_ℝ = ∑ i, (∫ k, f i k).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [L2.inner_def]
      exact integral_re (hi i)
    _ = (∫ k, ∑ i, f i k).re := by
      change (∑ i, Complex.reCLM (∫ k, f i k)) = Complex.reCLM (∫ k, ∑ i, f i k)
      rw [← map_sum Complex.reCLM, integral_finsetSum Finset.univ (fun i _ => hi i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (coordinates_ae hu₀), ae_all_iff.mpr (coordinates_ae hv₀)]
        with k hk hl
      apply Finset.sum_congr rfl
      intro i _
      change ⟪coordinates 0 u i k, coordinates 0 v i k⟫_ℂ = _
      rw [hk i, hl i, RCLike.inner_apply']
      simp [xWeight, weightedAmp]

def trialEinsteinPhysicalRemainder (c : Constants) : freeSpace → ℝ :=
  trialEinsteinStrongRemainder c ∘ freeSpace.subtypeL

theorem trialEinsteinPhysicalRemainder_analytic (c : Constants) :
    AnalyticAt ℝ (trialEinsteinPhysicalRemainder c) 0 := by
  apply (trialEinsteinStrongRemainder_analytic c).comp_of_eq (freeSpace.subtypeL.analyticAt 0)
  exact map_zero _

/-- On screened amplitudes in the specified Fourier ball the finite
polynomial on the strong space has the actual Wick-list scalar value. -/
theorem trialEinsteinTaylorCutoff_physical_eq (c : Constants) (R : ℝ) (N : ℕ)
    {y : Amp} (hy : X 2 y)
    (hs : ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R → y k = 0) :
    trialTaylorCutoff (trialEinsteinPhysicalRemainder c) N (trialStrongPoint hy) =
      trialTaylorCutoff (trialEinsteinRemainder c (trialEinsteinStrongShear c)
        (trialStrongCoordinates R)) N (coordinates 0 y) := by
  have hW := trialStrongCoordinates_physical
    (trialAmplitude_x_zero (amplitude_norm_of_X hy).1) hy hs
  have he :
      (fun t : ℝ => trialEinsteinPhysicalRemainder c (t • trialStrongPoint hy)) =
      fun t : ℝ => trialEinsteinRemainder c (trialEinsteinStrongShear c)
        (trialStrongCoordinates R) (t • coordinates 0 y) := by
    funext t
    simp [trialEinsteinPhysicalRemainder, trialEinsteinStrongRemainder, trialEinsteinRemainder,
      trialStrongPoint, hW, trialDeweightCoordinates_physical hy]
  unfold trialTaylorCutoff
  apply Finset.sum_congr rfl
  intro n _
  rw [← QG.Geometry.iteratedDeriv_ray (trialEinsteinPhysicalRemainder_analytic c),
    ← QG.Geometry.iteratedDeriv_ray (trialEinsteinRemainder_analytic c _ _), he]

/-- The analytic input is the physical gradient after the inverse shear.
Its defining identity uses the weak Fourier pairing on all screened
strong directions. -/
structure TrialEinsteinPhysicalGradient (c : Constants) where
  gradient : freeSpace → freeSpace
  analytic : AnalyticAt ℝ gradient 0
  agrees : fderiv ℝ (trialEinsteinPhysicalRemainder c) =ᶠ[𝓝 0] trialWeakPhasePair ∘ gradient
  vacuum : gradient 0 = 0
  linearization : fderiv ℝ gradient 0 = 0

private theorem gradientTaylor_normalized {c : Constants} (G : TrialEinsteinPhysicalGradient c)
    (z : freeSpace) (n : ℕ) (hn : n < 2) :
    iteratedFDeriv ℝ n G.gradient 0 (fun _ => z) = 0 := by
  interval_cases n
  · rw [iteratedFDeriv_zero_apply, G.vacuum]
  · rw [iteratedFDeriv_one_apply, G.linearization, zero_apply]

theorem trialEinsteinTaylorCutoff_gradient {c : Constants} (G : TrialEinsteinPhysicalGradient c)
    (N : ℕ) (z : freeSpace) :
    fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 1)) z =
      trialWeakPhasePair (trialTaylorCutoff G.gradient N z) := by
  rw [trialTaylorCutoff_fderiv_succ (trialEinsteinPhysicalRemainder_analytic c)]
  exact trialTaylorCutoff_postcomp (G := freeSpace →L[ℝ] ℝ)
    (g := fderiv ℝ (trialEinsteinPhysicalRemainder c)) G.analytic trialWeakPhasePair G.agrees N z

set_option backward.isDefEq.respectTransparency false in
theorem trialEinsteinTaylorCutoff_hessian {c : Constants} (G : TrialEinsteinPhysicalGradient c)
    (N : ℕ) (z v w : freeSpace) :
    fderiv ℝ (fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2))) z v w =
      trialWeakPhasePair (trialTaylorCutoff (fderiv ℝ G.gradient) N z v) w := by
  have he : fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2)) =
      trialWeakPhasePair ∘ trialTaylorCutoff G.gradient (N + 1) :=
    funext (trialEinsteinTaylorCutoff_gradient G (N + 1))
  have hd : HasFDerivAt (trialTaylorCutoff G.gradient (N + 1))
      (trialTaylorCutoff (fderiv ℝ G.gradient) N z) z := by
    rw [← trialTaylorCutoff_fderiv_succ G.analytic]
    exact (trialTaylorCutoff_analytic G.gradient (N + 1) z).differentiableAt.hasFDerivAt
  have hP : HasFDerivAt (trialWeakPhasePair : freeSpace → (freeSpace →L[ℝ] ℝ))
      trialWeakPhasePair (trialTaylorCutoff G.gradient (N + 1) z) :=
    ContinuousLinearMap.hasFDerivAt _
  have he' : fderiv ℝ ((trialWeakPhasePair : freeSpace → (freeSpace →L[ℝ] ℝ)) ∘
      trialTaylorCutoff G.gradient (N + 1)) z =
        trialWeakPhasePair.comp (trialTaylorCutoff (fderiv ℝ G.gradient) N z) :=
    (HasFDerivAt.comp (G := freeSpace →L[ℝ] ℝ) (g := trialWeakPhasePair)
      (g' := trialWeakPhasePair) z hP hd).fderiv
  rw [he, he']
  rfl

/-- With one common ball and constant, every scalar Taylor cutoff of
degree at least two has a physical `X₂` gradient of order two, and an
`X₀ × X₀` Hessian of order one. The symmetry used for the weak Hessian
is the symmetry of the same scalar cutoff. -/
theorem trialEinsteinTaylorCutoff_gradient_hessian_bound {c : Constants}
    (G : TrialEinsteinPhysicalGradient c) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) {y : Amp} (hy : X 2 y), xNorm 2 y ≤ r →
      (∃ g : Amp, X 2 g ∧ xNorm 2 g ≤ C * xNorm 2 y ^ 2 ∧ ∀ v : Amp, ∀ hv : X 2 v,
        fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2))
          (trialStrongPoint hy) (trialStrongPoint hv) = 2 * (pairAmp g v).re) ∧
      (∀ v w : Amp, ∀ (hv : X 2 v) (hw : X 2 w),
        |fderiv ℝ (fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2)))
          (trialStrongPoint hy) (trialStrongPoint hv) (trialStrongPoint hw)| ≤
          C * xNorm 2 y * normAmp v * normAmp w) := by
  classical
  obtain ⟨r, C, hr, hC, hG⟩ := trialTaylorCutoff_uniform G.analytic
  obtain ⟨s, D, hs, hD, hH⟩ := trialTaylorCutoff_uniform G.analytic.fderiv
  let K := Real.sqrt (Fintype.card Component) * (2 * C / r ^ 2)
  let L := 2 * D / s
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min (r / 2) (s / 2), max K (2 * L), lt_min (half_pos hr) (half_pos hs),
    (by positivity : 0 < 2 * L).trans_le (le_max_right _ _), ?_⟩
  intro N y hy hsmall
  let z := trialStrongPoint hy
  have hz : ‖z‖ ≤ xNorm 2 y := coordinates_norm_le_xNorm hy
  let A := trialTaylorCutoff G.gradient (N + 1) z
  let T := trialTaylorCutoff (fderiv ℝ G.gradient) N z
  have hA : ‖A‖ ≤ (2 * C / r ^ 2) * xNorm 2 y ^ 2 := by
    refine (hG z 2 (N + 1) (hz.trans (hsmall.trans (min_le_left _ _)))
      (gradientTaylor_normalized G z)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
    gcongr
  have hT : ‖T‖ ≤ L * xNorm 2 y := by
    refine (hH z 1 N (hz.trans (hsmall.trans (min_le_right _ _))) ?_).trans ?_
    · intro n hn
      have hzero : n = 0 := by omega
      subst n
      rw [iteratedFDeriv_zero_apply, G.linearization]
    · dsimp [L]
      rw [pow_one, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * D)) hs.le
  have hg (p : freeSpace) := freeSpace_realize p.property
  choose lift hliftX hlift using hg
  have hPoint (p : freeSpace) : trialStrongPoint (hliftX p) = p := Subtype.ext (hlift p)
  have hstrong (p : freeSpace) : xNorm 2 (lift p) ≤ Real.sqrt (Fintype.card Component) * ‖p‖ := by
    change xNorm 2 (lift p) ≤ Real.sqrt (Fintype.card Component) * ‖(p : Phase)‖
    rw [← hlift p]
    exact xNorm_le_coordinates (hliftX p)
  constructor
  · refine ⟨lift A, hliftX A, ?_, ?_⟩
    · exact (hstrong A).trans ((mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    · intro v hv
      rw [trialEinsteinTaylorCutoff_gradient G]
      change trialWeakPhasePair A (trialStrongPoint hv) = 2 * (pairAmp (lift A) v).re
      exact (congrArg (fun p => trialWeakPhasePair p (trialStrongPoint hv)) (hPoint A).symm).trans
        (trialWeakPhasePair_physical (hliftX A) hv)
  · let U (v : Amp) : Amp := if hv : X 2 v then lift (T (trialStrongPoint hv)) else 0
    have hU (v : Amp) (hv : X 2 v) : X 2 (U v) := by simpa only [U, dite_eq_left hv] using hliftX (T (trialStrongPoint hv))
    have hUe (v : Amp) (hv : X 2 v) : coordinates 2 (U v) = (T (trialStrongPoint hv) : freeSpace) := by
      simpa only [U, dite_eq_left hv] using hlift (T (trialStrongPoint hv))
    have hUp (v w : Amp) (hv : X 2 v) (hw : X 2 w) :
        trialWeakPhasePair (T (trialStrongPoint hv)) (trialStrongPoint hw) =
          2 * (pairAmp (U v) w).re := by
      rw [show U v = lift (T (trialStrongPoint hv)) by simp only [U, dite_eq_left hv]]
      exact (congrArg (fun p => trialWeakPhasePair p (trialStrongPoint hw))
        (hPoint (T (trialStrongPoint hv))).symm).trans
        (trialWeakPhasePair_physical (hliftX _) hw)
    have hUsym (v w : Amp) (hv : X 2 v) (hw : X 2 w) :
        (pairAmp (U v) w).re = (pairAmp (U w) v).re := by
      have hc : ContDiffAt ℝ 2 (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2)) z :=
        (trialTaylorCutoff_analytic _ _ _).contDiffAt
      have he := hc.isSymmSndFDerivAt (by norm_num) (trialStrongPoint hv) (trialStrongPoint hw)
      rw [trialEinsteinTaylorCutoff_hessian G, trialEinsteinTaylorCutoff_hessian G] at he
      change trialWeakPhasePair (T (trialStrongPoint hv)) (trialStrongPoint hw) =
        trialWeakPhasePair (T (trialStrongPoint hw)) (trialStrongPoint hv) at he
      rw [hUp v w hv hw, hUp w v hw hv] at he
      linarith
    have hUn (v : Amp) (hv : X 2 v) : normAmp (U v) ≤ (L * xNorm 2 y) * normAmp v := by
      apply symmetric_X2_bound U (mul_nonneg hL.le (xNorm_nonneg _ _)) ?_ hUsym v hv
      intro w hw
      refine ⟨hU w hw, ?_⟩
      rw [hUe w hw]
      exact (T.le_opNorm (trialStrongPoint hw)).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    intro v w hv hw
    rw [trialEinsteinTaylorCutoff_hessian G, hUp v w hv hw, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hp := (Complex.abs_re_le_norm (pairAmp (U v) w)).trans
      (pair_bound (amplitude_norm_of_X (hU v hv)).1 (amplitude_norm_of_X hw).1)
    calc
      _ ≤ 2 * (normAmp (U v) * normAmp w) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (((L * xNorm 2 y) * normAmp v) * normAmp w) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hUn v hv) (Real.sqrt_nonneg _)) (by norm_num)
      _ ≤ _ := by
        rw [show 2 * (((L * xNorm 2 y) * normAmp v) * normAmp w) =
          (2 * L) * xNorm 2 y * normAmp v * normAmp w by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (xNorm_nonneg _ _)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
