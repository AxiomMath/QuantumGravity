import QG.Scalar.Geometry.Dirichlet.SpatialGenerator
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Conservation of the physical flux on actual solved trajectories. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- The component of the unit radial vector, defined by total division. -/
def fluxWeight (j : Axis) (k : Space3) : ℝ := k j / ‖k‖

private theorem fluxWeight_measurable (j : Axis) : Measurable (fluxWeight j) := by
  unfold fluxWeight
  fun_prop

private theorem fluxWeight_bound (j : Axis) (k : Space3) : |fluxWeight j k| ≤ 1 := by
  rw [fluxWeight, abs_div, abs_of_nonneg (norm_nonneg _)]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j

private theorem fluxWeight_times_norm (j : Axis) (k : Space3) :
    fluxWeight j k * ‖k‖ = k j := by
  by_cases hk : ‖k‖ = 0
  · have hzero : k = 0 := norm_eq_zero.mp hk
    simp [hzero, fluxWeight]
  · exact div_mul_cancel₀ _ hk

/-- Bounded multiplication by the corresponding component of the flux weight. -/
def fluxAmp (j : Axis) (u : Amp) : Amp := weightedAmp u (fluxWeight j)

private theorem xWeight_zero (u : Amp) : xWeight 0 u = u := by
  funext k
  simp [xWeight, weightedAmp]

/-- The flux multiplier is contractive at every energy order. -/
theorem fluxAmp_bound (j : Axis) {m : ℕ} {u : Amp} (hu : X m u) :
    X m (fluxAmp j u) ∧ xNorm m (fluxAmp j u) ≤ xNorm m u := by
  have h (k : Space3) : |fluxWeight j k| ≤ 1 * bracket k ^ 0 := by
    simpa only [pow_zero, mul_one] using fluxWeight_bound j k
  have hx : X 0 (xWeight m u) := by simpa only [X, xWeight_zero] using hu
  have he : xWeight m (fluxAmp j u) = weightedAmp (xWeight m u) (fluxWeight j) := by
    funext k
    exact smul_comm _ _ _
  simpa only [X, xNorm, he, xWeight_zero, one_mul] using
    weighted_amplitude_of_X hx (fluxWeight_measurable j) h

private theorem fluxAmp_X0 (j : Axis) {u : Amp} (hu : X 0 u) : X 0 (fluxAmp j u) :=
  (fluxAmp_bound j hu).1

private theorem fluxAmp_vectorField (j : Axis) (u : Amp) :
    fluxAmp j (vectorField u) = spatialAxis j u := by
  funext k a
  simp only [fluxAmp, weightedAmp, vectorField, spatialAxis, Pi.smul_apply, Complex.real_smul]
  have h : (fluxWeight j k : ℂ) * (‖k‖ : ℂ) = (k j : ℂ) := by
    exact_mod_cast fluxWeight_times_norm j k
  calc
    _ = -Complex.I * ((fluxWeight j k : ℂ) * (‖k‖ : ℂ)) * u k a := by ring
    _ = _ := by rw [h]

private theorem vectorField_fluxAmp (j : Axis) (u : Amp) :
    vectorField (fluxAmp j u) = spatialAxis j u := by
  rw [← fluxAmp_vectorField]
  funext k a
  simp only [fluxAmp, weightedAmp, vectorField, Pi.smul_apply, Complex.real_smul]
  ring

private theorem pair_fluxAmp_swap (j : Axis) (u v : Amp) :
    pairAmp (fluxAmp j u) v = pairAmp u (fluxAmp j v) := by
  apply integral_congr_ae
  exact .of_forall fun k => Finset.sum_congr rfl fun a _ => by
    simp only [fluxAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring

private theorem spatialAxis_pair_skew (j : Axis) (u v : Amp) :
    (pairAmp u (spatialAxis j v)).re = -(pairAmp v (spatialAxis j u)).re := by
  rw [← fluxAmp_vectorField j v, ← pair_fluxAmp_swap, vectorField_pair_skew, vectorField_fluxAmp]

private theorem flux_eq_pair (j : Axis) {u : Amp} (hu : X 0 u) :
    flux u j = (pairAmp (fluxAmp j u) u).re := by
  have hAmp : Amplitude u := by simpa only [X, xWeight_zero] using hu
  have hweighted : Amplitude (fluxAmp j u) := by simpa only [X, xWeight_zero] using fluxAmp_X0 j hu
  have hsq : Integrable (sq u) :=
    integrable_finsetSum _ fun i _ => (hAmp.1 i).integrable_norm_pow (by decide)
  have hterm (i : Axis) : Integrable (fun k => fluxWeight i k * sq u k) := by
    refine hsq.mono ((fluxWeight_measurable i).aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
    exact .of_forall fun k => by
      rw [norm_mul, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (fluxWeight_bound i k) (norm_nonneg (sq u k))
  have heval (i : Axis) (k : Space3) :
      ((sq u k / ‖k‖) • k) i = fluxWeight i k * sq u k := by
    simp only [PiLp.smul_apply, smul_eq_mul, fluxWeight, div_eq_mul_inv]
    ring
  have hi (i : Axis) : Integrable (fun k => ((sq u k / ‖k‖) • k) i) :=
    (hterm i).congr (.of_forall fun k => (heval i k).symm)
  have hflux : flux u j = ∫ k, fluxWeight j k * sq u k := by
    change (∫ k, (sq u k / ‖k‖) • k) j = _
    rw [eval_integral_piLp hi j]
    exact integral_congr_ae (.of_forall (heval j))
  have hre : (∫ k, (∑ a, conj (fluxAmp j u k a) * u k a).re) = (pairAmp (fluxAmp j u) u).re :=
    integral_re (Boson.amplitude_integrable hweighted hAmp)
  rw [hflux, ← hre]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change fluxWeight j k * sq u k = (∑ a, conj (fluxAmp j u k a) * u k a).re
  rw [Complex.re_sum, ScalarModel.sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [fluxAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.conj_mul', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← Complex.ofReal_pow]

private theorem coordinates_zero_ae {u : Amp} (hu : X 0 u) (i : Component) :
    ⇑(coordinates 0 u i) =ᵐ[volume] fun k => u k i := by
  simp only [coordinates, dite_eq_left (hu.1 i)]
  simpa only [xWeight_zero] using (hu.1 i).coeFn_toLp

private def fluxWeightLp (j : Axis) : Lp ℝ ∞ (volume : Measure Space3) :=
  (memLp_top_of_bound (fluxWeight_measurable j).aestronglyMeasurable 1
    (.of_forall (fluxWeight_bound j))).toLp (fluxWeight j)

private theorem fluxWeightLp_ae (j : Axis) : ⇑(fluxWeightLp j) =ᵐ[volume] fluxWeight j :=
  (memLp_top_of_bound (fluxWeight_measurable j).aestronglyMeasurable 1
    (.of_forall (fluxWeight_bound j))).coeFn_toLp

private def fluxMap (j : Axis) : Phase →L[ℝ] Phase :=
  let M := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2 (fluxWeightLp j)
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem fluxMap_coordinates (j : Axis) {u : Amp} (hu : X 0 u) :
    fluxMap j (coordinates 0 u) = coordinates 0 (fluxAmp j u) := by
  funext i
  have hm : ⇑(fluxMap j (coordinates 0 u) i) =ᵐ[volume]
      fun k => fluxWeightLp j k • coordinates 0 u i k :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (fluxWeightLp j) (coordinates 0 u i)
  apply Lp.ext
  filter_upwards [hm, fluxWeightLp_ae j, coordinates_zero_ae hu i,
    coordinates_zero_ae (fluxAmp_X0 j hu) i] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

private theorem phase_pair_zero {u v : Amp} (hu : X 0 u) (hv : X 0 v) :
    ⟪phaseEquiv.symm (coordinates 0 u), phaseEquiv.symm (coordinates 0 v)⟫_ℝ =
      (pairAmp u v).re := by
  let a := phaseEquiv.symm (coordinates 0 u)
  let b := phaseEquiv.symm (coordinates 0 v)
  let f (i : Component) (k : Space3) := ⟪a i k, b i k⟫_ℂ
  have hi (i : Component) : Integrable (f i) := L2.integrable_inner (a i) (b i)
  change ⟪a, b⟫_ℝ = _
  rw [PiLp.inner_apply]
  calc
    (∑ i, ⟪a i, b i⟫_ℝ) = ∑ i, (∫ k, f i k).re := by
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
      filter_upwards [ae_all_iff.mpr (coordinates_zero_ae hu),
        ae_all_iff.mpr (coordinates_zero_ae hv)] with k hk hl
      apply Finset.sum_congr rfl
      intro i _
      change ⟪coordinates 0 u i k, coordinates 0 v i k⟫_ℂ = _
      rw [hk i, hl i, RCLike.inner_apply']

private theorem translation_pair_zero {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {u : Amp} (hu : inBall G.radius u) (hs : SmoothEnergy u) (j : Axis) :
    (pairAmp (G.grad u) (spatialAxis j u)).re = 0 := by
  let orbit := fun t : ℝ => DS.translate (t • axis j) u
  have huB : inBall B.radius u := ⟨hu.1, hu.2.trans_le G.subset⟩
  have hO : orbit 0 = u := by
    funext k
    simp [orbit, DS.translate, cis]
  have hdiff : HasFDerivAt B.e (fderiv ℝ B.e (coordinates 2 u)) (coordinates 2 u) :=
    (G.energy_analytic hu).differentiableAt.hasFDerivAt
  obtain ⟨hx, ht⟩ := spatialAxis_smooth 2 j hs
  have hd : HasDerivAt (fun t => B.E (orbit t))
      (fderiv ℝ B.e (coordinates 2 u) (coordinates 2 (spatialAxis j u))) 0 :=
    hdiff.comp_hasDerivAt_of_eq 0 ht (congrArg (coordinates 2) hO).symm
  have hc : (fun t => B.E (orbit t)) = fun _ : ℝ => B.E u := by
    funext t
    simpa only [orbit, neg_neg] using B.energy_translate huB (-(t • axis j))
  rw [hc] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (B.E u))
  rw [G.slope_eq hu hx] at hz
  linarith

/-- The three components of the canonical flux are constant throughout
the advertised interval of a solved trajectory. -/
theorem solves_flux_conserved {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {r T : ℝ} {y : Amp} {f : ℝ → Amp} (hr : r ≤ G.radius)
    (hf : solves r G.grad y f T) {t : ℝ} (ht : |t| ≤ T) : flux (f t) = flux y := by
  have ht' : t ∈ Set.Icc (-T) T := abs_le.mp ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  ext j
  let E := fun s : ℝ => flux (f s) j
  let A := phaseEquiv.symm.toContinuousLinearMap
  let M := A ∘L fluxMap j
  let P := fun s : ℝ => coordinates 0 (f s)
  have hrep (s : ℝ) (hs : s ∈ Set.Icc (-T) T) : E s = ⟪M (P s), A (P s)⟫_ℝ := by
    have hu := (hf.2 s hs).2.1 0
    change flux (f s) j =
      ⟪phaseEquiv.symm (fluxMap j (coordinates 0 (f s))), phaseEquiv.symm (coordinates 0 (f s))⟫_ℝ
    rw [fluxMap_coordinates j hu, phase_pair_zero (fluxAmp_X0 j hu) hu, flux_eq_pair j hu]
  have hzero (s : ℝ) (hs : s ∈ Set.Icc (-T) T) : HasDerivWithinAt E 0 (Set.Icc (-T) T) s := by
    let u := f s
    let v := G.grad u
    let g := vectorField v
    have hu : X 0 u := (hf.2 s hs).2.1 0
    have huBall : inBall G.radius u := ⟨(hf.2 s hs).1.1, (hf.2 s hs).1.2.trans_le hr⟩
    have hg : X 0 g := vectorField_X0 (G.grad_X u)
    have hd : HasDerivAt P (coordinates 0 g) s := solves_coordinates_hasDerivAt hf 0 s hs
    have hm : HasDerivAt (fun z => M (P z)) (M (coordinates 0 g)) s :=
      M.hasFDerivAt.comp_hasDerivAt s hd
    have ha : HasDerivAt (fun z => A (P z)) (A (coordinates 0 g)) s :=
      A.hasFDerivAt.comp_hasDerivAt s hd
    have hD := hm.inner ℝ ha
    have hz : ⟪M (P s), A (coordinates 0 g)⟫_ℝ + ⟪M (coordinates 0 g), A (P s)⟫_ℝ = 0 := by
      change ⟪phaseEquiv.symm (fluxMap j (coordinates 0 u)), phaseEquiv.symm (coordinates 0 g)⟫_ℝ +
        ⟪phaseEquiv.symm (fluxMap j (coordinates 0 g)), phaseEquiv.symm (coordinates 0 u)⟫_ℝ = 0
      have ht0 : (pairAmp v (spatialAxis j u)).re = 0 :=
        translation_pair_zero G huBall (hf.2 s hs).2.1 j
      have hmAxis : fluxAmp j g = spatialAxis j v := fluxAmp_vectorField j v
      rw [fluxMap_coordinates j hu, fluxMap_coordinates j hg,
        phase_pair_zero (fluxAmp_X0 j hu) hg, phase_pair_zero (fluxAmp_X0 j hg) hu,
        pair_fluxAmp_swap j u g, hmAxis, pair_re_swap (spatialAxis j v) u,
        spatialAxis_pair_skew j u v, ht0]
      simp
    rw [hz] at hD
    exact hD.hasDerivWithinAt.congr_of_mem hrep hs
  have hn :=
    (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f' := fun _ => 0) hzero (fun _ _ => by simp) h0 ht'
  have he : E t = E 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _)))
  have hy : flux (f 0) = flux y := by
    apply integral_congr_ae
    filter_upwards [hf.1] with k hk
    simp only [ScalarModel.sq, hk]
  exact he.trans (congrArg (fun p : Space3 => p j) hy)

end QG.Scalar.Geometry.Dirichlet
