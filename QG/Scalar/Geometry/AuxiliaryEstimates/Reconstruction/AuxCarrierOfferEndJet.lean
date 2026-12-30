import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferFirstAnnular
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFlight
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndMomentumCoefficients
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Spatial end jets of the configuration chart, including its analytic lapse and shift. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Lab QG.Geometry.Hamiltonian

open private EndConfig endConfig endShift endLapse endLapse_zero reducedMetric_endConfig
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge
open private analyticAt_endLapse analyticAt_endShift
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndMomentumCoefficients
open private reducedMetric_zero
  from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

open private norm_axis_eq_one norm_partialD₂_le_iterated_two
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular

set_option maxHeartbeats 1300000

/-- Spatial directional derivative, also for configuration-coordinate vectors. -/
private def endDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space3 → E) (i : Axis) : Space3 → E :=
  fun y => fderiv ℝ f y (axis i)

private theorem endDir_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {x : Space3} (h : ContDiffAt ℝ 2 f x) (i : Axis) :
    ContDiffAt ℝ 1 (endDir f i) x :=
  (ContinuousLinearMap.apply ℝ E (axis i)).contDiff.contDiffAt.comp x
    (h.fderiv_right (by decide))

private theorem endDir_eq_partialD (f : Function3) (i : Axis) :
    endDir f i = partialD f i := rfl

/-- A fixed-slice field and its first two directional spatial derivatives. -/
private def ExteriorJet2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Space3 → E) : Prop :=
  ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ x : Space3, R ≤ ‖x‖ →
    ContDiffAt ℝ 2 f x ∧ ‖f x‖ ≤ B / ‖x‖ ^ k ∧
    (∀ i, ‖endDir f i x‖ ≤ B / ‖x‖ ^ (k+1)) ∧
    ∀ i j, ‖endDir (endDir f i) j x‖ ≤ B / ‖x‖ ^ (k+2)

private theorem norm_second_endDir_le {f : Function3} (hf : ContDiff ℝ 2 f)
    (i j : Axis) (x : Space3) : ‖endDir (endDir f i) j x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
  norm_partialD₂_le_iterated_two f hf i j x

private theorem norm_first_endDir_le {f : Function3} (i : Axis) (x : Space3) :
    ‖endDir f i x‖ ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]
  simpa only [endDir,mul_one] using (fderiv ℝ f x).le_opNorm_of_le (norm_axis_eq_one i).le

private theorem norm_le_endBracket (x : Space3) : ‖x‖ ≤ ScalarModel.bracket x := by
  unfold ScalarModel.bracket
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (1 + ‖x‖ ^ 2)]

private theorem exteriorJet_of_weighted {k : ℕ} {f : Function3}
    (hf : ContDiff ℝ 2 f)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ (k+n) * ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ExteriorJet2 k f := by
  obtain ⟨C₀,h₀⟩ := h 0
  obtain ⟨C₁,h₁⟩ := h 1
  obtain ⟨C₂,h₂⟩ := h 2
  let B := max 0 (max C₀ (max C₁ C₂))
  refine ⟨1,B,le_rfl,le_max_left _ _,?_⟩
  intro x hx
  have hx₀ : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have price (n : ℕ) (C : ℝ) (hC : C ≤ B)
      (h : ‖x‖ ^ (k+n) * ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
      ‖iteratedFDeriv ℝ n f x‖ ≤ B / ‖x‖ ^ (k+n) := by
    apply (le_div_iff₀ (pow_pos hx₀ _)).mpr
    rw [mul_comm]
    exact h.trans hC
  refine ⟨hf.contDiffAt,?_,?_,?_⟩
  · simpa using price 0 C₀ ((le_max_left _ _).trans (le_max_right _ _)) (h₀ x)
  · intro i
    exact (norm_first_endDir_le i x).trans
      (price 1 C₁ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (h₁ x))
  · intro i j
    exact (norm_second_endDir_le hf i j x).trans
      (price 2 C₂ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (h₂ x))

private theorem LabDecays.exteriorJet {k : ℕ} {f : Function3}
    (hf : ContDiff ℝ 2 f) (h : Lab.decays k f) : ExteriorJet2 k f := by
  apply exteriorJet_of_weighted hf
  intro n
  obtain ⟨C,hC⟩ := h n
  refine ⟨C,fun x => ?_⟩
  rw [add_comm k n]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_endBracket x) _) (norm_nonneg _)).trans (hC x)

private theorem rapid_exteriorJet {f : Periodic} (h : Rapid f) (hf : SmoothPeriodic f) (k : ℕ) :
    ExteriorJet2 k (f 0) := by
  obtain ⟨u,hu⟩ := h.trace hf 0 0
  have he : alongCarrier 0 0 f = f 0 := by funext x; simp [alongCarrier]
  have hreg : ContDiff ℝ 2 (f 0) := by
    rw [← he, ← hu]
    exact u.smooth'.of_le (by decide)
  apply exteriorJet_of_weighted hreg
  intro n
  obtain ⟨C,hC⟩ := h.bounds hf 0 (k+n) n
  exact ⟨C, fun x => by simpa only [he] using hC 0 x⟩

private theorem ExteriorJet2.pi {ι : Type*} [Fintype ι] {k : ℕ}
    {f : ι → Function3} (h : ∀ i, ExteriorJet2 k (f i)) :
    ExteriorJet2 k (fun x i => f i x) := by
  classical
  choose R B hR hB hF using h
  let T := 1 + ∑ i, R i
  let C := ∑ i, B i
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hR i))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨T,C,hT,hC,fun x hx => ?_⟩
  have hx₀ : 0 < ‖x‖ := zero_lt_one.trans_le (hT.trans hx)
  have hb (i : ι) : B i ≤ C := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i)
  have hR' (i : ι) : R i ≤ T :=
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hR i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hd (i : ι) := hF i x ((hR' i).trans hx)
  have hg := contDiffAt_pi.mpr (fun i => (hd i).1)
  have hDir (j : Axis) : endDir (fun y i => f i y) j =ᶠ[𝓝 x] (fun y i => endDir (f i) j y) := by
    have hreg : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (f i) y :=
      eventually_all.mpr fun i => ((hd i).1.eventually (by decide)).mono
        fun _ hy => hy.differentiableAt (by decide)
    filter_upwards [hreg] with y hy
    funext i
    simp only [endDir, fderiv_pi hy, ContinuousLinearMap.pi_apply]
  refine ⟨hg, (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_),
    fun j => (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_),
    fun i j => (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun l => ?_)⟩
  · exact (hd i).2.1.trans (div_le_div_of_nonneg_right (hb i) (by positivity))
  · rw [(hDir j).eq_of_nhds]
    exact ((hd i).2.2.1 j).trans (div_le_div_of_nonneg_right (hb i) (by positivity))
  · have he : endDir (endDir (fun y i => f i y) i) j x = fun l => endDir (endDir (f l) i) j x := by
      simp only [endDir]
      rw [(hDir i).fderiv_eq, fderiv_pi
        (fun l => (endDir_contDiffAt (hd l).1 i).differentiableAt one_ne_zero)]
      rfl
    rw [he]
    exact ((hd l).2.2.2 i j).trans (div_le_div_of_nonneg_right (hb l) (by positivity))

private theorem ExteriorJet2.analytic_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Space3 → E} {g : E → ℝ}
    (hf : ExteriorJet2 1 f) (hg : AnalyticAt ℝ g 0) (h0 : g 0 = 0) :
    ExteriorJet2 1 (g ∘ f) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  obtain ⟨L,U,hU,hLip⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  have h₁ : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ g z‖ < ‖fderiv ℝ g 0‖ + 1 :=
    ((hg.fderiv.continuousAt).norm.eventually (gt_mem_nhds (by linarith)))
  have h₂ : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ (fderiv ℝ g) z‖ < ‖fderiv ℝ (fderiv ℝ g) 0‖ + 1 :=
    ((hg.fderiv.fderiv.continuousAt).norm.eventually (gt_mem_nhds (by linarith)))
  have hNear : ∀ᶠ z in 𝓝 (0 : E), z ∈ U ∧ AnalyticAt ℝ g z ∧
      ‖fderiv ℝ g z‖ < ‖fderiv ℝ g 0‖ + 1 ∧
      ‖fderiv ℝ (fderiv ℝ g) z‖ < ‖fderiv ℝ (fderiv ℝ g) 0‖ + 1 := by
    filter_upwards [hU, hg.eventually_analyticAt, h₁,h₂] with z hUz hAz h₁z h₂z
    exact ⟨hUz,hAz,h₁z,h₂z⟩
  obtain ⟨ε,hε,hN⟩ := Metric.mem_nhds_iff.mp hNear
  let D₁ := ‖fderiv ℝ g 0‖ + 1
  let D₂ := ‖fderiv ℝ (fderiv ℝ g) 0‖ + 1
  let C := (L : ℝ) * B + D₁ * B + D₂ * B ^ 2
  let T := max R (B / ε + 1)
  refine ⟨T,C,hR.trans (le_max_left ..),by dsimp [C,D₁,D₂]; positivity,fun x hx => ?_⟩
  obtain ⟨hf₂,hf₀,hf₁,hf₂b⟩ := hf x ((le_max_left _ _).trans hx)
  have hx₁ : 1 ≤ ‖x‖ := hR.trans ((le_max_left _ _).trans hx)
  have hx₀ : 0 < ‖x‖ := zero_lt_one.trans_le hx₁
  have hSmall : ‖f x‖ < ε := by
    have hbig : B / ε + 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
    refine hf₀.trans_lt ?_
    rw [pow_one, div_lt_iff₀ hx₀]
    have h := (div_le_iff₀ hε).mp (show B / ε ≤ ‖x‖ - 1 by linarith)
    nlinarith
  obtain ⟨hfU,hgA,hg₁,hg₂⟩ := hN (mem_ball_zero_iff.mpr hSmall)
  have hComp : ContDiffAt ℝ 2 (g ∘ f) x := hgA.contDiffAt.comp x hf₂
  have hFirst (i : Axis) :
      endDir (g ∘ f) i x = fderiv ℝ g (f x) (endDir f i x) := by
    simp only [endDir, fderiv_comp x hgA.differentiableAt (hf₂.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply]
  have hEnd (i : Axis) : endDir (g ∘ f) i =ᶠ[𝓝 x]
      fun y => fderiv ℝ g (f y) (endDir f i y) := by
    have hAg : ∀ᶠ z in 𝓝 (f x), AnalyticAt ℝ g z := hgA.eventually_analyticAt
    have hAgf : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ g (f y) := hf₂.continuousAt.eventually hAg
    filter_upwards [hAgf,
      (hf₂.eventually (by decide : (2 : ℕ∞ω) ≠ ∞))] with y hgy hfy
    simp only [endDir, fderiv_comp y hgy.differentiableAt (hfy.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply]
  refine ⟨hComp,?_,fun i => ?_, fun i j => ?_⟩
  · have h := hLip.dist_le_mul (f x) hfU 0 (mem_of_mem_nhds hU)
    rw [dist_zero_right, h0, dist_zero_right] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hf₀ (by positivity)).trans
      (by rw [← mul_div_assoc]; gcongr; dsimp [C,D₁,D₂]; linarith only [show 0 ≤ (‖fderiv ℝ g 0‖ + 1) * B + (‖fderiv ℝ (fderiv ℝ g) 0‖ + 1) * B ^ 2 by positivity]))
  · rw [hFirst]
    refine ((fderiv ℝ g (f x)).le_opNorm _).trans
      ((mul_le_mul hg₁.le (hf₁ i) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← mul_div_assoc]
    gcongr
    dsimp [C,D₁,D₂]
    linarith only [show 0 ≤ (L : ℝ) * B + (‖fderiv ℝ (fderiv ℝ g) 0‖ + 1) * B ^ 2 by positivity]
  · have hG := hgA.fderiv.differentiableAt.comp x (hf₂.differentiableAt (by decide))
    have hJ := (endDir_contDiffAt hf₂ i).differentiableAt one_ne_zero
    change ‖fderiv ℝ (endDir (g ∘ f) i) x (axis j)‖ ≤ _
    rw [(hEnd i).fderiv_eq]
    change ‖fderiv ℝ (fun y => (fderiv ℝ g ∘ f) y (endDir f i y)) x (axis j)‖ ≤ _
    rw [fderiv_clm_apply hG hJ,
      fderiv_comp x hgA.fderiv.differentiableAt (hf₂.differentiableAt (by decide))]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    change ‖fderiv ℝ g (f x) (endDir (endDir f i) j x) +
      fderiv ℝ (fderiv ℝ g) (f x) (endDir f j x) (endDir f i x)‖ ≤ _
    have hLinear : ‖fderiv ℝ g (f x) (endDir (endDir f i) j x)‖ ≤
        D₁ * (B / ‖x‖ ^ 3) :=
      ((fderiv ℝ g (f x)).le_opNorm _).trans
        (mul_le_mul hg₁.le (hf₂b i j) (norm_nonneg _) (by positivity))
    have hQuadratic : ‖fderiv ℝ (fderiv ℝ g) (f x) (endDir f j x) (endDir f i x)‖ ≤
        (D₂ * (B / ‖x‖ ^ 2)) * (B / ‖x‖ ^ 2) := by
      apply ((fderiv ℝ (fderiv ℝ g) (f x) (endDir f j x)).le_opNorm _).trans
      apply mul_le_mul _ (hf₁ i) (norm_nonneg _) (by dsimp [D₂]; positivity)
      exact ((fderiv ℝ (fderiv ℝ g) (f x)).le_opNorm _).trans
        (mul_le_mul hg₂.le (hf₁ j) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add hLinear hQuadratic).trans ?_)
    change D₁ * (B / ‖x‖ ^ 3) + (D₂ * (B / ‖x‖ ^ 2)) * (B / ‖x‖ ^ 2) ≤ C / ‖x‖ ^ 3
    have hB₄ : 0 ≤ D₂ * B ^ 2 := by dsimp [D₂]; positivity
    have hPow : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx₁ (by decide)
    calc
      _ = D₁ * B / ‖x‖ ^ 3 + D₂ * B ^ 2 / ‖x‖ ^ 4 := by field_simp
      _ ≤ D₁ * B / ‖x‖ ^ 3 + D₂ * B ^ 2 / ‖x‖ ^ 3 :=
        add_le_add_right (div_le_div_of_nonneg_left hB₄ (pow_pos hx₀ _) hPow) _
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith only [show 0 ≤ (L : ℝ) * B by positivity]

private theorem flight_metricJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (i j : Index) :
    ExteriorJet2 1 (fun x => Z.1 (t,x) i j - flat4 i j) := by
  apply LabDecays.exteriorJet _ (h.endMetric t ht i j)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (((h.metric (t,x) ht i j 2).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).sub contDiffAt_const)

private theorem flight_scalarJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) :
    ExteriorJet2 1 (fun x => Z.2 (t,x)) := by
  apply LabDecays.exteriorJet _ (h.matter t ht).1
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (h.scalar (t,x) ht 2).comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem flight_configJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) :
    ExteriorJet2 1 (fun x => endConfig Z (t,x)) := by
  apply ExteriorJet2.pi
  intro j
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact flight_metricJet h ht i j
  · exact flight_scalarJet h ht

private theorem flight_lapseJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) :
    ExteriorJet2 1 (fun x => (offerDensityValues Z (t,x)).lapseCorrection) := by
  have hJet := (flight_configJet h ht).analytic_comp
    (g := fun z => endLapse z - 1) (analyticAt_endLapse.fun_sub analyticAt_const)
    (by rw [endLapse_zero, sub_self])
  convert hJet using 1
  funext x
  simp only [offerDensityValues, Function.comp_apply, endLapse, reducedMetric_endConfig]

private theorem flight_shiftJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (i : Axis) :
    ExteriorJet2 1 (fun x => (offerDensityValues Z (t,x)).shift i) := by
  have hFlat : endShift i 0 = 0 := by
    change ∑ j : Axis, (spatialBlock (reducedMetric 0))⁻¹ i j * reducedMetric 0 0 j.succ = 0
    simp [reducedMetric_zero, assemble]
  have hJet := (flight_configJet h ht).analytic_comp (analyticAt_endShift i) hFlat
  convert hJet using 1
  funext x
  simp only [offerDensityValues, Function.comp_apply, endShift, reducedMetric_endConfig]

/-- The first spatial jet, with both estimates using the same constant. -/
private def ExteriorJet1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Space3 → E) : Prop :=
  ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ x : Space3, R ≤ ‖x‖ →
    DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ B / ‖x‖ ^ k ∧
    ∀ i, ‖endDir f i x‖ ≤ B / ‖x‖ ^ (k+1)

private theorem ExteriorJet2.first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : Space3 → E} (hf : ExteriorJet2 k f) : ExteriorJet1 k f := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  exact ⟨R,B,hR,hB,fun x hx => ⟨(hf x hx).1.differentiableAt (by decide),
    (hf x hx).2.1,(hf x hx).2.2.1⟩⟩

private theorem ExteriorJet2.derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : Space3 → E} (hf : ExteriorJet2 k f) (i : Axis) :
    ExteriorJet1 (k+1) (endDir f i) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  exact ⟨R,B,hR,hB,fun x hx => ⟨(endDir_contDiffAt (hf x hx).1 i).differentiableAt one_ne_zero,
    (hf x hx).2.2.1 i,(hf x hx).2.2.2 i⟩⟩

private theorem ExteriorJet1.pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : ι → Space3 → E} (h : ∀ i, ExteriorJet1 k (f i)) :
    ExteriorJet1 k (fun x i => f i x) := by
  classical
  choose R B hR hB hF using h
  let T := 1 + ∑ i, R i
  let C := ∑ i, B i
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hR i))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨T,C,hT,hC,fun x hx => ?_⟩
  have hb (i : ι) : B i ≤ C := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i)
  have hR' (i : ι) : R i ≤ T :=
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hR i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hd (i : ι) := hF i x ((hR' i).trans hx)
  have hx₀ : 0 < ‖x‖ := zero_lt_one.trans_le (hT.trans hx)
  refine ⟨differentiableAt_pi.mpr (fun i => (hd i).1),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_), fun j => ?_⟩
  · exact (hd i).2.1.trans (div_le_div_of_nonneg_right (hb i) (by positivity))
  · simp only [endDir, fderiv_pi (fun i => (hd i).1)]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact ((hd i).2.2 j).trans (div_le_div_of_nonneg_right (hb i) (by positivity))

private theorem ExteriorJet1.prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : Space3 → E} {g : Space3 → F}
    (hf : ExteriorJet1 k f) (hg : ExteriorJet1 k g) :
    ExteriorJet1 k (fun x => (f x,g x)) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  obtain ⟨S,C,_,hC,hg⟩ := hg
  refine ⟨max R S,max B C,hR.trans (le_max_left _ _),hB.trans (le_max_left _ _),fun x hx => ?_⟩
  obtain ⟨hf,hf₀,hf₁⟩ := hf x ((le_max_left _ _).trans hx)
  obtain ⟨hg,hg₀,hg₁⟩ := hg x ((le_max_right _ _).trans hx)
  have h (n : ℕ) {a b : ℝ} (ha : a ≤ B / ‖x‖ ^ n) (hb : b ≤ C / ‖x‖ ^ n) :
      max a b ≤ max B C / ‖x‖ ^ n :=
    max_le (ha.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  refine ⟨hf.prodMk hg,h k hf₀ hg₀,fun i => ?_⟩
  rw [endDir, (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply]
  exact h (k+1) (hf₁ i) (hg₁ i)

private theorem ExteriorJet1.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f g : Space3 → E} (hf : ExteriorJet1 k f) (hg : ExteriorJet1 k g) :
    ExteriorJet1 k (fun x => f x + g x) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  obtain ⟨S,C,_,hC,hg⟩ := hg
  refine ⟨max R S,B+C,hR.trans (le_max_left _ _),add_nonneg hB hC,fun x hx => ?_⟩
  obtain ⟨hf,hf₀,hf₁⟩ := hf x ((le_max_left _ _).trans hx)
  obtain ⟨hg,hg₀,hg₁⟩ := hg x ((le_max_right _ _).trans hx)
  refine ⟨hf.add hg,(norm_add_le _ _).trans ((add_le_add hf₀ hg₀).trans_eq (add_div ..).symm),fun i => ?_⟩
  rw [endDir, fderiv_fun_add hf hg, add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hf₁ i) (hg₁ i)).trans_eq (add_div ..).symm)

private theorem ExteriorJet1.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : Space3 → E} (hf : ExteriorJet1 k f) (a : ℝ) :
    ExteriorJet1 k (fun x => a • f x) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  refine ⟨R,‖a‖*B,hR,mul_nonneg (norm_nonneg _) hB,fun x hx => ?_⟩
  obtain ⟨hf,hf₀,hf₁⟩ := hf x hx
  have h (n : ℕ) {u : E} (hu : ‖u‖ ≤ B / ‖x‖ ^ n) :
      ‖a • u‖ ≤ ‖a‖*B / ‖x‖ ^ n := by
    rw [norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  refine ⟨hf.const_smul a,h k hf₀, fun i => ?_⟩
  change ‖fderiv ℝ (a • f) x (axis i)‖ ≤ _
  rw [(hf.hasFDerivAt.const_smul a).fderiv, smul_apply]
  exact h (k+1) (hf₁ i)

private theorem exteriorJet1_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ExteriorJet1 k (fun _ => (0 : E)) := by
  refine ⟨1,0,le_rfl,le_rfl,fun x _ => ⟨differentiableAt_const 0,?_,fun i => ?_⟩⟩
  · simp
  · simp [endDir]

private theorem flight_offerMetricJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (i j : Axis) :
    ExteriorJet2 1 (fun x => (offerDensityValues Z (t,x)).metric i j - (1 : Mat3) i j) := by
  exact flight_metricJet h ht i.succ j.succ

private theorem flight_offerValueJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) :
    ExteriorJet1 1 (fun x => densityValuePerturbation (offerDensityValues Z (t,x))) := by
  exact (ExteriorJet1.pi fun i => ExteriorJet1.pi fun j =>
    (flight_offerMetricJet h ht i j).first).prod
      ((flight_lapseJet h ht).first.prod (ExteriorJet1.pi fun i => (flight_shiftJet h ht i).first))

private theorem flight_offerRateJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) (i : RateIndex) :
    ExteriorJet1 2 (fun x => (offerDensityRates c Z (t,x)).entry i) := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · have he : endDir (fun x => (offerDensityValues Z (t,x)).metric i j - (1 : Mat3) i j) k =
        fun x => (offerDensityRates c Z (t,x)).metricGrad k i j := by
      funext x
      rw [endDir, fderiv_sub_const]
      exact hOld.jets.metric x k i j
    change ExteriorJet1 2 (fun x => (offerDensityRates c Z (t,x)).metricGrad k i j)
    rw [← he]
    exact (flight_offerMetricJet h ht i j).derivative k
  · exact (LabDecays.exteriorJet (hOld.momentum i j) (h.endMomentum t ht i j)).first
  · exact (LabDecays.exteriorJet hOld.scalarMomentum (h.matter t ht).2).first
  · convert (flight_scalarJet h ht).derivative i using 1
    exact funext fun x => (hOld.jets.scalar x i).symm
  · convert (flight_lapseJet h ht).derivative i using 1
    exact funext fun x => (hOld.jets.lapse x i).symm
  · convert (flight_shiftJet h ht j).derivative i using 1
    exact funext fun x => (hOld.jets.shift x i j).symm

private theorem restart_offerRateJet {c : Constants} {S ξ : ℝ} {v : CarrierData}
    (hv : RestartInput S ξ v) (i : RateIndex) :
    ExteriorJet1 2 (fun x => (restartFreeRateIncrement c v x).entry i) := by
  have hq (j : Component) := rapid_exteriorJet (hv.2 j).1 (v.regular j).1 1
  have hp (j : Component) := rapid_exteriorJet (hv.2 j).2 (v.regular j).2 2
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact ((hq (tt i j)).derivative k).smul c.kappa
  · exact (hp (tt i j)).first.smul c.kappa⁻¹
  · exact (hp sc).first
  · exact (hq sc).derivative i
  · exact exteriorJet1_zero 2
  · exact exteriorJet1_zero 2

private theorem flight_restartValueJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t S ξ : ℝ} {v : CarrierData} (h : Lab.Flight c Z I q) (ht : t ∈ I)
    (hv : RestartInput S ξ v) :
    ExteriorJet1 1 (fun x => densityValuePerturbation
      ((offerDensityValues Z (t,x)).shiftBy (restartFreeValueIncrement c v x) 1)) := by
  let free : Space3 → ValueCoordinates := fun x => (fun i j => c.kappa * v.q (tt i j) 0 x, 0, 0)
  have hFree : ExteriorJet1 1 free :=
    (ExteriorJet1.pi fun i => ExteriorJet1.pi fun j =>
      (rapid_exteriorJet (hv.2 (tt i j)).1 (v.regular (tt i j)).1 1).first.smul c.kappa).prod
        (exteriorJet1_zero 1)
  have he : (fun x => densityValuePerturbation
      ((offerDensityValues Z (t,x)).shiftBy (restartFreeValueIncrement c v x) 1)) =
      fun x => densityValuePerturbation (offerDensityValues Z (t,x)) + free x := by
    funext x
    ext i j
    · simp only [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement,
        Matrix.add_apply, one_smul, Matrix.of_apply, Prod.fst_add, Pi.add_apply, free]
      ring
    · simp [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement, free]
    · simp [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement, free]
  rw [he]
  exact (flight_offerValueJet h ht).add hFree

private theorem flight_restartRateJet {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t S ξ : ℝ} {v : CarrierData} (h : Lab.Flight c Z I q) (ht : t ∈ I)
    (hv : RestartInput S ξ v)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) (i : RateIndex) :
    ExteriorJet1 2 (fun x =>
      ((offerDensityRates c Z (t,x)).shiftBy (restartFreeRateIncrement c v x) 1).entry i) := by
  simpa only [DensityRates.entry_shiftBy, one_mul] using
    (flight_offerRateJet h ht hOld i).add (restart_offerRateJet (c := c) hv i)

private def FirstJetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space3 → E) (x : Space3) (C : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ C ∧ ∀ i : Axis, ‖endDir f i x‖ ≤ C

private theorem FirstJetBound.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {x : Space3} {C D : ℝ} (hf : FirstJetBound f x C) (h : C ≤ D) :
    FirstJetBound f x D :=
  ⟨hf.1,hf.2.1.trans h,fun i => (hf.2.2 i).trans h⟩

private theorem FirstJetBound.apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → ι → E} {x : Space3} {C : ℝ} (hf : FirstJetBound f x C) (j : ι) :
    FirstJetBound (fun y => f y j) x C := by
  let p : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
  have h := p.hasFDerivAt.comp x hf.1.hasFDerivAt
  refine ⟨h.differentiableAt,(norm_le_pi_norm (f x) j).trans hf.2.1,fun i => ?_⟩
  change ‖fderiv ℝ (p ∘ f) x (axis i)‖ ≤ _
  rw [h.fderiv]
  exact (norm_le_pi_norm (endDir f i x) j).trans (hf.2.2 i)

private theorem ExteriorJet1.dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : m ≤ 1) {f : Space3 → E} (hf : ExteriorJet1 (m+1) f) :
    ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ (r : ℝ) (x : Space3), R ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      FirstJetBound (fun y => r ^ m • f (r • y)) x (B / r) := by
  obtain ⟨R,B,hR,hB,hf⟩ := hf
  refine ⟨2*R,8*B,by linarith,by positivity,fun r x hr hx => ?_⟩
  have hr₀ : 0 < r := by linarith
  have hHalf : r / 2 ≤ ‖r • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr₀.le]
    nlinarith only [mul_le_mul_of_nonneg_left hx hr₀.le]
  obtain ⟨hf,hf₀,hf₁⟩ := hf (r • x) ((show R ≤ r / 2 by linarith).trans hHalf)
  have hPower (n : ℕ) (hn : n ≤ 2) :
      r ^ n * (B / ‖r • x‖ ^ (n+1)) ≤ 8 * B / r := by
    calc
      _ ≤ r ^ n * (B / (r / 2) ^ (n+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left hB (by positivity)
        exact pow_le_pow_left₀ (by positivity) hHalf _
      _ = 2 ^ (n+1) * B / r := by
        rw [div_pow, div_div_eq_mul_div, pow_succ r]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hr₀.le
        exact mul_le_mul_of_nonneg_right (by
          calc
            (2 : ℝ) ^ (n+1) ≤ 2 ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 8 := by norm_num) hB
  let T : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have h := (hf.hasFDerivAt.comp x T.hasFDerivAt).const_smul (r ^ m)
  refine ⟨h.differentiableAt,?_,fun i => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hf₀ (by positivity)).trans (hPower m (by omega))
  · have hd : fderiv ℝ (fun y => r ^ m • f (r • y)) x =
        r ^ m • (fderiv ℝ f (r • x)).comp T := h.fderiv
    rw [endDir, hd, smul_apply, ContinuousLinearMap.comp_apply]
    change ‖r ^ m • fderiv ℝ f (r • x) (r • axis i)‖ ≤ _
    rw [map_smul, ← mul_smul, ← pow_succ, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hf₁ i) (by positivity)).trans (hPower (m+1) (by omega))

/-- The fixed old slice of an asymptotically flat flight and its free-added
offer background have the inverse-distance scaled first-jet envelope.
The constants are uniform in the dilation and the exterior point. -/
theorem exists_reopenedOffer_annularBackground {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : Development} {I : Set ℝ} {q : ScalarModel.Four}
    (hFlight : Lab.Flight c Z I q) (ht : t ∈ I) (hv : RestartInput S ξ v)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) :
    ∃ Rback B₀ : ℝ, 1 ≤ Rback ∧ 0 ≤ B₀ ∧
      ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
        ReopenedOfferAnnularBackground c v Z t r x (B₀ / r) := by
  let V : Bool → Space3 → ValueCoordinates
    | false => fun y => densityValuePerturbation (offerDensityValues Z (t,y))
    | true => fun y => densityValuePerturbation
        ((offerDensityValues Z (t,y)).shiftBy (restartFreeValueIncrement c v y) 1)
  let D : Bool → Space3 → DensityRates
    | false => fun y => offerDensityRates c Z (t,y)
    | true => fun y => (offerDensityRates c Z (t,y)).shiftBy (restartFreeRateIncrement c v y) 1
  have hV (b : Bool) : ExteriorJet1 1 (V b) := by
    cases b
    · exact flight_offerValueJet hFlight ht
    · exact flight_restartValueJet hFlight ht hv
  have hD (b : Bool) (i : RateIndex) : ExteriorJet1 2 (fun y => (D b y).entry i) := by
    cases b
    · exact flight_offerRateJet hFlight ht hOld i
    · exact flight_restartRateJet hFlight ht hv hOld i
  obtain ⟨RV,BV,hRV,hBV,hValue⟩ :=
    (ExteriorJet1.pi hV).dilate (m := 0) (by decide)
  obtain ⟨RD,BD,_,hBD,hRate⟩ :=
    (ExteriorJet1.pi fun b => ExteriorJet1.pi (hD b)).dilate (m := 1) (by decide)
  refine ⟨max RV RD,max BV BD,hRV.trans (le_max_left _ _),hBV.trans (le_max_left _ _), fun r x hr hx => ?_⟩
  have hr₀ : 0 ≤ r := (zero_le_one.trans hRV).trans ((le_max_left _ _).trans hr)
  have hV' (b : Bool) : FirstJetBound (fun y => V b (r • y)) x (max BV BD / r) := by
    have h := ((hValue r x ((le_max_left _ _).trans hr) hx).apply b).mono
      (div_le_div_of_nonneg_right (le_max_left BV BD) hr₀)
    simpa only [pow_zero, one_smul] using h
  have hD' (b : Bool) (i : RateIndex) :
      FirstJetBound (fun y => (scaleRates r (D b (r • y))).entry i) x (max BV BD / r) := by
    have h := (((hRate r x ((le_max_right _ _).trans hr) hx).apply b).apply i).mono
      (div_le_div_of_nonneg_right (le_max_right BV BD) hr₀)
    simpa only [pow_one, Pi.smul_apply, smul_eq_mul, DensityRates.entry_scaleRates] using h
  unfold ReopenedOfferAnnularBackground
  constructor
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hV' false
    · exact hV' true
  · intro d hd i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact hD' false i
    · exact hD' true i

end QG.Scalar.Geometry.AuxiliaryPrice
