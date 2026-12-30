import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierFullRelativeForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMatrixStabilityPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedResidualOnChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffDerivativeComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutDerivative

/-! Uniform ordinary cylinder comparison of the actual reached cutoff
orbits and their actual time derivatives on the same signed dates. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice
open private cylinderStateCut cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private cylinderCutDerivative_eq_of_fixed from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference

/-- The reached estimates of one projected trajectory at one interior
date. The configuration and rates use the original common entrance. -/
structure CarrierReachedCutoffAt {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (S Q : ℝ) (n : ℕ) (B₀ : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ) : Prop where
  flow : HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t
  real : (u t).FourierReal
  symmetric : (u t).MetricSymmetric
  support : ∀ b, cylinderCut n (u t b) = u t b
  timeRows : (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u t)) b k‖) ≤ 1 / 2
  rateCap : Real.sqrt (carrierSymmetricEnergySq (S^(-1/2000 : ℝ)) 5 n
    (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u t)))
    (fun k => u t (.inr k))) ≤ S^(1/100 : ℝ) * weakScale S
  configurationCap : B₀ * weakScale S^2 + carrierReachedConfigurationHigh
    (S^(-1/2000 : ℝ)) 5 n (u t) ≤ S^(1/100 : ℝ) * weakScale S^2

private theorem uniform_limit_of_uniformCauchySeqOn {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {D : Set ℝ} {u : ℕ → ℝ → E} (h : UniformCauchySeqOn u atTop D) :
    ∃ w, TendstoUniformlyOn u w atTop D := by
  classical
  choose w hw using fun t => show ∃ w : E, t ∈ D → Tendsto (fun n => u n t) atTop (𝓝 w) from by
    by_cases ht : t ∈ D
    · obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq ht)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  exact ⟨w,h.tendstoUniformlyOn_of_tendsto hw⟩

private theorem cutoff_inv_tendsto_zero : Tendsto
    (fun n : ℕ => (1+(n : ℝ)^2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
/-- On every closed signed subinterval, the actual reached cutoff
solutions and their compressed time derivatives tend uniformly in
ordinary cylindrical L² to one uncut state and one uncut rate. The
initial data and the order-ten reserve are the original ones. -/
theorem eventually_carrierReachedCutoff_uniform_limits_of_entrance_reserve {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {Rinit : ℝ} (hRinit : 1 ≤ Rinit)
    {ρ : ℝ} (_hρ : 0 < ρ) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
      ∃ H V : ℝ≥0∞, H < ∞ ∧ V < ∞ ∧
      ∀ {B₀ : ℝ}, 0 ≤ B₀ → ∀ (a : ReducedComponent → HarmonicLp 1)
      (v₀ : ReducedRate → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let D := Icc (-ρ) ρ
      (∀ j, ‖a j‖ ≤ Rinit*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B₀*μ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ᶠ n : ℕ in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t) →
      ∃ w v : ℝ → CylinderReducedState,
        TendstoUniformlyOn u w atTop D ∧
        TendstoUniformlyOn (fun n t => cylinderCompressedField P M 2 n Q a (u n t)) v atTop D ∧
        (∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l ξ =>
            cylinderCompressedField P M 2 n Q a (u n t) b (l,ξ))) 2 phaseFrequencyMeasure ≤ V) := by
  obtain ⟨δ₀,hδ₀,hMatrix⟩ := exists_carrierFullMatrix_stability_prices P M 2 (by decide)
  obtain ⟨δ₁,hδ₁,hForcing⟩ := exists_norm_carrierFullCutoffForcing_le P M 2 (by decide)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) hRinit hδ
  have hRes := eventually_carrierReachedResidual_prices_of_entrance_reserve P M (s := 2) (by decide) hRinit
  obtain ⟨W,hW,hLow⟩ := exists_cylinderRescaledL1_bound
  obtain ⟨J,hJ,hCutSource⟩ := exists_cylinderCutToSource_rescaled_bound
  filter_upwards [eventually_gt_atTop (1 : ℝ),hFit,hRes] with S hS hFit hRes
  intro Q
  let ε := S^(-1/2000 : ℝ)
  let μ := weakScale S
  let cap := S^(1/100 : ℝ)
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 ≤ μ := weakScale_nonneg hS.le
  have hcap : 0 ≤ cap := Real.rpow_nonneg hS₀.le _
  let H := ENNReal.ofReal (2*cap*μ+cap*μ^2)
  let G := ENNReal.ofReal ((ε^10)⁻¹) * H
  have hG : G < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨Hres,Vres,Dt,Dx,hHres,_,_,_,hRes⟩ := hRes Q
  refine ⟨G,ENNReal.ofReal Vres,hG,ENNReal.ofReal_lt_top,?_⟩
  intro B₀ hB₀ a v₀ u _ _ D ha haH hv₀ haR haS hPath
  let Z n t := configurationSources 2 n a (u n t)
  let A n t i := carrierRateBlock (cylinderUndividedSpaceTail P M 2 (Z n t) i)
  let B n t := carrierRateBlock (cylinderUndividedTimeTail P M 2 (Z n t))
  let K i := carrierRateBlock (cylinderUndividedSpaceFlat i)
  let v n t := cylinderCompressedField P M 2 n Q a (u n t)
  let f n t := cylinderCarrierFullForcing P M 2 n a (u n t)
  let w₀ : CylinderReducedState := Sum.elim (fun _ => 0) v₀
  let e (n : ℕ) := (1 + (n : ℝ)^2)⁻¹
  have hK : ∀ i b k, K i b k = K i k b :=
    fun i => carrierRateBlock_symm (cylinderUndividedSpaceFlat_symm i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hPath
  have hAt n (hn : N ≤ n) t (ht : t ∈ D) := (hN n hn).2 t ht
  have hInit n (hn : N ≤ n) b : u n 0 b = cylinderCut n (w₀ b) := by
    rw [(hN n hn).1]
    cases b <;> simp [w₀]
  have hState n (hn : N ≤ n) t (ht : t ∈ D) b :
      carrierRescaledNorm ε 5 (fun l ξ => u n t b (l,ξ)) ≤ H := by
    have hh := hAt n hn t ht
    rcases b with j | k
    · have h := carrierReachedConfigurationHigh_bounds ε 5 n (u n t) j
      rw [hh.support (.inl j)] at h
      apply h.trans
      apply ENNReal.ofReal_le_ofReal
      exact ((le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans hh.configurationCap).trans
        (le_add_of_nonneg_left (by positivity))
    · have h := enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
        (cylinderUndividedTimeTail P M 2 (Z n t)) (fun k => u n t (.inr k)) hh.timeRows k
      rw [hh.support (.inr k)] at h
      apply h.trans
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hh.rateCap (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
  have hChart n (hn : N ≤ n) t (ht : t ∈ D) :
      ‖Z n t‖ < δ ∧ P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧ ‖cylinderMassSource M 2 (Z n t)‖ < 1/2 :=
    hFit n a (u n t) ha
      ((le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans (hAt n hn t ht).configurationCap)
  let R₀ := J * ENNReal.ofReal ((ε^8)⁻¹) * H
  have hR₀ : R₀ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  let R := R₀.toReal
  have hSource n (hn : N ≤ n) t (ht : t ∈ D) j :
      ‖cylinderCutToSource 2 n (Or.inl rfl) (u n t (.inr (0,j)))‖ ≤ R := by
    have h := (hCutSource hε hε₁ 2 n (u n t (.inr (0,j))) (Or.inl rfl)).trans
      (mul_le_mul' le_rfl ((carrierRescaledNorm_order_mono ε (show 4 ≤ 5 by decide)
        (u n t (.inr (0,j)))).trans (hState n hn t ht _)))
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ofReal_norm, ENNReal.ofReal_toReal hR₀.ne]
    exact h
  let L₁ := W * ENNReal.ofReal (ε^(-3/2 : ℝ)) * H
  have hL₁ : L₁ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hW ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hL1 n (hn : N ≤ n) t (ht : t ∈ D) b :
      eLpNorm (⇑(u n t b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L₁.toReal := by
    let g (l : ℤ) (ξ : Space3) := u n t b (l,ξ)
    have hg (l : ℤ) : Measurable (g l) :=
      (Lp.stronglyMeasurable (u n t b)).measurable.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.ofReal_toReal hL₁.ne]
    change eLpNorm (fun p : PhaseFrequency => g p.1 p.2) 1 phaseFrequencyMeasure ≤ L₁
    rw [eLpNorm_cylinderMode_L1_eq g hg]
    exact (hLow hε hg).trans (mul_le_mul' le_rfl
      ((carrierRescaledNorm_order_mono ε (show 2 ≤ 5 by decide) (u n t b)).trans (hState n hn t ht b)))
  let J₀ := (ε^2)⁻¹ * (B₀*μ)
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have hJweight b : eLpNorm (cylinderWeightedMode 1 (fun l ξ => w₀ b (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal J₀ := by
    rcases b with j | k
    · change eLpNorm (cylinderWeightedMode 1 (fun l ξ => (0 : CylinderL2) (l,ξ)))
        2 phaseFrequencyMeasure ≤ _
      have hZero : cylinderWeightedMode 1 (fun l ξ => (0 : CylinderL2) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
          (0 : PhaseFrequency → ℂ) := by
        filter_upwards [Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure] with p hp
        change (0 : CylinderL2) p = 0 at hp
        simp only [cylinderWeightedMode, hp, mul_zero, Pi.zero_apply, Prod.mk.eta]
      rw [eLpNorm_congr_ae hZero,eLpNorm_zero]
      exact zero_le
    · change eLpNorm (cylinderWeightedMode 1 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure ≤ _
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (ε^2)⁻¹)]
      exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 1 2
        (f := fun l ξ => v₀ k (l,ξ)) (fun l =>
          (Lp.stronglyMeasurable (v₀ k)).measurable.comp (measurable_const.prodMk measurable_id))).trans
        (mul_le_mul' le_rfl ((carrierRescaledNorm_order_mono ε (show 1 ≤ 5 by decide) (v₀ k)).trans (hv₀ k)))
  obtain ⟨C,U,hC,hU,hMatrix⟩ := hMatrix Q R ENNReal.toReal_nonneg
  obtain ⟨L,hL,hForce⟩ := hForcing L₁.toReal Dx Dt
  have hRes' n (hn : N ≤ n) t (ht : t ∈ D) := by
    have h := hAt n hn t ht
    exact hRes hB₀ n a (u n t) ha haH haR haS h.real h.symmetric h.support h.rateCap h.configurationCap
  have hMatrix' n (hn : N ≤ n) t (ht : t ∈ D) := by
    obtain ⟨hz,hp,hm,_⟩ := hChart n hn t ht
    have h := hAt n hn t ht
    exact hMatrix n a (u n) t (hz.trans_le (min_le_left ..)) hp hm haR haS h.real h.symmetric
      (fun j => (hasDerivAt_pi.mp h.flow) (.inl j)) (hSource n hn t ht)
  have hMass n (hn : N ≤ n) t (ht : t ∈ D) : ‖cylinderMassSource M 2 (Z n t)‖ < 1 :=
    (hChart n hn t ht).2.2.2.trans (by norm_num)
  have hVCut n (hn : N ≤ n) t (ht : t ∈ D) b : cylinderCut n (v n t b) = v n t b := by
    exact congrFun (cylinderCompressedField_cut_eq P M 2 n Q a (u n t)
      (funext (hAt n hn t ht).support) (hMass n hn t ht)) b
  have hFlow n (hn : N ≤ n) t (ht : t ∈ D) b :
      (∑ k, cylinderMatrixTimeBlock n (B n t) b k (v n t k)) =
        cylinderCut n (cylinderMatrixRow K (A n t) (fun i k => cylinderCutDerivative Q n i (u n t k)) b +
          f n t b) := by
    have hB n (hn : N ≤ n) t (ht : t ∈ D) b k :
        cylinderUndividedTimeTail P M 2 (Z n t) b k = cylinderUndividedTimeTail P M 2 (Z n t) k b := by
      exact (hMatrix' n hn t ht).2.1 (.inr (b,.inr ())) (.inr (k,.inr ()))
    exact cylinderCompressedField_eq_fullMatrix P M 2 n Q a (u n t) (hAt n hn t ht).support
      (hMass n hn t ht) (hB n hn t ht) b
  have hForce' m n (hm : N ≤ m) (hn : N ≤ n) t (ht : t ∈ D) b :
      ‖cylinderMatrixCutoffForcing Q m K (A n t) (A m t) (B n t) (B m t)
        (u m t) (v m t) (f n t) (f m t) b‖ ≤ L * ‖u n t-u m t‖ :=
    hForce Q n m a (u n t) (u m t) (v m t)
      ((hChart n hn t ht).1.trans_le (min_le_right ..))
      ((hChart m hm t ht).1.trans_le (min_le_right ..))
      (hAt n hn t ht).support (hAt m hm t ht).support
      (fun k => hL1 n hn t ht (.inr k)) (fun k => hL1 m hm t ht (.inr k))
      (hRes' m hm t ht).2.2.2.1 (hRes' m hm t ht).2.2.1 b
  let M₀ := 2 * ((Fintype.card ReducedState : ℝ) * ((3/2) * J₀^2 + 2*Hres^2)) *
    Real.exp ((1 + 2*(C + 2*(Fintype.card ReducedState : ℝ)*L^2 + 1))*ρ)
  have hStable m n (hm : N ≤ m) (hmn : m ≤ n) t (ht : t ∈ D) :
      ‖u n t-u m t‖^2 ≤ M₀ * (e m)^2 := by
    have hn := hm.trans hmn
    choose dA₀ dB₀ hdA hdB hdNorm using fun τ : D => (hMatrix' n hn τ τ.prop).2.2.2.2.2.2
    let dA τ := if hτ : τ ∈ D then dA₀ ⟨τ,hτ⟩ else 0
    let dB τ := if hτ : τ ∈ D then dB₀ ⟨τ,hτ⟩ else 0
    have hdAe (τ : ℝ) (hτ : τ ∈ D) : dA τ = dA₀ ⟨τ,hτ⟩ := dite_eq_left hτ
    have hdBe (τ : ℝ) (hτ : τ ∈ D) : dB τ = dB₀ ⟨τ,hτ⟩ := dite_eq_left hτ
    have hτabs : |t| ≤ ρ := abs_le.mpr ht
    have h := cylinderMatrixFlow_cutoff_stability hmn Q K hK (A n) (A m) dA (B n) (B m) dB
      (u n) (u m) (v n) (v m) (f n) (f m) hC hHres hJ₀ 1
      (fun τ hτ => (hMatrix' n hn τ hτ).1)
      (fun τ hτ => (hMatrix' n hn τ hτ).2.1)
      (fun τ hτ => (hMatrix' n hn τ hτ).2.2.1)
      (fun τ hτ => (hMatrix' n hn τ hτ).2.2.2.1)
      (fun τ hτ => (hMatrix' n hn τ hτ).2.2.2.2.1)
      (fun τ hτ => by rw [hdAe τ hτ]; exact hdA ⟨τ,hτ⟩)
      (fun τ hτ => by rw [hdBe τ hτ]; exact hdB ⟨τ,hτ⟩)
      (fun τ hτ => by rw [hdAe τ hτ,hdBe τ hτ]; exact hdNorm ⟨τ,hτ⟩)
      (fun τ hτ => (hAt n hn τ hτ).support) (fun τ hτ => (hAt m hm τ hτ).support)
      (fun τ hτ => hVCut n hn τ hτ) (fun τ hτ => hVCut m hm τ hτ)
      (fun τ hτ => hasDerivAt_pi.mp (hAt n hn τ hτ).flow)
      (fun τ hτ => hasDerivAt_pi.mp (hAt m hm τ hτ).flow)
      (fun τ hτ => hFlow n hn τ hτ) (fun τ hτ => hFlow m hm τ hτ)
      (fun τ hτ => hForce' m n hm hn τ hτ) (fun τ hτ => (hRes' m hm τ hτ).1)
      w₀ (fun b => ⟨hInit n hn b,hInit m hm b⟩) hJweight hτabs
    refine h.trans ?_
    dsimp only [M₀,e]
    simp only [pow_one]
    gcongr
  have hCauchy : UniformCauchySeqOn u atTop D := by
    have hLim : Tendsto (fun n => M₀ * (e n)^2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (cutoff_inv_tendsto_zero.pow 2).const_mul M₀
    refine Metric.uniformCauchySeqOn_iff.mpr fun η hη => ?_
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hLim.eventually_lt_const (sq_pos_of_pos hη))
    refine ⟨max N k,fun m hm n hn t ht => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm,dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hη.le ((hStable m n ((le_max_left ..).trans hm) hmn t ht).trans_lt
        (hk m ((le_max_right ..).trans hm)))
    · rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hη.le ((hStable n m ((le_max_left ..).trans hn) hnm t ht).trans_lt
        (hk n ((le_max_right ..).trans hn)))
  obtain ⟨w,hw⟩ := uniform_limit_of_uniformCauchySeqOn hCauchy
  have hHigh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
      eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
    filter_upwards [eventually_ge_atTop N] with n hn t ht b
    exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 5 2
      (f := fun l ξ => u n t b (l,ξ)) (fun l =>
        (Lp.stronglyMeasurable (u n t b)).measurable.comp (measurable_const.prodMk measurable_id))).trans
      (mul_le_mul' le_rfl (hState n hn t ht b))
  have hGrad (i : Axis) (b : ReducedState) : ∃ d : ℝ → CylinderL2,
      TendstoUniformlyOn (fun n t => cylinderCutDerivative Q n i (u n t b)) d atTop D := by
    have hb : TendstoUniformlyOn (fun n t => u n t b) (fun t => w t b) atTop D := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw r hr] with n hn t ht
      rw [dist_eq_norm]
      exact (norm_le_pi_norm (w t - u n t) b).trans_lt (by simpa only [dist_eq_norm] using hn t ht)
    obtain ⟨d,_,hd⟩ := exists_cylinderUncutDerivative_of_uniform Q i hb 4 (by decide) hG
      (hHigh.mono fun _ hn t ht => hn t ht b)
      (hPath.mono fun _ hn t ht => (hn.2 t ht).support b)
    exact ⟨d,hd⟩
  choose d hd using hGrad
  have hVC : UniformCauchySeqOn v atTop D := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun η hη => ?_
    let d₀ := η / (8*(U+L+1))
    have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
    have hD : ∀ᶠ n : ℕ in atTop, ∀ i b t, t ∈ D →
        dist (d i b t) (cylinderCutDerivative Q n i (u n t b)) < d₀/2 := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro b
      exact Metric.tendstoUniformlyOn_iff.mp (hd i b) _ (half_pos hd₀)
    have hTail : Tendsto (fun n => e n * Hres) atTop (𝓝 0) := by
      simpa only [zero_mul] using cutoff_inv_tendsto_zero.mul_const Hres
    obtain ⟨j,hj⟩ := eventually_atTop.mp (hD.and (hTail.eventually_lt_const (show 0 < η/8 by positivity)))
    obtain ⟨k,hk⟩ := Metric.uniformCauchySeqOn_iff.mp hCauchy d₀ hd₀
    have hPair m n (hm : max (max N j) k ≤ m) (hmn : m ≤ n) t (ht : t ∈ D) :
        ‖v n t-v m t‖ < η := by
      have hn := hm.trans hmn
      have hmN := (le_max_left N j).trans ((le_max_left _ k).trans hm)
      have hnN := hmN.trans hmn
      have hmj := (le_max_right N j).trans ((le_max_left _ k).trans hm)
      have huk := hk m ((le_max_right _ k).trans hm) n ((le_max_right _ k).trans hn) t ht
      have hgrad i b : ‖cylinderCutDerivative Q n i (u n t b-u m t b)‖ ≤ d₀ := by
        rw [map_sub,cylinderCutDerivative_eq_of_fixed hmn Q i _ ((hAt m hmN t ht).support b),← dist_eq_norm]
        have hmD := (hj m hmj).1 i b t ht
        have hnD := (hj n (hmj.trans hmn)).1 i b t ht
        calc
          _ ≤ dist (cylinderCutDerivative Q n i (u n t b)) (d i b t) +
              dist (d i b t) (cylinderCutDerivative Q m i (u m t b)) := dist_triangle ..
          _ ≤ _ := by rw [dist_comm _ (d i b t)]; linarith only [hmD,hnD]
      refine (norm_cylinderMatrixFlow_derivative_sub_le hmn Q K (A n t) (A m t) (B n t) (B m t)
        (u n t) (u m t) (v n t) (v m t) (f n t) (f m t) (hAt m hmN t ht).support
        (hVCut n hnN t ht) (hVCut m hmN t ht) (hMatrix' n hnN t ht).1
        (hFlow n hnN t ht) (hFlow m hmN t ht) hU hd₀.le
        (mul_nonneg hL (norm_nonneg _)) hHres 1 (hMatrix' n hnN t ht).2.2.2.2.2.1
        hgrad (hForce' m n hmN hnN t ht) (hRes' m hmN t ht).1).trans_lt ?_
      have hClose : ‖u n t-u m t‖ ≤ d₀ := by
        simpa only [dist_comm (u m t),dist_eq_norm] using huk.le
      have hPay : (U+L+1)*d₀ = η/8 := by
        dsimp only [d₀]
        field_simp
      have hBound : L*‖u n t-u m t‖ ≤ L*d₀ := mul_le_mul_of_nonneg_left hClose hL
      have htTail := (hj m hmj).2
      change e m * Hres < η/8 at htTail
      simp only [pow_one]
      change 2*(U*d₀ + L*‖u n t-u m t‖ + e m * Hres) < η
      nlinarith only [hPay,hBound,htTail,hd₀.le,hη]
    refine ⟨max (max N j) k,fun m hm n hn t ht => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm,dist_eq_norm]
      exact hPair m n hm hmn t ht
    · rw [dist_eq_norm]
      exact hPair n m hn hnm t ht
  obtain ⟨r,hr⟩ := uniform_limit_of_uniformCauchySeqOn hVC
  refine ⟨w,r,hw,hr,hHigh,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  exact (hRes' n hn t ht).2.2.2.2

theorem eventually_carrierReachedCutoff_uniform_limits_with_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    {ρ : ℝ} (_hρ : 0 < ρ) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
      ∃ H V : ℝ≥0∞, H < ∞ ∧ V < ∞ ∧
      ∀ (a : ReducedComponent → HarmonicLp 1)
      (v₀ : ReducedRate → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let D := Icc (-ρ) ρ
      (∀ j, ‖a j‖ ≤ B₀*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B₀*μ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ᶠ n : ℕ in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t) →
      ∃ w v : ℝ → CylinderReducedState,
        TendstoUniformlyOn u w atTop D ∧
        TendstoUniformlyOn (fun n t => cylinderCompressedField P M 2 n Q a (u n t)) v atTop D ∧
        (∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l ξ =>
            cylinderCompressedField P M 2 n Q a (u n t) b (l,ξ))) 2 phaseFrequencyMeasure ≤ V) := by
  filter_upwards [eventually_carrierReachedCutoff_uniform_limits_of_entrance_reserve P M (le_max_left (1 : ℝ) B₀) _hρ,
    eventually_ge_atTop (1 : ℝ)] with S h hS
  intro Q
  obtain ⟨H,V,hH,hV,hLim⟩ := h Q
  refine ⟨H,V,hH,hV,?_⟩
  intro a v₀ u ε μ D ha
  exact hLim hB₀ a v₀ u (fun j => (ha j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (weakScale_nonneg hS)))

/-- The state and time-derivative limits with per-orbit price witnesses. -/
theorem eventually_carrierReachedCutoff_uniform_limits {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    {ρ : ℝ} (_hρ : 0 < ρ) :
    ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
      (v₀ : ReducedRate → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let D := Icc (-ρ) ρ
      (∀ j, ‖a j‖ ≤ B₀*μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B₀*μ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ᶠ n : ℕ in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t) →
      ∃ w v : ℝ → CylinderReducedState,
        TendstoUniformlyOn u w atTop D ∧
        TendstoUniformlyOn (fun n t => cylinderCompressedField P M 2 n Q a (u n t)) v atTop D ∧
        (∃ H : ℝ≥0∞, H < ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∃ V : ℝ≥0∞, V < ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l ξ =>
            cylinderCompressedField P M 2 n Q a (u n t) b (l,ξ))) 2 phaseFrequencyMeasure ≤ V) := by
  filter_upwards [eventually_carrierReachedCutoff_uniform_limits_with_prices P M hB₀ _hρ] with S hS
  intro Q a v₀ u ε μ D ha haH hv₀ haR haS hPath
  obtain ⟨H,V,hH,hV,h⟩ := hS Q
  obtain ⟨w,v,hw,hv,hState,hDerivative⟩ := h a v₀ u ha haH hv₀ haR haS hPath
  exact ⟨w,v,hw,hv,⟨H,hH,hState⟩,⟨V,hV,hDerivative⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
