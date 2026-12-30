import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialRateJets

/-! Spatial derivatives of the original ordinary order-ten cutoff limit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private continuousOn_cylinder_evalMode_joint from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity
open private hasFDerivAt_evalMode_of_shiftedGradient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialRateJets
open private cylinderWeightedMode_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

private def spatialWordSymbol (Q : ℝ) (L : List Axis) (p : PhaseFrequency) : ℂ :=
  (L.map fun i => auxModeMultiplier Q i p.1 p.2).prod

private theorem spatialWordSymbol_measurable (Q : ℝ) (L : List Axis) :
    Measurable (spatialWordSymbol Q L) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih => exact cylinderDerivativeDensity_measurable Q i ih

private theorem norm_auxModeMultiplier_le_cylinderSqrt (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2‖ ≤ (1 + |Q|) * Real.sqrt (1 + (p.1 : ℝ)^2 + ‖p.2‖^2) := by
  let W := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hShift := norm_add_le p.2 ((Q * (p.1 : ℝ)) • axis 2)
  have hAxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hAxis, mul_one] at hShift
  have hFreq : ‖p.2‖ ≤ Real.sqrt W := (Real.le_sqrt (norm_nonneg _) (by dsimp [W]; positivity)).mpr
    (by dsimp [W]; nlinarith [sq_nonneg (p.1 : ℝ)])
  have hMode : |(p.1 : ℝ)| ≤ Real.sqrt W := (Real.le_sqrt (abs_nonneg _) (by dsimp [W]; positivity)).mpr
    (by dsimp [W]; nlinarith [sq_abs (p.1 : ℝ),sq_nonneg ‖p.2‖])
  exact (norm_auxModeMultiplier_le Q i p.1 p.2).trans
    (hShift.trans ((add_le_add hFreq (mul_le_mul_of_nonneg_left hMode (abs_nonneg Q))).trans_eq (by ring)))

private theorem norm_spatialWordSymbol_le (Q : ℝ) (L : List Axis) (p : PhaseFrequency)
    {r : ℕ} (hL : L.length ≤ 2*r) :
    ‖spatialWordSymbol Q L p‖ ≤ (1 + |Q|)^L.length * (1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^r := by
  let W := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [sq_nonneg (p.1 : ℝ),sq_nonneg ‖p.2‖]
  have hPow : ‖spatialWordSymbol Q L p‖ ≤ ((1 + |Q|) * Real.sqrt W)^L.length := by
    induction L with
    | nil => simp [spatialWordSymbol]
    | cons i L ih =>
      simp only [spatialWordSymbol,List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ] at ⊢
      rw [mul_comm]
      exact mul_le_mul (ih (by simp only [List.length_cons] at hL; omega))
        (norm_auxModeMultiplier_le_cylinderSqrt Q i p) (norm_nonneg _) (by positivity)
  refine hPow.trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (Real.sqrt W)^(2*r) := pow_le_pow_right₀ (Real.one_le_sqrt.mpr hW) hL
    _ = W^r := by rw [pow_mul,Real.sq_sqrt (zero_le_one.trans hW)]

private def spatialWordDensity (Q : ℝ) (L : List Axis) (w : CylinderL2) (p : PhaseFrequency) : ℂ :=
  spatialWordSymbol Q L p * w p

private theorem spatialWordDensity_measurable (Q : ℝ) (L : List Axis) (w : CylinderL2) :
    Measurable (spatialWordDensity Q L w) :=
  (spatialWordSymbol_measurable Q L).mul (Lp.stronglyMeasurable w).measurable

local notation "W[" s "]" => fun w : CylinderL2 => cylinderWeightedMode s (fun l k => w (l,k))

private theorem eLpNorm_spatialWord_le (Q : ℝ) (L : List Axis) (w : CylinderL2) (s r : ℕ)
    (hL : L.length ≤ 2*r) :
    eLpNorm (cylinderWeightedMode s (fun l ξ => spatialWordDensity Q L w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal ((1+|Q|)^L.length) *
        eLpNorm (W[s+r] w) 2 phaseFrequencyMeasure := by
  let c := (1+|Q|)^L.length
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm := cylinderWeightedMode_measurable s
    (f := fun l ξ => spatialWordDensity Q L w (l,ξ))
    (fun l => (spatialWordDensity_measurable Q L w).comp (measurable_const.prodMk measurable_id))
  change _ ≤ ENNReal.ofReal c * eLpNorm (W[s+r] w) 2 phaseFrequencyMeasure
  rw [← Real.norm_of_nonneg hc, ofReal_norm, ← eLpNorm_const_smul]
  refine eLpNorm_mono hm.aestronglyMeasurable fun p => ?_
  let W := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  change ‖(W^s : ℝ) * spatialWordDensity Q L w p‖ ≤ ‖c • ((W^(s+r) : ℝ) * w p)‖
  rw [norm_smul,Real.norm_of_nonneg hc,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hW _),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hW _),pow_add]
  unfold spatialWordDensity
  rw [norm_mul]
  calc
    _ ≤ W^s * ((c * W^r) * ‖w p‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_spatialWordSymbol_le Q L p hL)
        (norm_nonneg _)) (pow_nonneg hW _)
    _ = _ := by ring

private theorem weighted_spatialWordDensity_zero (Q : ℝ) (L : List Axis) (v : CylinderL2) :
    cylinderWeightedMode 0 (fun l ξ => spatialWordDensity Q L v (l,ξ)) = spatialWordDensity Q L v := by
  funext p
  rcases p with ⟨l,ξ⟩
  simp [cylinderWeightedMode]

/-- The weighted state has continuous physical readouts through order
`m`. Each lower readout differentiates to the next readout on the same
trajectory. The two Fourier exponents account for the value and first
moment estimates. -/
theorem exists_carrierSpatialWordReadout_of_weight {I : Set ℝ} {w : ℝ → CylinderL2}
    (m : ℕ)
    (hw : ContinuousOn w I) {H : ℝ≥0∞} (hH : H < ∞)
    (hHigh : ∀ t ∈ I, eLpNorm (W[3+m/2] (w t)) 2 phaseFrequencyMeasure ≤ H)
    (Q θ : ℝ) :
    ∃ R : List Axis → Four → ℝ,
      R [] = (fun p => (evalMode Q (fun l ξ => w p.1 (l,ξ)) θ p.2).re) ∧
      (∀ L : List Axis, L.length ≤ m → ContinuousOn (R L) (I ×ˢ (univ : Set Space3))) ∧
      (∀ (L : List Axis), L.length < m → ∀ t ∈ I, ∀ x,
        HasFDerivAt (fun y => R L (t,y))
          (∑ i : Axis, R (i::L) (t,x) • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x) := by
  classical
  let r := (m+1)/2
  let d := m/2
  let s := 3+d
  have hm : m ≤ 2*r := by dsimp [r]; omega
  have hmD : m ≤ 2*d+1 := by dsimp [d]; omega
  have hV : 2+r ≤ s := by dsimp [r,s,d]; omega
  have hD : 3+d ≤ s := le_rfl
  have hGap : r + (s-r) = s := Nat.add_sub_of_le (by omega)
  have hGapPos : 0 < s-r := by omega
  let C (L : List Axis) := ENNReal.ofReal ((1+|Q|)^L.length)
  have hC (L : List Axis) : C L < ∞ := ENNReal.ofReal_lt_top
  have hCp (L : List Axis) : C L ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hMem (L : List Axis) (hL : L.length ≤ m) (t : ℝ) (ht : t ∈ I) :
      MemLp (spatialWordDensity Q L (w t)) 2 phaseFrequencyMeasure := by
    have h := eLpNorm_spatialWord_le Q L (w t) 0 r (hL.trans hm)
    rw [weighted_spatialWordDensity_zero,Nat.zero_add] at h
    exact (h.trans (mul_le_mul' le_rfl
      ((eLpNorm_weightedCylinder_mono r s (by omega) (w t)).trans (hHigh t ht)))).trans_lt
      (ENNReal.mul_lt_top (hC L) hH)
  let g (L : List Axis) (t : ℝ) : CylinderL2 :=
    if h : L.length ≤ m ∧ t ∈ I then (hMem L h.1 t h.2).toLp _ else 0
  have hd (L : List Axis) (hL : L.length ≤ m) (t : ℝ) (ht : t ∈ I) :
      ⇑(g L t) =ᵐ[phaseFrequencyMeasure] spatialWordDensity Q L (w t) := by
    simpa only [g,dite_eq_left (show L.length ≤ m ∧ t ∈ I from ⟨hL,ht⟩)] using (hMem L hL t ht).coeFn_toLp
  have hdPrice (L : List Axis) (t : ℝ) (ht : t ∈ I) (u v : ℕ)
      (hL : L.length ≤ m) (hLen : L.length ≤ 2*v) (hOrder : u+v ≤ s) :
      eLpNorm (W[u] (g L t)) 2 phaseFrequencyMeasure ≤ C L * H := by
    refine (eLpNorm_congr_ae ?_).le.trans ((eLpNorm_spatialWord_le Q L (w t) u v hLen).trans
      (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono (u+v) s hOrder (w t)).trans (hHigh t ht))))
    filter_upwards [hd L hL t ht] with p hp
    change _ * g L t p = _ * spatialWordDensity Q L (w t) p
    rw [hp]
  have hDifference (L : List Axis) (hL : L.length ≤ m) {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) :
      ‖g L t - g L t'‖ₑ ≤ C L * eLpNorm (W[r] (w t - w t')) 2 phaseFrequencyMeasure := by
    rw [Lp.enorm_def]
    have hEq : ⇑(g L t - g L t') =ᵐ[phaseFrequencyMeasure] spatialWordDensity Q L (w t - w t') := by
      filter_upwards [Lp.coeFn_sub (g L t) (g L t'),hd L hL t ht,hd L hL t' ht',Lp.coeFn_sub (w t) (w t')]
        with p h₁ h₂ h₃ h₄
      simp only [h₁,h₂,h₃,spatialWordDensity,h₄,Pi.sub_apply,mul_sub]
    rw [eLpNorm_congr_ae hEq]
    simpa only [weighted_spatialWordDensity_zero,Nat.zero_add] using
      eLpNorm_spatialWord_le Q L (w t - w t') 0 r (hL.trans hm)
  have hdContinuous (L : List Axis) (hL : L.length ≤ m) : ContinuousOn (g L) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun t => tendsto_nhds_iff_seq_tendsto.mpr fun f hf => ?_
    have hState : Tendsto (fun n => w (f n).val) atTop (𝓝 (w t.val)) :=
      (continuousOn_iff_continuous_domRestrict.mp hw).continuousAt.tendsto.comp hf
    have hUniform : TendstoUniformlyOn (fun n (_ : ℝ) => w (f n).val) (fun _ => w t.val) atTop univ := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hState ε hε)] with n hn _ _
      exact dist_comm (w (f n).val) (w t.val) ▸ hn
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hε' : 0 < ENNReal.ofReal ε / C L :=
      ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' (hC L).ne
    have hPrice : ∀ᶠ n in atTop, ∀ u : ℝ, u ∈ univ →
        eLpNorm (W[r+(s-r)] (w (f n).val)) 2 phaseFrequencyMeasure ≤ H := by
      rw [hGap]
      exact Eventually.of_forall fun n _ _ => hHigh _ (f n).prop
    have hClose := eventually_cylinderWeightedNorm_sub_lt_of_uniform hUniform r (s-r)
      hGapPos.ne' hH hPrice _ hε'
    obtain ⟨N,hN⟩ := eventually_atTop.mp hClose
    refine ⟨N,fun n hn => ?_⟩
    have h := (hDifference L hL (f n).prop t.prop).trans_lt
      (ENNReal.mul_lt_mul_right (hCp L) (hC L).ne (hN n hn 0 (mem_univ 0)))
    rw [mul_comm,ENNReal.div_mul_cancel (hCp L) (hC L).ne, ← ofReal_norm] at h
    simpa only [Function.comp_apply,Set.domRestrict_apply,dist_eq_norm] using (ENNReal.ofReal_lt_ofReal_iff hε).mp h
  let R (L : List Axis) (p : Four) := (evalMode Q (fun l ξ => g L p.1 (l,ξ)) θ p.2).re
  have hReadL (L : List Axis) (hL : L.length ≤ m) :
      ContinuousOn (R L) (I ×ˢ (univ : Set Space3)) :=
    continuousOn_cylinder_evalMode_joint (hdContinuous L hL) (ENNReal.mul_lt_top (hC L) hH)
      (fun t ht => hdPrice L t ht 2 r hL (hL.trans hm) hV) Q θ
  have hNil (t : ℝ) (ht : t ∈ I) : g [] t = w t :=
    Lp.ext ((hd [] (by simp) t ht).mono fun p hp => by simpa [spatialWordDensity,spatialWordSymbol] using hp)
  let F (L : List Axis) (p : Four) :=
    if L = [] then (evalMode Q (fun l ξ => w p.1 (l,ξ)) θ p.2).re else R L p
  have hF (L : List Axis) (p : Four) (hp : p.1 ∈ I) : F L p = R L p := by
    by_cases he : L = []
    · subst L
      simp only [F,R,ite_eq_left rfl,hNil p.1 hp]
    · simp only [F,ite_eq_right he]
  refine ⟨F,by simp [F],fun L hL => (hReadL L hL).congr (fun p hp => hF L p hp.1),?_⟩
  intro L hL t ht x
  have hDerivative (i : Axis) : ⇑(g (i::L) t) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (⇑(g L t)) := by
    filter_upwards [hd (i::L) (by simp only [List.length_cons]; omega) t ht,hd L (by omega) t ht]
      with p h₁ h₂
    simp only [cylinderDerivativeDensity,h₁,h₂,spatialWordDensity,spatialWordSymbol,List.map_cons,
      List.prod_cons,mul_assoc]
  have h3 : MemLp (W[3] (g L t)) 2 phaseFrequencyMeasure :=
    (hdPrice L t ht 3 d (by omega) (by omega) hD).trans_lt (ENNReal.mul_lt_top (hC L) hH)
  have hh := hasFDerivAt_evalMode_of_shiftedGradient Q θ x (g L t) h3 (fun i => g (i::L) t) hDerivative
  have hs (i : Axis) : F (i::L) (t,x) = R (i::L) (t,x) := hF _ _ ht
  simp_rw [hs]
  have hEq : (fun y => F L (t,y)) = fun y => R L (t,y) := funext fun y => hF L (t,y) ht
  rw [hEq]
  exact hh

/-- Ordinary order ten supplies five continuous spatial words. -/
theorem exists_carrierSpatialWordReadout {I : Set ℝ} {w : ℝ → CylinderL2}
    (hw : ContinuousOn w I) {H : ℝ≥0∞} (hH : H < ∞)
    (hHigh : ∀ t ∈ I, eLpNorm (W[5] (w t)) 2 phaseFrequencyMeasure ≤ H)
    (Q θ : ℝ) :
    ∃ R : List Axis → Four → ℝ,
      R [] = (fun p => (evalMode Q (fun l ξ => w p.1 (l,ξ)) θ p.2).re) ∧
      (∀ L : List Axis, L.length ≤ 5 → ContinuousOn (R L) (I ×ˢ (univ : Set Space3))) ∧
      (∀ (L : List Axis), L.length < 5 → ∀ t ∈ I, ∀ x,
        HasFDerivAt (fun y => R L (t,y))
          (∑ i : Axis, R (i::L) (t,x) • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x) :=
  exists_carrierSpatialWordReadout_of_weight 5 hw hH hHigh Q θ

end QG.Scalar.Geometry.AuxiliaryPrice
