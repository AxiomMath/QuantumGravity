import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge

/-! Sharp all-order spatial Cauchy prices on the actual Newton graph. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private entranceSpatialWord_dilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordInterior
open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private norm_spatialDifferentialWord_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeWords
open private scalarTimeRateCoeff_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates

private theorem CarrierEntranceSlice.physical_cauchy_smooth
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ) (j : ReducedComponent) :
    ContDiff ℝ ∞ (fun x => carrierField (E.development t) j (-1,x)) ∧
    ContDiff ℝ ∞ (fun x => d4 (carrierField (E.development t) j) 0 (-1,x)) := by
  let h := E.slice t
  have hn (n : ℕ) :
      ContDiff ℝ n (fun x => carrierField (E.development t) j (-1,x)) ∧
      ContDiff ℝ n (fun x => d4 (carrierField (E.development t) j) 0 (-1,x)) := by
    let y := E.amplitude t
    obtain ⟨F,hF,_,_,hR,hφ,hTV,hTφ,hMetric,hScalar⟩ :=
      exists_harmonicCauchyExtension_with_metricJet (n := n+1) (by omega) c y (a t) (-1) h.smooth
        (fun f hf => ((E.stationary t).regular f hf).1 _) (fun x => ⟨(h.margin x).2.1,(h.margin x).2.2.1⟩)
    have hDate : ContDiff ℝ (n+1 : ℕ) (fun x : Space3 => ((-1 : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    cases j with
    | inl ij =>
      obtain ⟨i,j⟩ := ij
      have hq : (fun x => carrierField (E.development t) (.inl (i,j)) (-1,x)) =
          fun x => F.1 (-1,x) i j - flat4 i j := by
        funext x
        simp only [carrierField,Sum.elim_inl,(h.develops x).1,(hF x).1,y]
      have hp : (fun x => d4 (carrierField (E.development t) (.inl (i,j))) 0 (-1,x)) =
          fun x => d4 (fun p => F.1 p i j) 0 (-1,x) := by
        funext x
        rw [(h.timeRate_eq_coefficients x).1 i j,hMetric,metricCauchyCoefficient_sum]
        simp only [liftMetric,baseDensityValues,densityValues,Energy.metric_data]
        rfl
      rw [hq,hp]
      exact ⟨(((hR i j).comp hDate).sub contDiff_const).of_le (by exact_mod_cast Nat.le_succ n),
        (hTV i j).of_le (by exact_mod_cast Nat.le_succ n)⟩
    | inr j =>
      cases j
      have hq : (fun x => carrierField (E.development t) (.inr ()) (-1,x)) = fun x => F.2 (-1,x) := by
        funext x
        exact (h.develops x).2.1.trans (hF x).2.1.symm
      have hp : (fun x => d4 (carrierField (E.development t) (.inr ())) 0 (-1,x)) =
          fun x => d4 F.2 0 (-1,x) := by
        funext x
        rw [(h.timeRate_eq_coefficients x).2,hScalar,scalarTimeRateCoeff_sum]
      rw [hq,hp]
      exact ⟨(hφ.comp hDate).of_le (by exact_mod_cast Nat.le_succ n),
        hTφ.of_le (by exact_mod_cast Nat.le_succ n)⟩
  exact ⟨contDiff_infty.mpr fun n => (hn n).1, contDiff_infty.mpr fun n => (hn n).2⟩

private theorem inverse_power_endRateWeight (q n : ℕ) {r R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hr : R ≤ r) :
    C/r^(n+q) ≤ 2^(n+q)*C * ((1+r)⁻¹)^(n+q) := by
  have hr₁ := hR.trans hr
  have hrp : 0 < r := zero_lt_one.trans_le hr₁
  have hs : 0 < 1 + r := by positivity
  rw [inv_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hrp _) (pow_pos hs _)).mpr
  calc
    _ ≤ C * (2*r)^(n+q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (by linarith only [hr₁]) _) hC
    _ = _ := by rw [mul_pow]; ring

private theorem compact_and_end_spatial_word_bound {I : Type*} [Fintype I]
    (f : I → Function3) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (q n : ℕ) {R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hout : ∀ x : Space3, R ≤ ‖x‖ → ∀ i (w : List Axis), w.length ≤ n →
      ‖spatialDifferentialWord (f i) w x‖ ≤ C/‖x‖^(w.length+q)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Space3) i (w : List Axis), w.length ≤ n →
      ‖spatialDifferentialWord (f i) w x‖ ≤ K*Lab.endRateWeight x^(w.length+q) := by
  classical
  have hEach (i : I) (m : Fin (n+1)) :=
    (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn
      (((hf i).of_le (by simp : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_iteratedFDeriv
        (by simp : ((m : ℕ) : ℕ∞ω) ≤ (m : ℕ))).continuousOn
  choose A hA using hEach
  let B := ∑ i, ∑ m, max 0 (A i m)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hAB (i : I) (m : Fin (n+1)) : A i m ≤ B :=
    (le_max_right 0 (A i m)).trans
      ((Finset.single_le_sum (f := fun m => max 0 (A i m)) (fun _ _ => le_max_left _ _) (Finset.mem_univ m)).trans
        (Finset.single_le_sum (f := fun i => ∑ m, max 0 (A i m))
          (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ i)))
  refine ⟨max (B*(1+R)^(n+q)) (2^(n+q)*C),le_trans (by positivity) (le_max_right _ _),?_⟩
  intro x i w hw
  rw [Lab.endRateWeight]
  have hPx : 0 ≤ ((1 + ‖x‖)⁻¹)^(w.length+q) := by positivity
  by_cases hx : R ≤ ‖x‖
  · exact ((hout x hx i w hw).trans (inverse_power_endRateWeight q w.length hR hC hx)).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hw _)) hC).trans
          (le_max_right _ _)) hPx)
  · let m : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le hw⟩
    have hball : x ∈ closedBall (0 : Space3) R := by
      simpa only [mem_closedBall,dist_zero_right] using (le_of_not_ge hx)
    have hNorm : ‖spatialDifferentialWord (f i) w x‖ ≤ B :=
      (norm_spatialDifferentialWord_le w ((hf i).of_le (by simp)) x).trans
        ((hA i m x hball).trans (hAB i m))
    refine hNorm.trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ B*(1+R)^(w.length+q) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_of_not_ge hx) 1) _) hB
      _ ≤ B*(1+R)^(n+q) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hR]) (Nat.add_le_add_right hw _)) hB
      _ ≤ _ := le_max_left _ _

/-- The spatial configuration and velocity of the actual physical entrance
have one common sharp weight bound at each finite order, including at the
compact part of the slice. -/
theorem CarrierEntranceSlice.sharp_physical_spatial_words
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space3) (j : ReducedComponent) (w : List Axis), w.length ≤ n →
      ‖spatialDerivative (fun y => carrierField (E.development t) j (-1,y)) w x‖ ≤
        C*Lab.endRateWeight x^(w.length+1) ∧
      ‖spatialDerivative (fun y => d4 (carrierField (E.development t) j) 0 (-1,y)) w x‖ ≤
        C*Lab.endRateWeight x^(w.length+2) := by
  let f (j : ReducedComponent) : Function3 := fun y => carrierField (E.development t) j (-1,y)
  let g (j : ReducedComponent) : Function3 := fun y => d4 (carrierField (E.development t) j) 0 (-1,y)
  have hf (j : ReducedComponent) : ContDiff ℝ ∞ (f j) := (E.physical_cauchy_smooth t j).1
  have hg (j : ReducedComponent) : ContDiff ℝ ∞ (g j) := (E.physical_cauchy_smooth t j).2
  obtain ⟨R,C,hR,hC,hRescaled⟩ := E.sharp_rescaled_physical_words hu t
    (fun j => contDiff_infty.mpr ((E.stationary t).regular _ (auxiliarySlot_mem _ j)).1) hL2 n
  have hAway (x : Space3) (hx : R ≤ ‖x‖) (j : ReducedComponent) (w : List Axis) (hw : w.length ≤ n) :
      ‖spatialDifferentialWord (f j) w x‖ ≤ C/‖x‖^(w.length+1) ∧
      ‖spatialDifferentialWord (g j) w x‖ ≤ C/‖x‖^(w.length+2) := by
    let r := ‖x‖
    let z := r⁻¹ • x
    have hr : 0 < r := zero_lt_one.trans_le (hR.trans hx)
    have hz : ‖z‖ = 1 := by
      rw [show z = r⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    have hz' : r • z = x := by dsimp only [z]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    obtain ⟨hVal,hRate⟩ := hRescaled r z hx hz.ge j w hw
    change ‖spatialDifferentialWord (fun y => f j (r • y)) w z‖ ≤ C/r at hVal
    change ‖spatialDifferentialWord (r • fun y => g j (r • y)) w z‖ ≤ C/r at hRate
    rw [entranceSpatialWord_dilate (hf j), Pi.smul_apply, smul_eq_mul,norm_mul,
      Real.norm_of_nonneg (pow_nonneg hr.le _),hz'] at hVal
    rw [spatialDifferentialWord_const_smul,entranceSpatialWord_dilate (hg j), Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm r, ← pow_succ, norm_mul,
      Real.norm_of_nonneg (pow_nonneg hr.le _),hz'] at hRate
    constructor
    · apply (le_div_iff₀ (pow_pos hr _)).mpr
      rw [pow_succ, ← mul_assoc, mul_comm (_ : ℝ) (r^w.length)]
      exact (le_div_iff₀ hr).mp hVal
    · apply (le_div_iff₀ (pow_pos hr _)).mpr
      rw [show w.length+2 = w.length+1+1 by omega, pow_succ, ← mul_assoc, mul_comm (_ : ℝ) (r^(w.length+1))]
      exact (le_div_iff₀ hr).mp hRate
  obtain ⟨A,hA,hF⟩ := compact_and_end_spatial_word_bound f hf 1 n hR hC
    (fun x hx j w hw => (hAway x hx j w hw).1)
  obtain ⟨B',_,hG⟩ := compact_and_end_spatial_word_bound g hg 2 n hR hC
    (fun x hx j w hw => (hAway x hx j w hw).2)
  refine ⟨max A B',hA.trans (le_max_left _ _),fun x j w hw => ?_⟩
  have hW : 0 ≤ Lab.endRateWeight x := by unfold Lab.endRateWeight; positivity
  exact ⟨(hF x j w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hW _)),
    (hG x j w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hW _))⟩

/-- The original order-45 Newton graph supplies the rate integrability used
in the sharp physical estimates. -/
theorem CarrierEntranceSlice.sharp_physical_spatial_words_of_graph
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {z : AuxiliaryModeGraph Q}
    (hu : CarrierInput S Q B u) (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space3) (j : ReducedComponent) (w : List Axis), w.length ≤ n →
      ‖spatialDerivative (fun y => carrierField (E.development t) j (-1,y)) w x‖ ≤
        C*Lab.endRateWeight x^(w.length+1) ∧
      ‖spatialDerivative (fun y => d4 (carrierField (E.development t) j) 0 (-1,y)) w x‖ ≤
        C*Lab.endRateWeight x^(w.length+2) := by
  apply E.sharp_physical_spatial_words hu t _ n
  intro i
  exact (initialCarrier_rate_eLpNorm_le (by decide) le_rfl hu hz t (E.slice t).smooth (E.data t) i).1

end QG.Scalar.Geometry.AuxiliaryPrice
