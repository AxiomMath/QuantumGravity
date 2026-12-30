import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingProduct
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! Propagation of a homogeneous graph column by the installed radial map
on its full reducing lower interval. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical LogMass RadialGroup Recognition QG.Spectral
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- The hard shift and the splice propagate the homogeneous energy graph
of a previously computed defect, without any assumption on its number
support. The map on this interval is the installed radial map. -/
theorem rareReturn_reached_radial_carry_homogeneous
    (R : RadialProduct.Data p A f)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {full : Bool} (g : GeneratorLaw p A full)
    (hscreen : OccupationRadialRestScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hShift : R.low.shifts = hardShiftData c hB hhalf)
    {D M q : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |R.ϑ.value t| ≤ D) (hM : 0 ≤ M) (hq : 0 < q)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x (c.mass * R.M.B) u →
      finiteCount x n u → Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ C ≥ (0 : ℝ), ∀ {u w : x.H.E}, x.F.energy.P (Iio (c.mass * R.M.B)) u = u →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (f.radial u) z ∧
        ‖z‖ ≤ C * ‖w‖ := by
  obtain ⟨J, hJ, hprop⟩ := rareReturn_lowerClock_splice_weight_propagation
    G hA hS hrows g R.low.total hscreen R.low.insert R.low.lifted hD hcut hq hM hprice
  let C := Real.exp J
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hW (t : ℝ) (ht : |t| ≤ 1) (v : x.H.E) :
      ‖rareReturn_lowerWeight x (c.mass * R.M.B) q (R.low.insert.run t v)‖ ≤
        C * ‖rareReturn_lowerWeight x (c.mass * R.M.B) q v‖ :=
    (hprop t v).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hJ ht)) (norm_nonneg _))
  let K := Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖)
  refine ⟨(C+2)*K, by positivity, ?_⟩
  intro u w hu hw
  obtain ⟨v, hv, hvN⟩ := rareReturn_hardShift_flow_preserves_homogeneous hB hhalf hq 1 hw
  rw [← rareReturn_hardShift_flow_eq_of_data R.low hB hhalf hShift] at hv
  obtain ⟨z, hz, hzN⟩ := rareReturn_lowerClock_splice_preserves_homogeneous G hA hS hrows g
    R.low.total R.low.insert R.low.lifted hq.le hC hW (by norm_num : |(1 : ℝ)| ≤ 1) hv
  rw [rareReturn_radial_eq_lower R hu]
  refine ⟨z, hz, hzN.trans ?_⟩
  have hvN' : ‖v‖ ≤ K * ‖w‖ := by simpa only [K, abs_one, one_mul] using hvN
  exact (mul_le_mul_of_nonneg_left hvN' (by positivity)).trans_eq (by ring)

private theorem reached_scaled_lab_graph (S : Sectors x.H) (L q : ℝ) (v z : x.H.E) :
    Graph ((S.fock (L*c.hbar)).energy.power q) v z ↔
      Graph ((S.fock c.hbar).energy.mult (fun e => powerSymbol q (L*e))) v z := by
  change Graph ((S.fock (L*c.hbar)).energy.mult (powerSymbol q)) v z ↔ _
  have hSymbol : Measurable (fun e : ℝ => powerSymbol q (L*e)) :=
    (powerMeas q).comp (by fun_prop)
  rw [S.energy_graph (powerMeas q) v z, S.energy_graph hSymbol v z]
  simp only [freeTotal_time, Finset.mul_sum, mul_assoc]

private theorem reached_projection_contract {H : Hilbert} (E : Spectrum H)
    {I : Set ℝ} (hI : MeasurableSet I) (v : H.E) : ‖E.P I v‖ ≤ ‖v‖ := by
  have hN := boundedNorm E (indBB hI) zero_le_one (fun e => by
    by_cases he : e ∈ I <;> simp [ind, he])
  rw [boundedInd E hI] at hN
  simpa only [one_mul] using (E.P I).le_of_opNorm_le hN v

/-- A homogeneous graph bound on one positive laboratory interval and
global shifted graph control give a uniform comoving graph bound. The
complementary input has energy at least the floor times the dilation,
which pays the loss from inverse dilation. -/
theorem rareReturn_scaled_carry_of_low_homogeneous (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) {d a K : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hLow : ∀ {u w : x.H.E}, boundedEnergy x d u →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) u w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) (U u) z ∧ ‖z‖ ≤ K*‖w‖)
    (hControl : GraphControl x.F.energy U) :
    ∃ q C : ℝ, a ≤ q ∧ 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.fock (L*c.hbar)).energy.power q) v z →
      (S.fock (L*c.hbar)).energy.graphBound a (U v) (C*‖z‖) := by
  simp only [boundedEnergy, hF] at hLow
  rw [hF] at hControl
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨m, M, hm, hM, hControl⟩ := hControl a ha
  let q := m+a
  let C₀ := (2 : ℝ)^a * (1+K)
  let C₁ := M * d^(-a)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨q, C₀+C₁, le_add_of_nonneg_left hm, add_nonneg hC₀ hC₁, ?_⟩
  intro L hL v z hz
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hEL := (S.energyScale (mul_pos hLp c.quantum)).nonnegative
  let v₀ := E.P (Iic d) v
  let v₁ := E.P (Ioi d) v
  have hSplit : v₀ + v₁ = v := rareReturn_spectral_compl E d v
  have hE₀ : E.P (Iic d) v₀ = v₀ := by
    change (E.P (Iic d) * E.P (Iic d)) v = v₀
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨z₀, hz₀, hz₀N⟩ := powerMono hEL (show a ≤ q from le_add_of_nonneg_left hm) hz
  have ht := (reached_scaled_lab_graph S L a v z₀).mp hz₀
  have hw := projectionGraph (measurableSet_Iic (a := d))
    ((powerMeas a).comp (measurable_const.mul measurable_id)) ht
  have hLpow : 0 ≤ L^(-a) := Real.rpow_nonneg hLp.le _
  obtain ⟨w, hw₀, hwN⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 a)
    ((powerMeas a).comp (measurable_const.mul measurable_id)) hw hLpow (by
      filter_upwards [positiveAE hE v₀] with e he
      change ‖radialFockEnergySymbol 0 a e‖ ≤ L^(-a) * ‖powerSymbol a (L*e)‖
      simp only [radialFockEnergySymbol, zero_add, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+L*e) _)]
      calc
        _ ≤ L^(-a) * (L*e)^a := by
          rw [Real.mul_rpow hLp.le he, ← mul_assoc, ← Real.rpow_add hLp, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hLp.le he)
          (le_add_of_nonneg_left zero_le_one) ha) hLpow)
  obtain ⟨w', hw', hw'N⟩ := hLow hE₀ hw₀
  have hvN : ‖v‖ ≤ ‖z‖ := by
    obtain ⟨b, hb, hbN⟩ := powerMono hEL (show 0 ≤ q from add_nonneg hm ha) hz
    rwa [← (powerZero _ _ _).mp hb] at hbN
  have hwBound : ‖w'‖ ≤ K*(L^(-a)*‖z‖) := hw'N.trans (mul_le_mul_of_nonneg_left
    (hwN.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract E measurableSet_Iic z₀).trans hz₀N) hLpow)) hK)
  have hLowBound := rareReturn_radial_comoving_of_homogeneous c S hLp ha hw'
  obtain ⟨b₀, hb₀, hb₀N⟩ := hLowBound
  have hLowNorm : ‖b₀‖ ≤ C₀*‖z‖ := by
    have hFirst : ‖U v₀‖ ≤ ‖z‖ := ((U.norm_map v₀).le.trans
      ((reached_projection_contract E measurableSet_Iic v).trans hvN))
    have hSecond : L^a*‖w'‖ ≤ K*‖z‖ := by
      refine (mul_le_mul_of_nonneg_left hwBound (Real.rpow_nonneg hLp.le _)).trans_eq ?_
      calc
        _ = (L^a * L^(-a)) * (K*‖z‖) := by ring
        _ = _ := by rw [← Real.rpow_add hLp, add_neg_cancel, Real.rpow_zero, one_mul]
    exact hb₀N.trans ((mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond)
      (by positivity)).trans_eq (by dsimp only [C₀]; ring))
  have hLabCap := rareReturn_reached_comoving_cap S hF hLp (L*d) v
  rw [hF] at hLabCap
  rw [mul_div_cancel_left₀ d hLp.ne'] at hLabCap
  change S.scaling L (E.P (Iic (L*d)) ((S.scaling L).symm v)) = v₀ at hLabCap
  have hLabHigh : (S.scaling L).symm v₁ = E.P (Ioi (L*d)) ((S.scaling L).symm v) := by
    have hs := congrArg (S.scaling L).symm hSplit
    rw [map_add, show (S.scaling L).symm v₀ = E.P (Iic (L*d)) ((S.scaling L).symm v) by
      rw [← hLabCap, LinearIsometryEquiv.symm_apply_apply]] at hs
    exact add_left_cancel (hs.trans (rareReturn_spectral_compl E (L*d) ((S.scaling L).symm v)).symm)
  obtain ⟨j, hj, hjN⟩ := reached_wait_tail_power E hE (mul_nonneg hLp.le hd.le) ha
    ((rareReturn_ordered_scaledGraph S c hLp q v z).mp hz)
  rw [← hLabHigh] at hj
  rw [LinearIsometryEquiv.norm_map] at hjN
  obtain ⟨j', hj', hj'N⟩ := sharpReturn_scaling_power c S hLp hm hj
  rw [LinearIsometryEquiv.apply_symm_apply] at hj'
  rw [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] at hj'N
  obtain ⟨u, hu, huN⟩ := closing_apply_graphControl hControl hj'
  obtain ⟨b₁, hb₁, hb₁N⟩ := sharpReturn_inverseScaling_power c S hLp ha hu
  have hHighNorm : ‖b₁‖ ≤ C₁*‖z‖ := by
    have hs : L^a * (1+L*d)^(-a) ≤ d^(-a) := by
      calc
        _ ≤ L^a * (L*d)^(-a) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos hLp hd) (le_add_of_nonneg_left zero_le_one)
            (neg_nonpos.mpr ha)) (Real.rpow_nonneg hLp.le _)
        _ = _ := by
          rw [Real.mul_rpow hLp.le hd.le, ← mul_assoc, ← Real.rpow_add hLp, add_neg_cancel,
            Real.rpow_zero, one_mul]
    rw [max_eq_right hL] at hb₁N
    refine hb₁N.trans ((mul_le_mul_of_nonneg_left
      (huN.trans (mul_le_mul_of_nonneg_left (hj'N.trans hjN) hM.le))
      (Real.rpow_nonneg hLp.le _)).trans ?_)
    calc
      _ = (L^a * (1+L*d)^(-a)) * (M*‖z‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (mul_nonneg hM.le (norm_nonneg _))).trans_eq
        (by dsimp only [C₁]; ring)
  apply (show E.graphBound a ((S.scaling L).symm (U v)) ((C₀+C₁)*‖z‖) →
      (S.fock (L*c.hbar)).energy.graphBound a (U v) ((C₀+C₁)*‖z‖) from by
    rintro ⟨b, hb, hbN⟩
    exact ⟨S.scaling L b, (rareReturn_ordered_scaledGraph S c hLp a _ _).mpr
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hb),
      by simpa only [LinearIsometryEquiv.norm_map] using hbN⟩)
  have hVec : (S.scaling L).symm (U v) =
      (S.scaling L).symm (U v₀) + (S.scaling L).symm (U v₁) := by
    conv_lhs => rw [← hSplit]
    simp only [map_add]
  rw [hVec]
  exact ⟨b₀+b₁, graphMem.mpr ((E.power a).graph.add_mem (graphMem.mp hb₀) (graphMem.mp hb₁)),
    ((norm_add_le _ _).trans (add_le_add hLowNorm hHighNorm)).trans_eq (by ring)⟩

/-- A fixed physical floor for the outer map and the homogeneous radial
price on that interval give uniform scaled graph propagation. On the
complement, sufficiently high input graph order pays the laboratory
graph loss of the exact outer-then-radial product. -/
theorem rareReturn_reached_outer_radial_carry (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Qₒ : Unitary x.H x.H) {d a K : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hOuter : ∀ u, boundedEnergy x d u → Qₒ u = u)
    (hLow : ∀ {u w : x.H.E}, boundedEnergy x d u →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) u w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) (f.radial u) z ∧ ‖z‖ ≤ K*‖w‖)
    (hControl : GraphControl x.F.energy (Qₒ.trans f.radial)) :
    ∃ q C : ℝ, a ≤ q ∧ 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.fock (L*c.hbar)).energy.power q) v z →
      (S.fock (L*c.hbar)).energy.graphBound a (f.radial (Qₒ v)) (C*‖z‖) := by
  apply rareReturn_scaled_carry_of_low_homogeneous S hF (Qₒ.trans f.radial) hd ha hK _ hControl
  intro u w hu hw
  simpa only [LinearIsometryEquiv.trans_apply, hOuter u hu] using hLow hu hw

end QG.Scalar.Fields
