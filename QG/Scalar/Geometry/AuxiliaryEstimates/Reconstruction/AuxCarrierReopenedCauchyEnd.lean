import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCauchyReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSharpCauchyTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorConserved
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEntranceCharge

/-! Sharp metric and scalar Cauchy ends on the literal changed slice. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Fields

open private ScaledExterior LabDecays.scaled rapid_scaled ScaledExterior.add word_prod
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferExteriorBackground
open private word_dilate from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordEquation
open private auxiliary_value_words auxiliary_rate_words auxiliary_rateWord_norm
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferHigherDecay
open private slotValueMap slotValueMap_norm_le_of_bounds
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private densityValuePerturbation_shiftJet scaleRates_shiftJet_entry
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
open private spatialDifferentialWord_const_smul
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private inverse_power_endRateWeight
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpWords
open private norm_spatialDifferentialWord_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeWords
open private carrierExteriorField_contDiffOn
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

set_option maxHeartbeats 2800000

/-- On unit directions the rescaled values through order four and the
rescaled velocities through order three are uniformly `O(1/r)`. -/
theorem CarrierOfferFourierReopening.sharp_rescaled_cauchy {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {p : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I p) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    {τ : ℝ} {F : Development} (h : HasReopenedOfferJet c v (Z θ) t (A.auxiliary θ) τ F) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (x : Space3), R ≤ r → ‖x‖ = 1 →
      ∀ j : ReducedComponent,
        (∀ w : List Axis, w.length ≤ 4 →
          ‖spatialDifferentialWord (fun y => carrierField F j (τ,r • y)) w x‖ ≤ C/r) ∧
        (∀ w : List Axis, w.length ≤ 3 →
          ‖spatialDifferentialWord (fun y => r * d4 (carrierField F j) 0 (τ,r • y)) w x‖ ≤ C/r) := by
  obtain ⟨Ra,Ba,hRa,hBa,hAux⟩ := A.auxiliary_sharp_through_four hJ hv θ hFlight ht hOld
  obtain ⟨Rb,Bb,hRb,hBb,hBack⟩ := exists_reopenedOffer_annularWordBackground hFlight ht hv hOld 4
  have hScalar : ScaledExterior 0 4 (reopenedOfferScalar v (Z θ) t) := by
    apply ScaledExterior.add _ (rapid_scaled (hv.2 sc).1 (v.regular sc).1 0 4)
    exact LabDecays.scaled
      (contDiff_iff_contDiffAt.mpr fun x =>
        (hFlight.scalar (t,x) ht 4).comp x (contDiffAt_const.prodMk contDiffAt_id))
      (hFlight.matter t ht).1
  obtain ⟨hφ,Rφ,Bφ,hRφ,hBφ,hPhi⟩ := hScalar
  obtain ⟨δ,K,hδ,hK,hRead⟩ := exists_changedCauchy_rescaled_readout c 3
  let L := ‖slotValueMap‖ + ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hSum : 0 ≤ ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ := by positivity
  have hL : 0 ≤ L := add_nonneg (norm_nonneg _) hSum
  have hSlot : ‖slotValueMap‖ ≤ L := le_add_of_nonneg_right hSum
  have hRate (i : RateIndex) : (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) ≤ L :=
    (Finset.single_le_sum
      (f := fun i : RateIndex => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  let M := 1 + Bb + L*Ba + Bφ
  have hM : 0 < M := by dsimp [M]; positivity
  have hMb : Bb + L*Ba ≤ M := by dsimp [M]; linarith
  have hMφ : Bφ ≤ M := le_add_of_nonneg_left (by dsimp [L]; positivity)
  let ε := min (δ/2) (1 / (3 : ℝ)^4)
  have hε : 0 < ε := lt_min (half_pos hδ) (by positivity)
  let R := max (max Ra (max Rb Rφ)) (M/ε)
  have hR : 1 ≤ R := hRa.trans ((le_max_left ..).trans (le_max_left ..))
  refine ⟨R,K*M,hR,mul_nonneg hK hM.le,?_⟩
  intro r x hr hx j
  have hrp := zero_lt_one.trans_le (hR.trans hr)
  have hra : Ra ≤ r := (le_max_left ..).trans ((le_max_left ..).trans hr)
  have hrb : Rb ≤ r := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans hr))
  have hrφ : Rφ ≤ r := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_left ..).trans hr))
  have hx' : (1/2 : ℝ) ≤ ‖x‖ := by rw [hx]; norm_num
  have hFar : ‖r • x‖ = r := by rw [norm_smul,Real.norm_of_nonneg hrp.le,hx,mul_one]
  let G := M/r
  have hG : 0 < G := div_pos hM hrp
  have hGε : G ≤ ε := (div_le_iff₀ hrp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hr))
  have hGδ : G < δ := (hGε.trans (min_le_left ..)).trans_lt (half_lt_self hδ)
  have hSize : (3 : ℝ)^(3+1) * G ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (3 : ℝ)^4)]
    exact hGε.trans (min_le_right ..)
  let a := A.auxiliary θ
  let b := dilatedAux a r
  let Hb := fun y => densityValuePerturbation ((offerDensityValues (Z θ) (t,r • y)).shiftBy
    (restartFreeValueIncrement c v (r • y)) 1)
  let Db := fun y => scaleRates r ((offerDensityRates c (Z θ) (t,r • y)).shiftBy
    (restartFreeRateIncrement c v (r • y)) 1)
  let H := fun y => densityValuePerturbation (reopenedOfferValues c v (Z θ) t a (r • y))
  let D := fun i y => (scaleRates r (reopenedOfferRates c v (Z θ) t a (r • y))).entry i
  let Φ := fun y => reopenedOfferScalar v (Z θ) t (r • y)
  have hHa (l : AuxiliarySlot) : ContDiff ℝ 4 (auxiliarySlot a l) := (A.auxiliary_regular θ l).of_le (by decide)
  have hHb (l : AuxiliarySlot) : ContDiff ℝ (↑(3+1) : ℕ∞ω) (auxiliarySlot b l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (hHa l).comp (contDiff_id.const_smul r)
  have hAuxWords (w : List Axis) (hw : w.length ≤ 4) (l : AuxiliarySlot) :
      ‖spatialDifferentialWord (auxiliarySlot b l) w x‖ ≤ Ba/r := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _),word_dilate r w ((hHa l).of_le (by exact_mod_cast hw)),
      Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hrp.le _)]
    have hPoint := hAux (r • x) (by simpa only [hFar] using hra) w hw l
    rw [hFar] at hPoint
    refine (mul_le_mul_of_nonneg_left hPoint (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hBack' := hBack r x hrb hx'
  have hV : ReopenedOfferWordBound Hb x 4 (Bb/r) := hBack'.1.2
  have hW (i : RateIndex) : ReopenedOfferWordBound (fun y => (Db y).entry i) x 4 (Bb/r) := (hBack'.2 i).2
  have hHeq : H = Hb + slotValueMap ∘ (fun y l => auxiliarySlot b l y) :=
    funext fun y => densityValuePerturbation_shiftJet _ a (r • y)
  have hDeq (i : RateIndex) :
      D i = (fun y => (Db y).entry i) + (fun y => ∑ l : AuxiliarySlot × Axis,
        partialD (auxiliarySlot b l.1) l.2 y * rateGradientEntry l i) :=
    funext fun y => scaleRates_shiftJet_entry (fun l => (hHa l).of_le (by decide)) _ r i y
  have hH := auxiliary_value_words (r := r) hHa Hb hV.1
  dsimp only at hH
  rw [← hHeq] at hH
  have hD (i : RateIndex) := auxiliary_rate_words (n := 3) hHb _
    ((hW i).1.of_le (by decide)) i
  have hDreg (i : RateIndex) : ContDiff ℝ 3 (D i) := by rw [hDeq]; exact (hD i).1
  have hCost {l : ℝ} (hl : l ≤ L) : Bb/r + l*(Ba/r) ≤ G := by
    refine (add_le_add (le_refl (Bb/r)) (mul_le_mul_of_nonneg_right hl (div_nonneg hBa hrp.le))).trans ?_
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hMb hrp.le
  have hHwords (w : List Axis) (hw : w.length ≤ 4) : ‖spatialDifferentialWord H w x‖ ≤ G := by
    rw [hH.2 w hw x]
    exact (norm_add_le _ _).trans ((add_le_add (hV.2 w hw)
      (slotValueMap_norm_le_of_bounds (Ba/r) (div_nonneg hBa hrp.le) _
        (hAuxWords w hw))).trans (hCost hSlot))
  have hDwords (i : RateIndex) (w : List Axis) (hw : w.length ≤ 3) :
      ‖spatialDifferentialWord (D i) w x‖ ≤ G := by
    rw [hDeq, (hD i).2 w hw x]
    exact (norm_add_le _ _).trans ((add_le_add ((hW i).2 w (by omega))
      (auxiliary_rateWord_norm b w x i
        (fun l => hAuxWords (w ++ [l.2]) (by simp; omega) l.1))).trans (hCost (hRate i)))
  have hΦreg : ContDiff ℝ 4 Φ := hφ.comp (contDiff_id.const_smul r)
  have hU (w : List Axis) (hw : w.length ≤ 4) :
      ‖spatialDifferentialWord (fun y => (H y,Φ y)) w x‖ ≤ G := by
    rw [word_prod hH.1 hΦreg w hw,Prod.norm_def]
    refine max_le (hHwords w hw) ?_
    exact (by simpa only [pow_zero,one_smul] using hPhi r x hrφ hx' w hw :
        ‖spatialDifferentialWord Φ w x‖ ≤ Bφ/r).trans (div_le_div_of_nonneg_right hMφ hrp.le)
  obtain ⟨hValue,hVelocity⟩ := hRead h r x (hH.1.prodMk hΦreg) hDreg hG hSize hGδ hU hDwords j
  exact ⟨fun w hw => (hValue w hw).trans_eq (mul_div_assoc _ _ _).symm,
    fun w hw => (hVelocity w hw).trans_eq (mul_div_assoc _ _ _).symm⟩

private theorem physical_word_of_rescaled {f : Function3} (w : List Axis)
    (hf : ContDiff ℝ (w.length : ℕ∞ω) f) (m : ℕ) {r C : ℝ} {x z : Space3}
    (hr : 0 < r) (hz : r • z = x)
    (h : ‖spatialDifferentialWord (fun y => r^m * f (r • y)) w z‖ ≤ C/r) :
    ‖spatialDifferentialWord f w x‖ ≤ C/r^(w.length+(m+1)) := by
  change ‖spatialDifferentialWord (r^m • fun y => f (r • y)) w z‖ ≤ C/r at h
  rw [spatialDifferentialWord_const_smul, word_dilate r w hf, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.le _),hz] at h
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  rw [show w.length+(m+1) = m+w.length+1 by omega, pow_succ,
    ← mul_assoc, mul_comm (_ : ℝ) (r^(m+w.length))]
  exact (le_div_iff₀ hr).mp h

private theorem compact_and_far_words (f : ReducedComponent → Function3) (q n : ℕ)
    (hf : ∀ j, ContDiff ℝ (n : ℕ∞ω) (f j)) {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hFar : ∀ (x : Space3), R ≤ ‖x‖ → ∀ j (w : List Axis), w.length ≤ n →
      ‖spatialDifferentialWord (f j) w x‖ ≤ C/‖x‖^(w.length+q)) :
    ∃ B ≥ 0, ∀ (x : Space3) j (w : List Axis), w.length ≤ n →
      ‖spatialDerivative (f j) w x‖ ≤ B * Lab.endRateWeight x^(w.length+q) := by
  classical
  have hBound (i : ReducedComponent × Fin (n+1)) :=
    (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn
      ((hf i.1).continuous_iteratedFDeriv
        (show ((i.2 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) by exact_mod_cast (Nat.le_of_lt_succ i.2.isLt))).continuousOn
  choose D hD using hBound
  let K := ∑ i, max 0 (D i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => le_max_left ..
  have hDK (i : ReducedComponent × Fin (n+1)) : D i ≤ K :=
    (le_max_right _ _).trans (Finset.single_le_sum (f := fun i => max 0 (D i))
      (fun _ _ => le_max_left ..) (Finset.mem_univ i))
  refine ⟨max (K*(1+R)^(n+q)) (2^(n+q)*C),le_trans (by positivity) (le_max_right ..),?_⟩
  intro x j w hw
  change ‖spatialDifferentialWord (f j) w x‖ ≤ _
  by_cases hx : R ≤ ‖x‖
  · refine ((hFar x hx j w hw).trans (inverse_power_endRateWeight q w.length hR hC hx)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hw q)) hC).trans
        (le_max_right ..)) (by positivity)
  · let i : ReducedComponent × Fin (n+1) := (j, ⟨w.length, Nat.lt_succ_of_le hw⟩)
    have hx' : x ∈ closedBall (0 : Space3) R := by
      simpa only [mem_closedBall,dist_zero_right] using (le_of_not_ge hx)
    have hm := ((norm_spatialDifferentialWord_le w ((hf j).of_le (by exact_mod_cast hw)) x).trans
      (hD i x hx')).trans (hDK i)
    refine hm.trans ?_
    rw [Lab.endRateWeight,inv_pow,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ K*(1+R)^(w.length+q) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) (le_of_not_ge hx)) _) hK
      _ ≤ K*(1+R)^(n+q) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hR]) (Nat.add_le_add_right hw q)) hK
      _ ≤ _ := le_max_left ..

/-- All Cauchy words of total order at most four with at most one time
index on the changed slice have the weights required by ADM conservation. -/
theorem CarrierOfferFourierReopening.sharp_cauchy_end {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {p : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I p) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    {τ : ℝ} {F : Development} (h : HasReopenedOfferJet c v (Z θ) t (A.auxiliary θ) τ F)
    {O : Set ScalarModel.Four} (hO : IsOpen O) (hSlice : ∀ x : Space3, (τ,x) ∈ O)
    (hReg : ∀ j, ContDiffOn ℝ 4 (carrierField F j) O) :
    ∃ C ≥ 0, ∀ x j (L : List Index), L.length ≤ 4 → L.count 0 ≤ 1 →
      ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * Lab.endRateWeight x^(L.length+1) := by
  obtain ⟨R,C,hR,hC,hRescale⟩ := A.sharp_rescaled_cauchy hJ hv θ hFlight ht hOld h
  let f (j : ReducedComponent) : Function3 := fun x => carrierField F j (τ,x)
  let g (j : ReducedComponent) : Function3 := fun x => d4 (carrierField F j) 0 (τ,x)
  have hf (j : ReducedComponent) : ContDiff ℝ 4 (f j) :=
    contDiff_iff_contDiffAt.mpr fun x => ((hReg j).contDiffAt (hO.mem_nhds (hSlice x))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg (j : ReducedComponent) : ContDiff ℝ 3 (g j) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((contDiffOn_d4_of_succ hO (hReg j) 0).contDiffAt (hO.mem_nhds (hSlice x))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hFar (x : Space3) (hx : R ≤ ‖x‖) (j : ReducedComponent) :
      (∀ w : List Axis, w.length ≤ 4 →
        ‖spatialDifferentialWord (f j) w x‖ ≤ C/‖x‖^(w.length+1)) ∧
      (∀ w : List Axis, w.length ≤ 3 →
        ‖spatialDifferentialWord (g j) w x‖ ≤ C/‖x‖^(w.length+2)) := by
    let r := ‖x‖
    let z := r⁻¹ • x
    have hr : 0 < r := zero_lt_one.trans_le (hR.trans hx)
    have hz : ‖z‖ = 1 := by
      rw [show z = r⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    have hz' : r • z = x := by dsimp only [z]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    obtain ⟨hValue,hVelocity⟩ := hRescale r z hx hz j
    exact ⟨fun w hw => physical_word_of_rescaled w ((hf j).of_le (by exact_mod_cast hw)) 0 hr hz'
        (by simpa only [pow_zero,one_mul] using hValue w hw),
      fun w hw => physical_word_of_rescaled w ((hg j).of_le (by exact_mod_cast hw)) 1 hr hz'
        (by simpa only [pow_one] using hVelocity w hw)⟩
  obtain ⟨Cf,hCf,hValue⟩ := compact_and_far_words f 1 4 hf hR hC (fun x hx j => (hFar x hx j).1)
  obtain ⟨Cg,_,hVelocity⟩ := compact_and_far_words g 2 3 hg hR hC (fun x hx j => (hFar x hx j).2)
  refine ⟨max Cf Cg,hCf.trans (le_max_left ..),fun x j L hL hCount => ?_⟩
  apply CarrierCauchyJetEq.endWord_bound_of_spatial_profiles (G := F) (s := τ) hO hSlice
    (fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩) ((hReg j).of_le (by exact_mod_cast hL)) hCount _ _ x
  · intro y w hw
    rw [← hw]
    exact (hValue y j w (hw.le.trans hL)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by unfold Lab.endRateWeight; positivity))
  · intro y w hw
    have he : w.length+2 = L.length+1 := by omega
    rw [← he]
    exact (hVelocity y j w (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold Lab.endRateWeight; positivity))

/-- Given the signed glued development and its uniform low derivative cap,
transport the charged Fourier entrance's ADM four-vector on the same slab. -/
theorem exists_carrierReopened_conserved_of_glued (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {S Q η κ ξ t ρ : ℝ} {J V W : ℝ≥0∞} {v : CarrierData} {Z F : ℝ → Development},
      ∀ (A : CarrierOfferFourierReopening c S Q η κ J v Z t), J < (∞ : ℝ≥0∞) →
      RestartInput S ξ v →
      ∀ (E : CarrierReopenedFourierEntrance c Q t (-1) v Z A.auxiliary V W),
      CarrierWholeSpaceSlab c ρ E.extension F → Icc a b ⊆ Ioo (-ρ) ρ → 0 ∈ Icc a b →
      ∀ (θ : ℝ) {I : Set ℝ} {p q : ScalarModel.Four}, Lab.Flight c (Z θ) I p → t ∈ I →
      RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) →
      RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (A.auxiliary θ))
        (reopenedOfferRates c v (Z θ) t (A.auxiliary θ)) (reopenedOfferScalar v (Z θ) t) →
      (∀ i j, ContDiffOn ℝ 5 (fun x => (F θ).1 x i j) (carrierSignedSlab ρ)) →
      ContDiffOn ℝ 5 (F θ).2 (carrierSignedSlab ρ) →
      (∀ p ∈ carrierSignedSlab ρ, ‖fun j => carrierField (F θ) j p‖ < ε) →
      ∀ B ≥ 0, (∀ s ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField (F θ) j) (s,x)‖ ≤ B) →
      Lab.EndCharge c (E.extension θ) (-1) q → ∀ s ∈ Icc a b, Lab.EndCharge c (F θ) s q := by
  obtain ⟨ε,hε,hConserve⟩ := exists_carrierEndCharge_of_sharp_cauchy c a b
  refine ⟨ε,hε,?_⟩
  intro S Q η κ ξ t ρ J V W v Z F A hJ hv E hGlue hClosed hZero θ I p q hFlight ht hOld hNew
    hg hφ hSmall B hB hCap hCharge
  have hO := isOpen_carrierSignedSlab ρ
  have hSlice (x : Space3) : (0,x) ∈ carrierSignedSlab ρ := ⟨hClosed hZero, mem_univ _⟩
  have hMatch := hGlue.entrance θ
  have hJet := (E.jet θ).of_matchingJet hMatch
  have hReg (j : ReducedComponent) : ContDiffOn ℝ 4 (carrierField (F θ) j) (carrierSignedSlab ρ) :=
    (carrierExteriorField_contDiffOn hg hφ j).of_le (by decide)
  obtain ⟨C,hC,hWords⟩ := A.sharp_cauchy_end hJ hv θ hFlight ht hOld hJet hO hSlice hReg
  have hEntranceCharge := E.endCharge_of_matchingJet hNew
    (fun x i j => ((hg i j).contDiffAt (hO.mem_nhds (hSlice x))).of_le (by decide)) hMatch hCharge
  have hSym (p : ScalarModel.Four) (hp : p.1 ∈ Ioo (-ρ) ρ) : ((F θ).1 p).IsSymm := by
    obtain ⟨hPos,_,hAssemble,_,_⟩ := hGlue.adm θ p ⟨hp,mem_univ _⟩
    exact hAssemble.symm ▸ ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  exact hConserve isOpen_Ioo hClosed hg hφ hSym
    (fun p hp => hGlue.harmonic θ p ⟨hp,mem_univ _⟩)
    (fun p hp => hGlue.reduced θ p ⟨hp,mem_univ _⟩)
    (fun p hp => hSmall p ⟨hp,mem_univ _⟩) hB hC hZero hCap hWords hEntranceCharge

end QG.Scalar.Geometry.AuxiliaryPrice
