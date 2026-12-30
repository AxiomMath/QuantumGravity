import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferAllOrders
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCauchyEnd
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFlight

/-! All-order metric and scalar Cauchy ends on the literal changed slice. -/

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
open private physical_word_of_rescaled compact_and_far_words from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCauchyEnd
open private carrierExteriorField_contDiffOn
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

set_option maxHeartbeats 2800000

/-- On unit directions the rescaled values through order `n+1` and the
rescaled velocities through order `n` are uniformly `O(1/r)`. -/
theorem CarrierOfferFourierReopening.sharp_rescaled_cauchy_all_orders {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {p : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I p) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hSmooth : ∀ θ j, ContDiff ℝ (∞ : ℕ∞ω) (auxiliarySlot (A.auxiliary θ) j)) (n : ℕ)
    {τ : ℝ} {F : Development} (h : HasReopenedOfferJet c v (Z θ) t (A.auxiliary θ) τ F) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (x : Space3), R ≤ r → ‖x‖ = 1 →
      ∀ j : ReducedComponent,
        (∀ w : List Axis, w.length ≤ n+1 →
          ‖spatialDifferentialWord (fun y => carrierField F j (τ,r • y)) w x‖ ≤ C/r) ∧
        (∀ w : List Axis, w.length ≤ n →
          ‖spatialDifferentialWord (fun y => r * d4 (carrierField F j) 0 (τ,r • y)) w x‖ ≤ C/r) := by
  obtain ⟨Ra,Ba,hRa,hBa,hAux⟩ := A.auxiliary_sharp_all_orders hJ hv θ hFlight ht hOld hSmooth (n+1)
  obtain ⟨Rb,Bb,hRb,hBb,hBack⟩ := exists_reopenedOffer_annularWordBackground hFlight ht hv hOld (n+1)
  have hScalar : ScaledExterior 0 (n+1) (reopenedOfferScalar v (Z θ) t) := by
    apply ScaledExterior.add _ (rapid_scaled (hv.2 sc).1 (v.regular sc).1 0 (n+1))
    exact LabDecays.scaled
      (contDiff_iff_contDiffAt.mpr fun x =>
        (hFlight.scalar (t,x) ht (n+1)).comp x (contDiffAt_const.prodMk contDiffAt_id))
      (hFlight.matter t ht).1
  obtain ⟨hφ,Rφ,Bφ,hRφ,hBφ,hPhi⟩ := hScalar
  obtain ⟨δ,K,hδ,hK,hRead⟩ := exists_changedCauchy_rescaled_readout c n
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
  let ε := min (δ/2) (1 / (3 : ℝ)^(n+1))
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
  have hSize : (3 : ℝ)^(n+1) * G ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (3 : ℝ)^(n+1))]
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
  have hHa (l : AuxiliarySlot) : ContDiff ℝ (↑(n+1) : ℕ∞ω) (auxiliarySlot a l) := (hSmooth θ l).of_le (by simp)
  have hHb (l : AuxiliarySlot) : ContDiff ℝ (↑(n+1) : ℕ∞ω) (auxiliarySlot b l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (hHa l).comp (contDiff_id.const_smul r)
  have hAuxWords (w : List Axis) (hw : w.length ≤ n+1) (l : AuxiliarySlot) :
      ‖spatialDifferentialWord (auxiliarySlot b l) w x‖ ≤ Ba/r := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _),word_dilate r w ((hHa l).of_le (by exact_mod_cast hw)),
      Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hrp.le _)]
    have hPoint := hAux (r • x) (by simpa only [hFar] using hra) w hw l
    rw [hFar] at hPoint
    refine (mul_le_mul_of_nonneg_left hPoint (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hBack' := hBack r x hrb hx'
  have hV : ReopenedOfferWordBound Hb x (n+1) (Bb/r) := hBack'.1.2
  have hW (i : RateIndex) : ReopenedOfferWordBound (fun y => (Db y).entry i) x (n+1) (Bb/r) := (hBack'.2 i).2
  have hHeq : H = Hb + slotValueMap ∘ (fun y l => auxiliarySlot b l y) :=
    funext fun y => densityValuePerturbation_shiftJet _ a (r • y)
  have hDeq (i : RateIndex) :
      D i = (fun y => (Db y).entry i) + (fun y => ∑ l : AuxiliarySlot × Axis,
        partialD (auxiliarySlot b l.1) l.2 y * rateGradientEntry l i) :=
    funext fun y => scaleRates_shiftJet_entry (fun l => (hHa l).of_le (by exact_mod_cast (show 1 ≤ n+1 by omega))) _ r i y
  have hH := auxiliary_value_words (r := r) hHa Hb hV.1
  dsimp only at hH
  rw [← hHeq] at hH
  have hD (i : RateIndex) := auxiliary_rate_words (n := n) hHb _
    ((hW i).1.of_le (by exact_mod_cast (Nat.le_succ n))) i
  have hDreg (i : RateIndex) : ContDiff ℝ (n : ℕ∞ω) (D i) := by rw [hDeq]; exact (hD i).1
  have hCost {l : ℝ} (hl : l ≤ L) : Bb/r + l*(Ba/r) ≤ G := by
    refine (add_le_add (le_refl (Bb/r)) (mul_le_mul_of_nonneg_right hl (div_nonneg hBa hrp.le))).trans ?_
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hMb hrp.le
  have hHwords (w : List Axis) (hw : w.length ≤ n+1) : ‖spatialDifferentialWord H w x‖ ≤ G := by
    rw [hH.2 w hw x]
    exact (norm_add_le _ _).trans ((add_le_add (hV.2 w hw)
      (slotValueMap_norm_le_of_bounds (Ba/r) (div_nonneg hBa hrp.le) _
        (hAuxWords w hw))).trans (hCost hSlot))
  have hDwords (i : RateIndex) (w : List Axis) (hw : w.length ≤ n) :
      ‖spatialDifferentialWord (D i) w x‖ ≤ G := by
    rw [hDeq, (hD i).2 w hw x]
    exact (norm_add_le _ _).trans ((add_le_add ((hW i).2 w (by omega))
      (auxiliary_rateWord_norm b w x i
        (fun l => hAuxWords (w ++ [l.2]) (by simp; omega) l.1))).trans (hCost (hRate i)))
  have hΦreg : ContDiff ℝ (↑(n+1) : ℕ∞ω) Φ := hφ.comp (contDiff_id.const_smul r)
  have hU (w : List Axis) (hw : w.length ≤ n+1) :
      ‖spatialDifferentialWord (fun y => (H y,Φ y)) w x‖ ≤ G := by
    rw [word_prod hH.1 hΦreg w hw,Prod.norm_def]
    refine max_le (hHwords w hw) ?_
    exact (by simpa only [pow_zero,one_smul] using hPhi r x hrφ hx' w hw :
        ‖spatialDifferentialWord Φ w x‖ ≤ Bφ/r).trans (div_le_div_of_nonneg_right hMφ hrp.le)
  obtain ⟨hValue,hVelocity⟩ := hRead h r x (hH.1.prodMk hΦreg) hDreg hG hSize hGδ hU hDwords j
  exact ⟨fun w hw => (hValue w hw).trans_eq (mul_div_assoc _ _ _).symm,
    fun w hw => (hVelocity w hw).trans_eq (mul_div_assoc _ _ _).symm⟩

/-- The physical sharp Cauchy end at every fixed finite order on the changed slice. -/
theorem CarrierOfferFourierReopening.sharp_cauchy_end_all_orders {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {p : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I p) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hSmooth : ∀ θ j, ContDiff ℝ (∞ : ℕ∞ω) (auxiliarySlot (A.auxiliary θ) j)) (n : ℕ)
    {τ : ℝ} {F : Development} (h : HasReopenedOfferJet c v (Z θ) t (A.auxiliary θ) τ F)
    {O : Set ScalarModel.Four} (hO : IsOpen O) (hSlice : ∀ x : Space3, (τ,x) ∈ O)
    (hReg : ∀ j, ContDiffOn ℝ (↑(n+1) : ℕ∞ω) (carrierField F j) O) :
    ∃ C ≥ 0, ∀ x j (L : List Index), L.length ≤ n → L.count 0 ≤ 1 →
      ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * Lab.endRateWeight x^(L.length+1) := by
  obtain ⟨R,C,hR,hC,hRescale⟩ := A.sharp_rescaled_cauchy_all_orders hJ hv θ hFlight ht hOld hSmooth n h
  let f (j : ReducedComponent) : Function3 := fun x => carrierField F j (τ,x)
  let g (j : ReducedComponent) : Function3 := fun x => d4 (carrierField F j) 0 (τ,x)
  have hf (j : ReducedComponent) : ContDiff ℝ (↑(n+1) : ℕ∞ω) (f j) :=
    contDiff_iff_contDiffAt.mpr fun x => ((hReg j).contDiffAt (hO.mem_nhds (hSlice x))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg (j : ReducedComponent) : ContDiff ℝ (n : ℕ∞ω) (g j) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((contDiffOn_d4_of_succ hO (hReg j) 0).contDiffAt (hO.mem_nhds (hSlice x))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hFar (x : Space3) (hx : R ≤ ‖x‖) (j : ReducedComponent) :
      (∀ w : List Axis, w.length ≤ n+1 →
        ‖spatialDifferentialWord (f j) w x‖ ≤ C/‖x‖^(w.length+1)) ∧
      (∀ w : List Axis, w.length ≤ n →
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
  obtain ⟨Cf,hCf,hValue⟩ := compact_and_far_words f 1 (n+1) hf hR hC (fun x hx j => (hFar x hx j).1)
  obtain ⟨Cg,_,hVelocity⟩ := compact_and_far_words g 2 n hg hR hC (fun x hx j => (hFar x hx j).2)
  refine ⟨max Cf Cg,hCf.trans (le_max_left ..),fun x j L hL hCount => ?_⟩
  apply CarrierCauchyJetEq.endWord_bound_of_spatial_profiles (G := F) (s := τ) hO hSlice
    (fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩) ((hReg j).of_le (by exact_mod_cast (hL.trans (Nat.le_succ n)))) hCount _ _ x
  · intro y w hw
    rw [← hw]
    exact (hValue y j w (hw.le.trans (hL.trans (Nat.le_succ n)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by unfold Lab.endRateWeight; positivity))
  · intro y w hw
    have he : w.length+2 = L.length+1 := by omega
    rw [← he]
    exact (hVelocity y j w (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold Lab.endRateWeight; positivity))

end QG.Scalar.Geometry.AuxiliaryPrice
