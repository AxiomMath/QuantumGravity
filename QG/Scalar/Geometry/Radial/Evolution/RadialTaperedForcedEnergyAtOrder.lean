import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedSignedEnergy
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTaperAtOrder
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePair
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate
import QG.Scalar.Geometry.Radial.Evolution.RadialSpatialWeight
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalLeibniz
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedEnergyPairing
import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedFlow

/-! Cutoff-uniform fixed-order energy for the signed projected band equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_doubled_pair_abs from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePair
open private mulAmp mulAmp_X from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem taperSmoothEnergy {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) {w : Amp} (hw : SmoothEnergy w) :
    SmoothEnergy (weightedAmp w χ) := by
  let f (k : Space3) : ℂ := χ k
  have hM : Measurable f := Complex.continuous_ofReal.measurable.comp hχM
  have hB (k : Space3) : ‖f k‖ ≤ 1 := by
    rw [show f k = (χ k : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (hχ k).1]
    exact (hχ k).2
  exact fun n => mulAmp_X (hw n) hM hB

private theorem toEnergy_taper (w : Amp) (χ : Space3 → ℝ) :
    toEnergy units (weightedAmp w χ) = weightedAmp (toEnergy units w) χ := by
  funext k
  simp only [toEnergy,weightedAmp,smul_comm (Real.sqrt (_ * ‖k‖))]

/-- The signed energy of the two-sided tapered equation with additive
forcing in the completed phase. Both coefficients are uniform over
tapers satisfying a common difference bound. -/
theorem radial_tapered_forced_energy_at_order_of_pairing
    (order : ℕ) (A : Canonical.BH.Continuation g J) (d : ℝ) {T C : ℝ}
    (hT : 0 ≤ T)
    (hPairing : ∃ L ≥ (0 : ℝ), ∀ a ∈ Icc (d-T) (d+T), ∀ (w v : Amp),
      SmoothEnergy (toEnergy units w) → SmoothEnergy v →
      RadialAffinePhaseRate A a (toEnergy units w) (coordinates 6 v) →
      ∀ S : RadialEnergySlot order → PhysicalL2 →L[ℝ] PhysicalL2,
        (∀ i z, ⇑(S i z) =ᵐ[volume] fun x =>
          Real.sqrt (radialPrincipalWeight A a x i.1.2 i.2) * z x) →
        let U (i : RadialEnergySlot order) :=
          S i (radialRawProfileCLM i (coordinates order (toEnergy units w)))
        |2 * ∑ i, ⟪U i,S i (radialRawProfileCLM i (coordinates order v))⟫_ℝ| ≤
          L * ∑ i, ‖U i‖ ^ 2)
    (hCommutator : ∃ N ≥ (0 : ℝ), ∀ a ∈ Icc (d-T) (d+T), ∀ (χ : Space3 → ℝ)
      (hχM : Measurable χ) (hχ : ∀ k, χ k ∈ Icc 0 1),
      (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w v : Amp), SmoothEnergy w → SmoothEnergy v →
      RadialAffinePhaseRate A a w (coordinates 6 v) →
      ∀ (i : RadialEnergySlot order) {E : ℝ}
        (hW : AEStronglyMeasurable (fun x => radialPrincipalWeight A a x i.1.2 i.2) volume)
        (hWbd : ∀ᵐ x ∂volume, ‖radialPrincipalWeight A a x i.1.2 i.2‖ ≤ E),
        let Q := radialPhysicalTaper hχM hχ
        let H := radialSpatialWeight hW hWbd
        let f := radialRawProfileCLM i (coordinates order v)
        ‖Q (H f) - H (Q f)‖ ≤ (1+E)*N*xNorm order w) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ (χ : Space3 → ℝ), Measurable χ →
      (∀ k, χ k ∈ Icc 0 1) → (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w v : ℝ → Amp) (F : ℝ → Phase) {B : ℝ}, 0 ≤ B →
        (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧ SmoothEnergy (v s) ∧
          RadialAffinePhaseRate A (d+s) (weightedAmp (toEnergy units (w s)) χ) (coordinates 6 (v s)) ∧
          HasDerivAt (fun r => coordinates order (toEnergy units (w r)))
            (coordinates order (weightedAmp (v s) χ) + F s) s ∧ ‖F s‖ ≤ B) →
      ∀ s ∈ Icc (-T) T, xNorm order (toEnergy units (w s)) ^ 2 ≤
        C₀ * xNorm order (toEnergy units (w 0)) ^ 2 + C₁ * B ^ 2 := by
  let K := Icc (d-T) (d+T)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨N,hN,hComm⟩ := hCommutator
  obtain ⟨L,hL,hPrincipal⟩ := hPairing
  obtain ⟨m,hm,M,hM,hNorm⟩ := radial_symmetrized_norm_comparison_at_order_on_compact A hK order
  obtain ⟨m₀,hm₀,M₀,_,hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨D₀,_,hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨E,hE,hTime⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A hK
  let D := max E (Real.sqrt M₀)
  have hD : 0 ≤ D := hE.trans (le_max_left _ _)
  let I := (Fintype.card (RadialEnergySlot order) : ℝ)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  let G := L*D^2 + 1 + I*((1+D^2)*N)^2*(D^2/m) + D^2 + D^2
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let J₀ := I * (2*D)^2
  have hJ₀ : 0 ≤ J₀ := mul_nonneg hI (sq_nonneg _)
  let k := G*(2/m)+1
  have hk : 0 ≤ k := add_nonneg (mul_nonneg hG (div_nonneg (by norm_num) hm.le)) zero_le_one
  let X := Real.exp ((1+k)*T)
  refine ⟨M * X / m, by positivity, J₀ * X / m, by positivity,
    fun χ hχM hχ hEven hSymbol w v F B hB hRate s hs => ?_⟩
  let Q := radialPhysicalTaper hχM hχ
  let z (r : ℝ) := toEnergy units (w r)
  let z₁ (r : ℝ) := weightedAmp (z r) χ
  let w₁ (r : ℝ) := weightedAmp (w r) χ
  let u (r : ℝ) (i : RadialEnergySlot order) := radialRawProfileCLM i (coordinates order (z r))
  let f (r : ℝ) (i : RadialEnergySlot order) := radialRawProfileCLM i (coordinates order (v r))
  have ht (r : ℝ) (hr : r ∈ Icc (-T) T) : d+r ∈ K :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hz (r) (hr : r ∈ Icc (-T) T) : SmoothEnergy (z r) := (hRate r hr).1
  have hz₁ (r) (hr : r ∈ Icc (-T) T) : SmoothEnergy (z₁ r) :=
    taperSmoothEnergy hχM hχ (hz r hr)
  obtain ⟨U,V,hUV⟩ := radial_symmetrized_profiles_strong_time_at_order order A d T w
    (fun r => coordinates order (weightedAmp (v r) χ) + F r) hz
      (fun r hr => (hRate r hr).2.2.2.1)
  let Energy (r : ℝ) := ∑ i, ‖U r i‖ ^ 2
  have hEnergy (r : ℝ) : 0 ≤ Energy r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUVNorm (r : ℝ) (hr : r ∈ Icc (-T) T) :=
    hNorm (d+r) (ht r hr) (w r) (hz r hr) (U r) (fun i => (hUV r hr i).2.1)
  have hRawEnergy (r : ℝ) (hr : r ∈ Icc (-T) T) :
      (∑ i, ‖u r i‖ ^ 2) ≤ (2/m) * Energy r := by
    have hu (i) : ‖u r i‖ = lpNorm (rawRadialProfile (z r) i) 2 volume := by
      rw [← toReal_eLpNorm, ← eLpNorm_congr_ae (radial_raw_profile_clm_ae (hz r hr) i)]
      rfl
    simp only [hu]
    refine (radial_raw_energy_comparison order (hz r hr)).2.trans ?_
    have hx : xNorm order (z r) ^ 2 ≤ Energy r / m :=
      (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using (hUVNorm r hr).1)
    exact (mul_le_mul_of_nonneg_left hx (by norm_num)).trans_eq (by ring)
  have hRateBound (r : ℝ) (hr : r ∈ Icc (-T) T) :
      HasDerivAt Energy (deriv Energy r) r ∧
        |deriv Energy r| ≤ k * Energy r + J₀ * B^2 := by
    let a := d+r
    have ha : a ∈ K := ht r hr
    have hPos (i : RadialEnergySlot order) (x : Space3) :
        0 ≤ radialPrincipalWeight A a x i.1.2 i.2 := hm₀.le.trans (hMargins a ha x i.1.2 i.2).1
    have hW (i : RadialEnergySlot order) :
        AEStronglyMeasurable (fun x => radialPrincipalWeight A a x i.1.2 i.2) volume :=
      (((hJets a ha).2 i.1.2 i.2).smooth 0).continuous.aestronglyMeasurable
    have hS (i : RadialEnergySlot order) :
        AEStronglyMeasurable ((fun x => Real.sqrt (radialPrincipalWeight A a x i.1.2 i.2))) volume :=
      (Real.continuous_sqrt.comp (((hJets a ha).2 i.1.2 i.2).smooth 0).continuous).aestronglyMeasurable
    have hSbd (i : RadialEnergySlot order) : ∀ᵐ x ∂volume, ‖(fun x => Real.sqrt (radialPrincipalWeight A a x i.1.2 i.2)) x‖ ≤ D :=
      .of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt (hMargins a ha x i.1.2 i.2).2).trans (le_max_right _ _)
    have hWbd (i : RadialEnergySlot order) :
        ∀ᵐ x ∂volume, ‖radialPrincipalWeight A a x i.1.2 i.2‖ ≤ D^2 := by
      filter_upwards [hSbd i] with x hx
      rw [Real.norm_of_nonneg (hPos i x)]
      have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
      rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hPos i x)] at h
    let S i := radialSpatialWeight (hS i) (hSbd i)
    let H i := radialSpatialWeight (hW i) (hWbd i)
    let R i := radialSpatialWeight (hTime a ha i.1.2 i.2).1
      (.of_forall ((hTime a ha i.1.2 i.2).2)) (u r i)
    let U₁ i := S i (Q (u r i))
    have hInner (i) : ⇑(U₁ i) =ᵐ[volume] radialSymmetrizedProfile A a (w₁ r) i := by
      have he := radial_raw_profile_taper_at_order hχM hχ hEven (hz r hr) (hz₁ r hr) i
      have hq := radial_raw_profile_clm_ae (hz₁ r hr) i
      rw [he] at hq
      filter_upwards [radialSpatialWeight_apply (hS i) (hSbd i) (Q (u r i)),hq] with x h₁ h₂
      rw [show U₁ i x = _ from h₁,show Q (u r i) x = _ from h₂]
      simp only [radialSymmetrizedProfile,w₁,toEnergy_taper]
      rfl
    have hOuter (i) : U r i = S i (u r i) := by
      apply Lp.ext
      filter_upwards [(hUV r hr i).2.1,radialSpatialWeight_apply (hS i) (hSbd i) (u r i),
        radial_raw_profile_clm_ae (hz r hr) i] with x h₁ h₂ h₃
      rw [h₁,h₂,show u r i x = _ from h₃]
      rfl
    let e (i : RadialEnergySlot order) := S i (radialRawProfileCLM i (F r))
    have hOuterRate (i) : V r i = (S i (Q (f r i)) + R i) + e i := by
      have hTaper := radial_raw_profile_taper_at_order hχM hχ hEven (hRate r hr).2.1
        (taperSmoothEnergy hχM hχ (hRate r hr).2.1) i
      apply Lp.ext
      have hRead := (hUV r hr i).2.2
      rw [map_add, hTaper] at hRead
      filter_upwards [hRead,Lp.coeFn_add (Q (f r i)) (radialRawProfileCLM i (F r)),
        Lp.coeFn_add ((S i (Q (f r i))) + R i) (e i), Lp.coeFn_add (S i (Q (f r i))) (R i),
        radialSpatialWeight_apply (hS i) (hSbd i) (Q (f r i)),
        radialSpatialWeight_apply (hS i) (hSbd i) (radialRawProfileCLM i (F r)),
        radialSpatialWeight_apply (hTime a ha i.1.2 i.2).1
          (.of_forall ((hTime a ha i.1.2 i.2).2)) (u r i),
        radial_raw_profile_clm_ae (hz r hr) i] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      rw [h₁,h₂,h₃]
      simp only [Pi.add_apply]
      rw [h₄]
      simp only [Pi.add_apply]
      rw [show S i (Q (f r i)) x = _ from h₅,show e i x = _ from h₆,
        show R i x = _ from h₇,show u r i x = _ from h₈]
      ring
    have hSsquare (i) (p : PhysicalL2) : S i (S i p) = H i p :=
      radialSpatialWeight_square (hS i) (hW i) (hSbd i) (hWbd i)
        (.of_forall fun x => Real.sq_sqrt (hPos i x)) p
    have hState : (∑ i, ‖U₁ i‖ ^ 2) ≤ D^2 * ∑ i, ‖u r i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hb := (radialSpatialWeight_norm (hS i) (hSbd i) (Q (u r i))).trans
        (mul_le_mul_of_nonneg_left (radialPhysicalTaper_norm hχM hχ (u r i)) hD)
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (mul_pow _ _ _)
    have hZ₁ : toEnergy units (w₁ r) = z₁ r := toEnergy_taper _ _
    have hLow := (hNorm a ha (w₁ r) (hZ₁.symm ▸ hz₁ r hr) U₁ hInner).1
    have hX : xNorm order (z₁ r) ^ 2 ≤ (D^2/m) * ∑ i, ‖u r i‖ ^ 2 := by
      rw [hZ₁] at hLow
      have hp := (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hLow.trans hState)
      exact hp.trans_eq (by ring)
    have hP : |2 * ∑ i, ⟪S i (Q (u r i)),S i (f r i)⟫_ℝ| ≤
        (L*D^2) * ∑ i, ‖u r i‖ ^ 2 := by
      have h := hPrincipal a ha (w₁ r) (v r) (hZ₁.symm ▸ hz₁ r hr) (hRate r hr).2.1
        (hZ₁.symm ▸ (hRate r hr).2.2.1) S (fun i z => radialSpatialWeight_apply (hS i) (hSbd i) z)
      have hU₁ (i) : S i (radialRawProfileCLM i (coordinates order (toEnergy units (w₁ r)))) = U₁ i := by
        rw [hZ₁]
        exact congrArg (S i) (radial_raw_profile_taper_at_order hχM hχ hEven (hz r hr) (hz₁ r hr) i)
      change |2 * ∑ i, ⟪S i (radialRawProfileCLM i (coordinates order (toEnergy units (w₁ r)))),
        S i (f r i)⟫_ℝ| ≤ L * ∑ i, ‖S i (radialRawProfileCLM i
          (coordinates order (toEnergy units (w₁ r))))‖^2 at h
      simp only [hU₁] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hState hL).trans_eq (by ring))
    have hCcomm (i) : ‖Q (H i (f r i)) - H i (Q (f r i))‖ ≤ (1+D^2)*N*xNorm order (z₁ r) :=
      hComm a ha χ hχM hχ hEven hSymbol (z₁ r) (v r) (hz₁ r hr) (hRate r hr).2.1 (hRate r hr).2.2.1 i (hW i) (hWbd i)
    have hCommSq : (∑ i, ‖Q (S i (S i (f r i))) - S i (S i (Q (f r i)))‖ ^ 2) ≤
        (I*((1+D^2)*N)^2*(D^2/m)) * ∑ i, ‖u r i‖ ^ 2 := by
      simp only [hSsquare]
      calc
        _ ≤ ∑ _i : RadialEnergySlot order, ((1+D^2)*N*xNorm order (z₁ r)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hCcomm i) 2
        _ = (I*((1+D^2)*N)^2) * xNorm order (z₁ r)^2 := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hX (mul_nonneg hI (sq_nonneg _))).trans_eq (by ring)
    have hRT : (∑ i, ‖R i‖ ^ 2) ≤ D^2 * ∑ i, ‖u r i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (radialSpatialWeight_norm (hTime a ha i.1.2 i.2).1
        (.of_forall ((hTime a ha i.1.2 i.2).2)) (u r i)).trans
          (mul_le_mul_of_nonneg_right (le_max_left E (Real.sqrt M₀)) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
    have hWeight : (∑ i, ‖S i (u r i)‖ ^ 2) ≤ D^2 * ∑ i, ‖u r i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (radialSpatialWeight_norm (hS i) (hSbd i) (u r i)) 2).trans_eq
          (mul_pow _ _ _)
    have hPair := radial_tapered_energy_pairing Q S (radialPhysicalTaper_inner hχM hχ)
      (fun i => radialSpatialWeight_inner (hS i) (hSbd i)) (u r) (f r) R _ _ _ _
      hP hCommSq hRT hWeight
    have hError (i : RadialEnergySlot order) : ‖e i‖ ≤ (2*D)*B := by
      have hOp := (radialRawProfileCLM i).le_of_opNorm_le (radial_raw_profile_clm_norm i) (F r)
      exact ((radialSpatialWeight_norm (hS i) (hSbd i) (radialRawProfileCLM i (F r))).trans
        (mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left (hRate r hr).2.2.2.2
          (by norm_num))) hD)).trans_eq (by ring)
    have hErrorSum : (∑ i, ‖e i‖^2) ≤ J₀ * B^2 := by
      calc
        _ ≤ ∑ _i : RadialEnergySlot order, ((2*D)*B)^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hError i) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← mul_assoc]
    have hForce := (radial_doubled_pair_abs (U r) e).trans (add_le_add le_rfl hErrorSum)
    have hBase := hPair.trans (mul_le_mul_of_nonneg_left (hRawEnergy r hr) hG)
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hUV r hr i).1).norm_sq
    change HasDerivAt Energy _ r at hd
    refine ⟨hd.congr_deriv hd.deriv.symm, ?_⟩
    rw [hd.deriv]
    simp only [hOuterRate, ← Finset.mul_sum, inner_add_right, Finset.sum_add_distrib, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [show k * Energy r + J₀ * B^2 = G * ((2/m) * Energy r) +
        (Energy r + J₀ * B^2) by dsimp only [k]; ring]
    have hEnergyOuter : (∑ i, ‖S i (u r i)‖ ^ 2) = Energy r := by
      simp only [Energy,hOuter]
    simpa only [hOuter,inner_add_right,Finset.sum_add_distrib,mul_add,hEnergyOuter,G]
      using add_le_add hBase hForce
  have hGr := gronwall_with_error_two_sided hk
    (E := J₀ * B^2) (by positivity) (fun t _ => hEnergy t)
    (fun t ht => (hRateBound t ht).1) (fun t ht => (hRateBound t ht).2) (abs_le.mpr hs)
  have hZero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  have hExp : Real.exp ((1+k)*|s|) ≤ X :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (add_nonneg zero_le_one hk))
  have hUpper : m * xNorm order (z s)^2 ≤
      (M * xNorm order (z 0)^2 + J₀ * B^2) * X := by
    exact (hUVNorm s hs).1.trans (hGr.trans
      (mul_le_mul (add_le_add_left (hUVNorm 0 hZero).2 _) hExp
        (Real.exp_nonneg _) (by positivity)))
  have hDiv := (le_div_iff₀ hm).mpr (by simpa only [mul_comm m] using hUpper)
  calc
    _ ≤ _ := hDiv
    _ = _ := by ring

/-- With the literal projected ADM generator the two constants do not
depend on the signed path, its forcing, or the two taper edges. -/
theorem radial_tapered_forced_energy_at_order
    (A : Canonical.BH.Continuation g J) (d : ℝ) {order : ℕ} (hm : 6 ≤ order)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ (χ : Space3 → ℝ), Measurable χ →
      (∀ k, χ k ∈ Icc 0 1) → (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w v : ℝ → Amp) (F : ℝ → Phase) {B : ℝ}, 0 ≤ B →
        (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧ SmoothEnergy (v s) ∧
          RadialAffinePhaseRate A (d+s) (weightedAmp (toEnergy units (w s)) χ) (coordinates 6 (v s)) ∧
          HasDerivAt (fun r => coordinates order (toEnergy units (w r)))
            (coordinates order (weightedAmp (v s) χ) + F s) s ∧ ‖F s‖ ≤ B) →
      ∀ s ∈ Icc (-T) T, xNorm order (toEnergy units (w s)) ^ 2 ≤
        C₀ * xNorm order (toEnergy units (w 0)) ^ 2 + C₁ * B ^ 2 :=
  radial_tapered_forced_energy_at_order_of_pairing order A d hT
    (radial_selected_rate_pair_bound_at_order A isCompact_Icc hm)
    (radial_affine_taper_commutator_at_order A isCompact_Icc hm hC)

end QG.Scalar.Geometry.Dirichlet
