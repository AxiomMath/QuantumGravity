import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm

/-! Physical center pullback through the adjoint of the original
position evaluation on L² and the orthogonal screen. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private trialFourierScale_radian from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open QG.Scalar.Records (rotorSpatialInverse rotorSpatialInverse_ae)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace
private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Position := Lp V 2 (volume : Measure Space3)

private theorem weakHilbert_mem (v : E) : weakHilbert v ∈ hilbertFreeSpace := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize v.property
  have h0 := trialAmplitude_x_zero (amplitude_norm_of_X hy).1
  have hv : trialStrongPoint hy = v := Subtype.ext he
  rw [← hv]
  change phaseEquiv (phaseEquiv.symm (trialDeweightCoordinates (coordinates 2 y))) ∈ freeSpace
  rw [phaseEquiv.apply_symm_apply, trialDeweightCoordinates_physical hy]
  exact coordinates_mem_freeSpace_of_order h0

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
variable (L : TrialEinsteinCenterOperators η θ θ' A R)

/-- Convert the ordinary tapered Fourier amplitude to the original
radian position normalization. -/
def trialEinsteinCenterPositionMap (T : HilbertPhase →L[ℝ] Position) : HilbertPhase →L[ℝ] Position :=
  ((rotorSpatialInverse V).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp T

private def taperedVector (θ : Space3 → ℝ) (x : Amp) (k : Space3) : V :=
  WithLp.toLp 2 (fun d => (θ k : ℂ) * x k d)

theorem trialEinsteinCenterPositionMap_ae (T : HilbertPhase →L[ℝ] Position)
    (hT : ∀ {y : Amp} (hy : X 2 y),
      ⇑(T (weakHilbert (trialStrongPoint hy))) =ᵐ[volume] taperedVector θ y)
    (hInt : ∀ {y : Amp}, X 2 y → Integrable (taperedVector θ y))
    (z : E) : ⇑(trialEinsteinCenterPositionMap T (weakHilbert z)) =ᵐ[volume] fun b => L.wave b z := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  have hz : trialStrongPoint hy = z := Subtype.ext he
  have hInt := hInt hy
  have hMem : MemLp (taperedVector θ y) 2 volume :=
    (memLp_congr_ae (hT hy)).mp (Lp.memLp _)
  have hEq : T (weakHilbert (trialStrongPoint hy)) = hMem.toLp (taperedVector θ y) :=
    Lp.ext ((hT hy).trans hMem.coeFn_toLp.symm)
  rw [← hz]
  change ⇑(rotorSpatialInverse V (T (weakHilbert (trialStrongPoint hy)))) =ᵐ[volume] _
  rw [hEq]
  filter_upwards [rotorSpatialInverse_ae hInt hMem] with b hb
  rw [hb, ← trialFourierScale_radian]
  ext d
  let proj := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Component => ℂ) d
  let projR := proj.restrictScalars ℝ
  have hc : Continuous (fun k : Space3 => cis ⟪k,b⟫_ℝ) := by unfold cis; fun_prop
  have hi : Integrable (fun k : Space3 => cis ⟪k,b⟫_ℝ • taperedVector θ y k) :=
    hInt.norm.mono' (hc.aestronglyMeasurable.smul hInt.aestronglyMeasurable)
      (Eventually.of_forall fun k => by rw [norm_smul, norm_cis_delay, one_mul])
  have hp := projR.integral_comp_comm hi
  change projR (trialFourierScale • (∫ k : Space3, cis ⟪k,b⟫_ℝ • taperedVector θ y k)) =
    (L.wave b (trialStrongPoint hy)).ofLp d
  rw [L.wave_apply, ← Complex.real_smul, projR.map_smul, ← hp]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    change cis ⟪k,b⟫_ℝ * ((θ k : ℂ) * y k d) = cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * y k d)
    rw [real_inner_comm]

/-- The position map realizes the exact inverse Fourier wave a.e.
Its adjoint is tested against the weak Fourier pairing. The lift is
the screened strong representative of the adjoint of the multiplied
wave. -/
theorem trialEinsteinCenterWavePullback_pair_of_L2
    (U : HilbertPhase →L[ℝ] Position) (hU : ∀ z : E, ⇑(U (weakHilbert z)) =ᵐ[volume] fun b => L.wave b z)
    (f : Space3 → ℝ) (x g v : E) (q : Position)
    (hq : ⇑q =ᵐ[volume] fun b => f b • L.wave b x)
    (hg : weakHilbert g = hilbertFreeSpace.starProjection (U.adjoint q)) :
    trialWeakPhasePair g v = ∫ b, f b * centerPair (L.wave b) x v := by
  change 2 * ⟪weakHilbert g, weakHilbert v⟫_ℝ = _
  rw [hg, hilbertFreeSpace.inner_starProjection_left_eq_right,
    hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem v),
    ContinuousLinearMap.adjoint_inner_left]
  change 2 * ⟪q, U (weakHilbert v)⟫_ℝ = _
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq, hU v] with b hb hv
  change 2 * ⟪q b, (U (weakHilbert v)) b⟫_ℝ = f b * centerPair (L.wave b) x v
  rw [hb, hv, centerPair_apply, real_inner_smul_left]
  ring

/-- Both center wave factors contract in the Cartesian L² estimate when
the realized position operator contracts the physical phase norm. -/
theorem trialEinsteinCenterWave_pair_of_L2
    (U : HilbertPhase →L[ℝ] Position) (hU : ∀ z : E, ⇑(U (weakHilbert z)) =ᵐ[volume] fun b => L.wave b z)
    {K : ℝ} (hK : ‖U‖ ≤ K) (v w : E) :
    Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖) ∧
      (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ K ^ 2 * weakNorm v * weakNorm w := by
  let pv := U (weakHilbert v)
  let pw := U (weakHilbert w)
  have he : (fun b => ‖pv b‖ * ‖pw b‖) =ᵐ[volume] fun b => ‖L.wave b v‖ * ‖L.wave b w‖ := by
    filter_upwards [hU v, hU w] with b hv hw
    rw [show pv b = L.wave b v from hv, show pw b = L.wave b w from hw]
  refine ⟨((Lp.memLp pv).norm.integrable_mul (Lp.memLp pw).norm).congr he, ?_⟩
  rw [← integral_congr_ae he]
  have hMem (p : Position) : MemLp (⇑p) (ENNReal.ofReal (2 : ℝ)) volume := by
    norm_num
    exact Lp.memLp p
  have hH := integral_mul_norm_le_Lp_mul_Lq
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2) (hMem pv) (hMem pw)
  have hLp (p : Position) : (∫ b, ‖p b‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖p‖ := by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable p)]
    norm_num
  rw [hLp pv, hLp pw] at hH
  have hb (z : E) : ‖U (weakHilbert z)‖ ≤ K * weakNorm z :=
    (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (weakNorm_nonneg _))
  have hK₀ : 0 ≤ K := (ContinuousLinearMap.opNorm_nonneg U).trans hK
  exact hH.trans ((mul_le_mul (hb v) (hb w) (norm_nonneg _)
    (mul_nonneg hK₀ (weakNorm_nonneg _))).trans_eq (by ring))

/-- Multiplication in the original position L² space. The pointwise
formula below applies to the differentiable bounded multipliers. -/
def trialEinsteinCenterMultiply (f : Space3 → ℝ) (p : Position) : Position := by
  classical
  exact if h : MemLp (fun b => f b • p b) 2 volume then h.toLp _ else 0

theorem trialEinsteinCenterMultiply_ae {f : Space3 → ℝ} {B : ℝ}
    (h : trialEinsteinMultiplierBound f B) (p : Position) :
    ⇑(trialEinsteinCenterMultiply f p) =ᵐ[volume] fun b => f b • p b := by
  have hm : MemLp (fun b => f b • p b) 2 volume :=
    (Lp.memLp p).of_le_mul
      (h.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable p))
      (Eventually.of_forall fun b => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h.2.2 b).1 (norm_nonneg _))
  simpa only [trialEinsteinCenterMultiply, dite_eq_left hm] using hm.coeFn_toLp

/-- Construct the center pullback interface from the original L² position
map. The screened adjoint's strong lift, and the localization adjoint,
are the remaining operator realizations. -/
def trialEinsteinCenterPullback_of_L2
    (U : HilbertPhase →L[ℝ] Position) (hU : ∀ z : E, ⇑(U (weakHilbert z)) =ᵐ[volume] fun b => L.wave b z)
    (G : (Space3 → ℝ) → E → E)
    (hG : ∀ f x, (∃ B, trialEinsteinMultiplierBound f B) →
      weakHilbert (G f x) = hilbertFreeSpace.starProjection
        (U.adjoint (trialEinsteinCenterMultiply f (U (weakHilbert x)))))
    (adj : Space3 → E →L[ℝ] E)
    (hAdj : ∀ b g v, trialWeakPhasePair (adj b g) v = trialWeakPhasePair g (L.localize b v)) :
    TrialEinsteinCenterPullback L :=
  ⟨G, adj, fun f x v hB => by
    obtain ⟨B, hB₀⟩ := hB
    let q := trialEinsteinCenterMultiply f (U (weakHilbert x))
    have hq : ⇑q =ᵐ[volume] fun b => f b • L.wave b x :=
      (trialEinsteinCenterMultiply_ae hB₀ _).trans
        ((hU x).mono fun b hb => congrArg (f b • ·) hb)
    exact trialEinsteinCenterWavePullback_pair_of_L2 L U hU f x (G f x) v q hq (hG f x ⟨B, hB₀⟩),
    hAdj⟩

end QG.Scalar.Scattering
