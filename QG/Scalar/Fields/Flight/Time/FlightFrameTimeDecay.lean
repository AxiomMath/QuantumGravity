import QG.Scalar.Fields.Flight.Columns.FlightFramePacketBound
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! A packet at frequency l² has negative Sobolev norm O(l^(-2m))
after the entire symplectic frame, at any chosen order. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

private theorem time_decay_weight {l : ℝ} (hl : 2 ≤ l) {p : Space3} (hp : 1/2 ≤ ‖p‖)
    (k : Space3) (m : ℕ) :
    (bracket k)⁻¹ ^ m ≤ 16^m * (l⁻¹)^(2*m) * (flightFrameOffset l p k)^(2*m) := by
  have hl₀ : 0 < l := by linarith only [hl]
  have hb : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖k‖])
  have hb₀ := zero_lt_one.trans_le hb
  have hoff : 1 ≤ flightFrameOffset l p k := le_add_of_nonneg_right (norm_nonneg _)
  have hle : l^2 ≤ 16 * bracket k * flightFrameOffset l p k ^ 2 := by
    by_cases hk : l^2/4 ≤ ‖k‖
    · have hkb : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
      have h1 := one_le_pow₀ hoff (n := 2)
      exact le_trans (by linarith only [hk,hkb,hb] : l^2 ≤ 16 * bracket k)
        (le_mul_of_one_le_right (by positivity) h1)
    · have hd : l^2/4 ≤ ‖k - l^2 • p‖ := by
        rw [norm_sub_rev]
        apply le_trans _ (norm_sub_norm_le _ _)
        rw [norm_smul,Real.norm_of_nonneg (sq_nonneg l)]
        linarith only [hk,mul_le_mul_of_nonneg_left hp (sq_nonneg l)]
      have hw : l/4 ≤ flightFrameOffset l p k := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le),← div_eq_inv_mul]
        exact (le_div_iff₀ hl₀).2 (by linarith only [hd])
      calc
        l^2 = 16 * 1 * (l/4)^2 := by ring
        _ ≤ _ := by gcongr
  have hi : (bracket k)⁻¹ ≤ 16 * (l⁻¹)^2 * flightFrameOffset l p k ^ 2 := by
    field_simp
    linarith only [hle]
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hi _

theorem flight_frame_time_decay {E : Type*} {K : Set E} {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hVU : ∀ u, V (U u) = u)
    {v : E → (Slots) → amplitudeSpace}
    (hv : ∀ i, FlightFramePacket K (fun t _ u => U (v t u) i)) (m : ℕ) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      normAmp (weightedAmp (frameRep (v t u).val) (fun k => (bracket k)⁻¹ ^ m)) ≤
        C * L * (l⁻¹)^(2*m) := by
  let w (k : Space3) := (bracket k)⁻¹ ^ m
  let a (k : Space3) := (w k : ℂ)
  have hb : Continuous bracket := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hw : Measurable w := hb.measurable.inv.pow_const _
  have hn (k : Space3) : 0 ≤ w k := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hw₁ (k : Space3) : |w k| ≤ 1 := by
    have h : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖k‖])
    rw [abs_of_nonneg (hn k)]
    exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans h)) (inv_le_one_of_one_le₀ h)
  have ha : Measurable a := Complex.continuous_ofReal.measurable.comp hw
  obtain ⟨hbnd,hmap⟩ := flight_frame_momentum_op ha
    (M := 1) (fun k => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hw₁ k)
  let A := fun (_ : E) (_ : ℝ) => flightFrameMomentumOp a
  have hA : FlightFrameModerate K A := .of_bound zero_le_one (fun _ _ _ _ => hbnd)
  have hZ : FlightFrameModerate K 0 := .of_bound le_rfl (by simp)
  have happ : FlightFrameApproximation K (2*m) A 0 := by
    refine ⟨2*m,16^m,by positivity,?_⟩
    intro t _ l hl p hp _ u L hu
    let f (k : Space3) := flightFrameOffset l p k ^ (2*m) • u k
    let r := 16^m * (l⁻¹)^(2*m)
    have hl₀ : 0 ≤ l := by linarith only [hl]
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hf : MemLp f 2 volume := hu.1
    have hle : ‖flightFrameMomentumOp a u‖ ≤ ‖r • hf.toLp f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hmap u,Lp.coeFn_smul r (hf.toLp f),hf.coeFn_toLp] with k hk hs he
      have ho : 0 ≤ flightFrameOffset l p k := by unfold flightFrameOffset; positivity
      rw [hk,hs,Pi.smul_apply,he,norm_mul,norm_smul,Real.norm_of_nonneg hr]
      change ‖(w k : ℂ)‖ * ‖u k‖ ≤ r * ‖flightFrameOffset l p k ^ (2*m) • u k‖
      rw [Complex.norm_real,Real.norm_of_nonneg (hn k),norm_smul,
        Real.norm_of_nonneg (pow_nonneg ho _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (time_decay_weight hl hp k m) (norm_nonneg _)
    simp only [Pi.zero_apply,zero_apply,sub_zero]
    refine hle.trans ?_
    rw [norm_smul,Real.norm_of_nonneg hr,Lp.norm_toLp,toReal_eLpNorm,mul_right_comm (16^m) L]
    exact mul_le_mul_of_nonneg_left hu.2 hr
  have htest (i : Component) := hv i hA hZ happ
  obtain ⟨N,D,hD,h⟩ := FlightFrameTestBound.collect (r := fun _ => 2*m) htest
  refine ⟨N,‖V‖*D,by positivity,?_⟩
  intro t ht l hl p hp hp' u L hL hu
  let x := v t u
  have hf := weighted_amp_of_bound (flight_frame_rep x).choose hw zero_le_one hw₁
  let y := amplitudePoint hf
  have he (i : Component) : U y i = A t l (U x i) := by
    apply Lp.ext
    filter_upwards [hU y i,frameRep_ampLp hf,hmap (U x i),hU x i] with k hy hf' hk hi
    change U y i k = flightFrameMomentumOp a (U x i) k
    change frameRep y.val k = _ at hf'
    rw [hy,hf',hk,hi]
    rfl
  have hl₀ : 0 ≤ l := by linarith only [hl]
  have hSlots : ‖U y‖ ≤ D * L * (l⁻¹)^(2*m) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [he]
    simpa only [Pi.zero_apply,zero_apply,sub_zero]
      using h t ht hl p hp hp' hL hu i
  rw [← ampLp_norm hf]
  change ‖y‖ ≤ _
  calc
    _ = ‖V (U y)‖ := by rw [hVU]
    _ ≤ ‖V‖ * ‖U y‖ := V.le_opNorm _
    _ ≤ ‖V‖ * (D * L * (l⁻¹)^(2*m)) := mul_le_mul_of_nonneg_left hSlots (norm_nonneg V)
    _ = _ := by ring

end QG.Scalar.Fields
