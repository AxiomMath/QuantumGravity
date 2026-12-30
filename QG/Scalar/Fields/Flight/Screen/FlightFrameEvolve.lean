import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocity
import QG.Scalar.Fields.Flight.Screen.FlightFrameDepart

/-! A pointwise comparison of the two generators on the signed
projected packet suffices. Only the segment to the observation needs
an error estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

theorem flight_frame_evolve {c : Constants} (F : EinsteinFlow c) {d A δ τ b R M : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hτ : 0 < τ) (hStrip : 4*τ < F.time/δ)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (r : ℕ) :
    ∃ J ≥ (1:ℝ), ∀ {z f : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ τ → xNorm 6 (F.flow z s) ≤ δ) → SmoothEnergy f →
    ∀ {D t l : ℝ}, D ≤ τ → |t| < D → 1 ≤ l →
    ∀ (Y B : ℝ → FrameOp) (q : ℝ → List (Factor)) (U : ℝ → Tangent)
      (m w : ℝ → amplitudeSpace),
    let P := fun s => flightFrameInverse (Y s) (q s)
    (∀ s, |s| < D → FlightFrameAt b R (Y s) (q s) (U s) ∧
      HasDerivAt P (B s) s ∧ HasDerivAt m (w s) s) →
    ∀ a : ℂ, ‖a‖ = 1 →
    let v := fun s => flightFrameSeed c (U s) l (a • frameRep (m s).val)
    normAmp (v 0 - f) ≤ M*(l⁻¹)^(r+6) →
    (∀ s ∈ uIcc 0 t, ∃ G : amplitudeSpace,
      ‖Complex.I • w s - G‖ ≤ M*(l⁻¹)^(r+2) ∧
      normAmp (flightFrameVelocity c l (P s) (B s) a (m s) G -
        vectorField (F.gradient.linearization (F.flow z s) (v s))) ≤ M*(l⁻¹)^r) →
    ∀ {u : Amp}, Amplitude u → normAmp (v t - u) ≤ M*(l⁻¹)^(r+6) →
      normAmp (F.tangent z f t - u) ≤ J*(l⁻¹)^r := by
  obtain ⟨K,hK,hError⟩ := flight_frame_depart F W hδ hτ hStrip
  let H := Real.sqrt c.hbar * (R*M) + M
  have hR₀ := zero_le_one.trans hR
  have hM₀ := zero_le_one.trans hM
  have hMH : M ≤ H := le_add_of_nonneg_left (by positivity)
  refine ⟨K*H,one_le_mul_of_one_le_of_one_le hK (hM.trans hMH),?_⟩
  intro z f hz hb hFlow hf D t l hD ht hl Y B q U m w P h a ha v hStart hRate u hu hFinal
  let H₀ := fun s => vectorField (F.gradient.linearization (F.flow z s) (v s))
  let force := fun s => flightFrameVelocity c l (P s) (B s) a (m s) (Complex.I • w s) - H₀ s
  have hInterval := W.interval hδ hz hb
  have hPath (s : ℝ) (hs : |s| < D) :
      SmoothEnergy (v s) ∧ SmoothEnergy (force s) ∧
      (∀ j, HasDerivAt (coordinates j ∘ v) (coordinates j (H₀ s) + coordinates j (force s)) s) ∧
      ∀ G, normAmp (force s) ≤ Real.sqrt c.hbar * l^2 * (R * ‖Complex.I • w s - G‖) +
        normAmp (flightFrameVelocity c l (P s) (B s) a (m s) G - H₀ s) := by
    have hTime : |s| ≤ F.time/δ := by linarith only [hs,hD,hτ,hStrip]
    obtain ⟨hBall,hs',_⟩ := hInterval.solved.2 s (abs_le.mp hTime)
    obtain ⟨hU,hP,hm⟩ := h s hs
    refine flight_frame_velocity F hl (z := F.flow z)
      ⟨hBall.1,hBall.2.trans_le F.subset⟩ hs' (T := U) ha hP
      (hU.inverse hR₀).1 hm ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with r hr
    exact ((h r (abs_lt.mpr hr)).1.inverse hR₀).2 _ _
  have hl₀ := zero_lt_one.trans_le hl
  have hi := inv_nonneg.mpr hl₀.le
  have hShort : M*(l⁻¹)^(r+6) ≤ H*(l⁻¹)^r := mul_le_mul hMH
    (pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hl) (Nat.le_add_right r 6)) (pow_nonneg hi _) (hM₀.trans hMH)
  rw [mul_assoc]
  refine hError hz hb hFlow hf hD ht (mul_nonneg (hM₀.trans hMH) (pow_nonneg hi _))
    (v := v) (force := force) (fun s hs => (hPath s hs).1) (fun s hs => (hPath s hs).2.1)
    (fun s hs => (hPath s hs).2.2.1) (hStart.trans hShort) ?_ hu (hFinal.trans hShort)
  intro s hs
  have hZero : |(0:ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg _).trans_lt ht)
  have hs' := abs_lt.mpr (ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht) hs)
  obtain ⟨G,hG,hForce⟩ := hRate s hs
  refine ((hPath s hs').2.2.2 G).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hR₀) (by positivity)) hForce).trans_eq ?_)
  have he : l^2 * (l⁻¹)^(r+2) = (l⁻¹)^r := by
    rw [Nat.add_comm r 2,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hl₀.ne',one_pow,one_mul]
  calc
    _ = Real.sqrt c.hbar * (R*M) * (l^2 * (l⁻¹)^(r+2)) + M*(l⁻¹)^r := by ring
    _ = _ := by rw [he,← add_mul]

end QG.Scalar.Fields
