import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.ErrorPower
import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.PriceWord

/-! The signed Stone generator on a large dyad after an ordinary block. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Witness QG.Approximation
open QG.Canonical.BodyPlacement QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private first_kick_norm from QG.Scalar.Dynamics.Einstein.MarkedWords.FrameKick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The clear capped approximation and its interpolated error give the generator
bound on the exact propagated dyad. -/
theorem Enclosed.norm_kick {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (w : Field (finalCut F p o)) (z : Label)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v)
    (hV : PowerOrderOn (base c).F.energy F.placement.map.symm univ (23/15) 1)
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : R.OrdinaryBlock U)
    {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) :
    ∃ C ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ t : ℝ, |t| = L → ∀ j v,
      R.Under (K*r j) v → R.Retained (K*r j) v →
      (∀ i, R.col v i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) → (v ≠ 0 → L ≤ r j^q) →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator
          (priceFrame (registeredFactors F p o) (U L v)) d ∧
        ‖d‖ ≤ C*L^(23/15:ℝ)*r j^(23/15:ℝ)*‖v‖ := by
  let s : ℝ := 23/15
  let N : ℝ := (5/3)*(2*s)
  let E := (base c).F.energy
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  have hs : 0 < s := by norm_num [s]
  obtain ⟨D, hD, B, hB, hApprox⟩ := hr.fixed_caps hU.1 hK (N := N) (by dsimp [N]; positivity) hq
  obtain ⟨D₀, hD₀, hInput⟩ := R.under_clipped_caps hK
  obtain ⟨H, hH, hTop⟩ := error_power hD₀ hD hs.le (hU.2 (2*s) (by positivity))
  obtain ⟨P, hP, hCapped⟩ := clipped_kick_price F p o w z hD
  obtain ⟨S, hS, hError⟩ := first_kick_norm (registeredFactors F p o) w (lateShear c)
    completedSectors whiteBasis rfl rfl hV z
  let M := Real.sqrt (B * H)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hC : 1 ≤ S*M + 2*P := by
    have hSP := mul_nonneg (zero_le_one.trans hS) hM
    linarith
  refine ⟨S*M + 2*P, hC, ?_⟩
  intro L hL t ht j v hv hRetained hRow hLen
  have hj := r_one_le j
  have hj₀ := zero_le_one.trans hj
  let Γ := priceFrame (registeredFactors F p o)
  let T := (w.Φ (t • dilate L (amplitude c.hbar z))).operator
  obtain ⟨u, hu, huCaps, huN, hDiff⟩ := hApprox L hL j v hv hRetained hRow hLen
  obtain ⟨a, ha, haN⟩ := hTop L hL j v u le_rfl huN (hInput j v hv).1 huCaps.1
  have hZero : Graph (E.power 0) (U L v-u) (U L v-u) := (powerZero E _ _).mpr rfl
  obtain ⟨b, hb, hbN⟩ := powerMidpoint hE (by positivity : 0 ≤ 2*s) hZero ha
  rw [show ((0 : ℝ) + 2*s)/2 = s by ring] at hb
  have hBudget : ‖b‖ ≤ M*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg b) (mul_nonneg hM (norm_nonneg v))).mp
    have hCancel : r j^(-N) * r j^N = 1 := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hj), neg_add_cancel, Real.rpow_zero]
    calc
      ‖b‖^2 ≤ ‖U L v-u‖ * ‖a‖ := hbN
      _ ≤ (B*r j^(-N)*‖v‖) * (H*r j^N*‖v‖) :=
        mul_le_mul hDiff haN (norm_nonneg _) (by positivity)
      _ = (B*H) * (r j^(-N) * r j^N) * ‖v‖^2 := by ring
      _ = (M*‖v‖)^2 := by
        rw [hCancel, mul_one, mul_pow, show M^2 = B*H from Real.sq_sqrt (mul_nonneg hB hH)]
  obtain ⟨d₁, hd₁, hd₁N⟩ := hError hL t ht ⟨b, hb, hBudget⟩
  obtain ⟨d₂, hd₂, hd₂N⟩ := hCapped hL t ht hj huCaps (hFix u hu.1)
  have hJoined : Graph T (Γ (U L v-u) + Γ u) (d₁+d₂) :=
    graphMem.mpr (T.graph.add_mem (graphMem.mp hd₁) (graphMem.mp hd₂))
  have hSum : Γ (U L v-u) + Γ u = Γ (U L v) :=
    (Γ.map_add _ _).symm.trans (congrArg Γ (sub_add_cancel (U L v) u))
  rw [hSum] at hJoined
  have hLength : L^(3/2:ℝ) ≤ L^s * r j^s :=
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num [s])).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL) _)
        (Real.one_le_rpow hj hs.le))
  refine ⟨d₁+d₂, hJoined, (norm_add_le _ _).trans ?_⟩
  calc
    _ ≤ S * (L^s * r j^s) * (M * ‖v‖) + P * L^s * r j^s * (2*‖v‖) :=
      add_le_add
        (hd₁N.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLength (zero_le_one.trans hS))
          (mul_nonneg hM (norm_nonneg v))))
        (hd₂N.trans (mul_le_mul_of_nonneg_left huN (by positivity)))
    _ = _ := by change _ = (S*M + 2*P)*L^s*r j^s*‖v‖; ring

end QG.Scalar.Dynamics.Radiation.ShiftRows
