import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinAgeInverse
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountTransport

/-! A reached column pays its actual native number tail by its distance
to a retained reference. No exact finite count is required of that column. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Scalar.Microscopic
open QG.Scalar.Records (jointCountProjection_star wholeCountSector_star wholeCountSector_disjoint)

namespace QG.Scalar.Evaporation.ClockJoinCountApproximation

open ClockJoinAdmission ClockJoinCountWindow ClockJoinPlacedCountWindow
open ClockJoinReachedCount ClockJoinOpticalBudget ClockJoinAgeInverse ClockJoinedPlateau
open private joinedLp_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinedPlateau
open private norm_sq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private inverseLp_ae inverseValue from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinAgeInverse

variable {c : Constants} (x : Realized c) (H : Harmonics) (s : IdleLaw.Setting)
local notation "J" => openingWaveCombine x H s

/-- The canonical native joined count cutoff is an orthogonal projection
on the original two-wave Hilbert space. -/
theorem nativeJointCutoff_star (cap : ℕ) : IsStarProjection (nativeJointCutoff x H s cap) :=
  jointCountProjection_star (J).joint (nativeCount x) (nativeCount x)
    (wholeCountSector_star x.F.number) (wholeCountSector_star x.F.number)
    (fun _ _ h => wholeCountSector_disjoint x.F.number h)
    (fun _ _ h => wholeCountSector_disjoint x.F.number h) cap

/-- One comparison to a retained native section pays the real count tail,
even when the physical section has infinitely many nonzero counts. -/
theorem nativeJointCutoff_error_le (cap : ℕ) {u v : (J).total.E}
    (hu : nativeJointCutoff x H s cap u = u) :
    ‖v - nativeJointCutoff x H s cap v‖ ≤ ‖v - u‖ := by
  let T : Op (J).total := 1 - nativeJointCutoff x H s cap
  have hz : T u = 0 := by simp [T, hu]
  have hn := (nativeJointCutoff_star x H s cap).one_sub.norm_le
  have hb := (T.le_opNorm (v - u)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg (v - u)))
  simpa only [map_sub, hz, sub_zero, T, sub_apply, one_apply_eq_self] using hb

/-- For the same measured row, the full adjoint error is bounded by the
actual reference discrepancy and the optical intensities of that reference. -/
theorem admission_inverse_sq_le_of_reference (b m : ℝ) (hm : 0 ≤ m) (cap : ℕ)
    {u v : (J).total.E} (hu : nativeJointCutoff x H s cap u = u) :
    ‖v - ((J).mix b).adjoint ((J).mix b v)‖ ^ 2 ≤
      2 * ‖v - u‖ ^ 2 + 4 * ∑ n ∈ Finset.range (cap + 1), opticalMarginIntensity x H s b m u n := by
  let M := (J).mix b
  let P := M.adjoint.comp M
  let T : Op (J).total := 1 - P
  have hSurj (y : x.H.E) : M (M.adjoint y) = y :=
    physicalWaveCombine_coisometry x H s _ _ _ b y
  have hP : IsStarProjection P := by
    refine ⟨?_, M.isPositive_adjoint_comp_self.isSelfAdjoint⟩
    ext w : 1
    change M.adjoint (M (M.adjoint (M w))) = M.adjoint (M w)
    rw [hSurj]
  have hNorm : ‖T‖ ≤ 1 := hP.one_sub.norm_le
  have hDiff : ‖T (v - u)‖ ≤ ‖v - u‖ :=
    (T.le_opNorm _).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hNorm (norm_nonneg (v - u)))
  have hTriangle : ‖T v‖ ≤ ‖v - u‖ + ‖T u‖ := by
    calc
      ‖T v‖ = ‖T (v - u) + T u‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖T (v - u)‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ ‖v - u‖ + ‖T u‖ := add_le_add hDiff le_rfl
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
  have hBudget : ‖T u‖ ^ 2 ≤
      2 * ∑ n ∈ Finset.range (cap + 1), opticalMarginIntensity x H s b m u n :=
    admission_inverse_sq_le x H s b m hm cap u hu
  change ‖T v‖ ^ 2 ≤ _
  nlinarith only [hSquare, hBudget, sq_nonneg (‖v - u‖ - ‖T u‖)]

/-- Integrating the per-date comparison charges the whole physical
reference error before any time restriction or packed measurement. -/
theorem inverse_join_sq_le_of_reference (u v : Lp (J).total.E 2 (volume : Measure ℝ))
    (cap : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x H s cap (v t) = v t)
    (G : ℝ → ℝ) (hG : Integrable G)
    (hBudget : ∀ᵐ t ∂volume, 4 * ∑ n ∈ Finset.range (cap + 1),
      opticalMarginIntensity x H s (t - opens s) m (v t) n ≤ G t) :
    ‖u - inverseLp x H s (joinedLp x H s u)‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + ∫ t, G t := by
  let z := inverseLp x H s (joinedLp x H s u)
  have hIntegrable := (Lp.memLp (u - v)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [norm_sq (u - z), norm_sq (u - v), ← integral_const_mul,
    ← integral_add (hIntegrable.const_mul 2) hG]
  refine integral_mono_ae ((Lp.memLp (u - z)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((hIntegrable.const_mul 2).add hG) ?_
  filter_upwards [Lp.coeFn_sub u z, Lp.coeFn_sub u v, inverseLp_ae x H s (joinedLp x H s u),
    joinedLp_ae x H s u, hCap, hBudget] with t h₁ h₂ hz hj hc hb
  change (u - z) t = u t - z t at h₁
  change (u - v) t = u t - v t at h₂
  change z t = inverseValue x H s (joinedLp x H s u) t at hz
  rw [h₁, h₂, hz, inverseValue, hj, joined]
  exact (admission_inverse_sq_le_of_reference x H s (t - opens s) m hm cap hc).trans
    (add_le_add le_rfl hb)

end QG.Scalar.Evaporation.ClockJoinCountApproximation
