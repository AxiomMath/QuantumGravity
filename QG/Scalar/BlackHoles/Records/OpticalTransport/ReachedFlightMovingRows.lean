import QG.Scalar.BlackHoles.Records.Outgoing.ClockPointwiseBareGraph
import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockDerivativeContinuity

/-! Autonomous comparison for the smooth moving physical graph, with the
actual bare image at every offset. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private initialClockProfile_support from QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket
open private translated_initialClockPacket from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveContactResidual

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

theorem postdriveClock_bareGraph_of_moving (Y : Engine E) (hR : 0 < R)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    {v w : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (s : ℝ)
    (hb : ∀ u ∈ Ioo (-width R) (width R),
      HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) (v (s, u)))
        (-Complex.I • w (s, u)) 0) :
    let A := U.toContinuousLinearMap.adjoint
    Graph Y.base.operator (A (postdriveClockVector Y.dial hR hv s))
      (A (postdriveClockVector Y.dial hR hw s)) := by
  dsimp only
  apply clockGraph_of_pointwise_kit_derivative Y U hF
  filter_upwards [postdriveClockVector_ae Y.dial hR hv s,
    postdriveClockVector_ae Y.dial hR hw s] with q hφ hψ
  rw [hφ, hψ]
  by_cases hq : q - s ∈ Ioo (-width R) (width R)
  · simp only [postdriveClockProfile, map_smul]
    convert (hb (q - s) hq).const_smul (initialClockProfile Y.dial (q - s)) using 1
    exact smul_comm _ _ _
  · have he : initialClockProfile Y.dial (q - s) = 0 := Function.notMem_support.mp
      (fun hm => hq (initialClockProfile_support Y.dial hR (subset_tsupport _ hm)))
    simpa only [postdriveClockProfile, he, zero_smul, map_zero, smul_zero] using
      (hasDerivAt_const (0 : ℝ) (0 : E.kit.H.E))

/-- The clocked defect of the moving graph has exactly the original
uniform pointwise error bound. -/
theorem reachedFlightClock_moving_residual_norm_le (Y : Engine E) (hR : 0 < R)
    {v w : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    {C : ℝ} (hC : ∀ q, ‖Y.schedule q‖ ≤ C) (s : ℝ) {ε : ℝ}
    (hpoint : ∀ u ∈ Ioo (-width R) (width R),
      ‖Complex.I • fderiv ℝ v (s, u) (1, 0) - w (s, u) -
        Y.schedule (s + u) (v (s, u))‖ ≤ ε) :
    let φ := postdriveClockVector Y.dial hR hv s
    let b := postdriveClockVector Y.dial hR hw s
    let D := postdriveClockVectorDerivative Y.dial hR hv s (1, 0)
    let P := (-Complex.I) • postdriveClockVectorDerivative Y.dial hR hv s (0, 1)
    ‖Complex.I • D - P - b - clockMultiply Y.schedule Y.positive.2.1 hC φ‖ ≤ ε := by
  dsimp only
  let φ := postdriveClockVector Y.dial hR hv s
  let b := postdriveClockVector Y.dial hR hw s
  let D := postdriveClockVectorDerivative Y.dial hR hv s (1, 0)
  let P := (-Complex.I) • postdriveClockVectorDerivative Y.dial hR hv s (0, 1)
  let K := clockMultiply Y.schedule Y.positive.2.1 hC
  obtain ⟨χ, hn, hχ⟩ := translated_initialClockPacket Y.dial hR s
  change ‖Complex.I • D - P - b - K φ‖ ≤ ε
  rw [← mul_one ε, ← hn]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (Complex.I • D - P - b) (K φ),
    Lp.coeFn_sub (Complex.I • D - P) b, postdriveClockVector_transport_ae Y.dial hR hv s,
    postdriveClockVector_ae Y.dial hR hw s, clockMultiply_ae Y.schedule Y.positive.2.1 hC φ,
    postdriveClockVector_ae Y.dial hR hv s, hχ] with q h₁ h₂ hDP hb hK hφ hχq
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply]
  change ‖(Complex.I • D - P) q - b q - K φ q‖ ≤ ε * ‖χ q‖
  rw [show (Complex.I • D - P) q =
    Complex.I • (initialClockProfile Y.dial (q - s) • fderiv ℝ v (s, q - s) (1, 0)) from hDP,
    hb, hK, hφ, hχq]
  simp only [postdriveClockProfile, map_smul, smul_comm Complex.I, ← smul_sub, norm_smul]
  rw [mul_comm ε]
  by_cases hq : q - s ∈ Ioo (-width R) (width R)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hdate : s + (q - s) = q := by abel
    simpa only [hdate] using hpoint (q - s) hq
  · rw [show initialClockProfile Y.dial (q - s) = 0 from
      Function.notMem_support.mp (fun h => hq (initialClockProfile_support Y.dial hR (subset_tsupport _ h))),
      norm_zero, zero_mul, zero_mul]

/-- Compare the installed autonomous evolution with a moving ordinary
column over a closed interval, using the same fixed Fourier embedding.
The graph is checked at the retained offsets of the original moving rows. -/
theorem reachedFlightClock_between_of_moving_fixed
    (Y : Engine E) (hR : 1 ≤ R) {a b C : ℝ} (hab : a ≤ b)
    (hdates : Icc a b ⊆ Icc (loadTime R) Y.stop) (hC : ∀ q, ‖Y.schedule q‖ ≤ C)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (hU : Y.control = sandwich U.toContinuousLinearMap
      (clockMultiply Y.schedule Y.positive.2.1 hC))
    (input : Y.H.E) {v w : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hbare : ∀ s ∈ Icc a b, ∀ u ∈ Ioo (-width R) (width R),
      HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) (v (s, u)))
        (-Complex.I • w (s, u)) 0)
    (ε : ℝ → ℝ) (hε : IntervalIntegrable ε volume a b)
    (hpoint : ∀ s ∈ Icc a b, ∀ u ∈ Ioo (-width R) (width R),
      ‖Complex.I • fderiv ℝ v (s, u) (1, 0) - w (s, u) -
        Y.schedule (s + u) (v (s, u))‖ ≤ ε s) :
    let φ := postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv
    let A := U.toContinuousLinearMap.adjoint
    let budget := ‖input - A (φ a)‖ + ∫ s in a..b, ε s + C * ‖(1 - projector U) (φ s)‖
    ‖Y.evolution (b - a) input - A (φ b)‖ ≤ budget ∧
    ‖U (Y.evolution (b - a) input) - φ b‖ ≤ budget + ‖(1 - projector U) (φ b)‖ := by
  dsimp only
  let hr := zero_lt_one.trans_le hR
  let φ := postdriveClockVector Y.dial hr hv
  let B := postdriveClockVector Y.dial hr hw
  let D s := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
  let P s := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
  let K := clockMultiply Y.schedule Y.positive.2.1 hC
  let r s := Complex.I • D s - P s - B s - K (φ s)
  let L : Op (ClockL2 E.kit.H) := 1 - projector U
  let spill s := C * ‖L (φ s)‖
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun s =>
    (postdriveClockVector_hasDerivAt Y.dial hr hv s).continuousAt
  have hcB : Continuous B := continuous_iff_continuousAt.mpr fun s =>
    (postdriveClockVector_hasDerivAt Y.dial hr hw s).continuousAt
  have hcD : Continuous (fun s => Complex.I • D s) :=
    (continuous_const_smul Complex.I).comp (postdriveClockVectorDerivative_continuous Y.dial hr hv _)
  have hcP : Continuous P :=
    (continuous_const_smul (-Complex.I)).comp (postdriveClockVectorDerivative_continuous Y.dial hr hv _)
  have hi : IntervalIntegrable r volume a b :=
    (((hcD.sub hcP).sub hcB).sub (K.continuous.comp hcφ)).intervalIntegrable _ _
  have hres (s : ℝ) (_ : s ∈ Icc a b) : r s = Complex.I • D s - B s - P s - K (φ s) := by
    dsimp only [r]
    abel
  obtain ⟨h₁, h₂⟩ := autonomous_projected_residual_between Y hab hC U hU input
    (fun s _ => postdriveClockVector_hasDerivAt Y.dial hr hv s)
    (fun s hs => postdriveClock_bareGraph_of_moving Y hr U hF hv hw s (hbare s hs))
    (fun s hs => (postdriveClock_projected_transport Y hR U hF hv (hdates hs)).2.1) hres hi
  have hspill : IntervalIntegrable spill volume a b :=
    ((L.continuous.comp hcφ).norm.const_mul C).intervalIntegrable _ _
  have hle : (∫ s in a..b, ‖r s‖ + spill s) ≤ ∫ s in a..b, ε s + spill s :=
    intervalIntegral.integral_mono_on hab (hi.norm.add hspill) (hε.add hspill) fun s hs =>
      add_le_add_left (reachedFlightClock_moving_residual_norm_le Y hr hv hw hC s (hpoint s hs)) _
  exact ⟨h₁.trans (add_le_add_right hle _),
    h₂.trans (add_le_add_left (add_le_add_right hle _) _)⟩

end QG.Scalar.Records
