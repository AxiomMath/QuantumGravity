import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVectorComplex
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate

/-! Oscillatory time-rate closure for the temporal and radial metric terms. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

theorem flight_frame_time_vector_rate {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {q : Ξ → E}
    {s : Ξ → ℝ} {T : ℝ} {n : ℕ} (hq : ∀ x, q x ∈ K) (hT : 0 < T)
    (hs : ∀ x, 1 ≤ s x) (k : Ξ → ℤ)
    {p : E × ℝ → QuotientPoint} {x : E × ℝ → Space3} {c : E × ℝ → ℝ × ℝ × ℝ}
    (hx : ∀ r ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ x r)
    (hc : ∀ r ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ c r)
    (h g : Ξ → Metric4) (j : Axis) :
    let y := fun r => ((p r).1,(p r).2 • x r)
    let H := fun (i : Index) (u : Ξ) z => (h u z i j.succ : ℂ) + Complex.I * (g u z i j.succ : ℂ)
    let φ := fun u t => (fourier (k u) (t : AddCircle T) : ℂ)
    let W := fun u => (((1+|(k u:ℝ)| : ℝ):ℂ)⁻¹)
    (∀ u, ∀ t ∈ Icc 0 T, ∀ i : Index, DifferentiableAt ℝ (fun z => h u z i j.succ) (y (q u,t))) →
    (∀ u, ∀ t ∈ Icc 0 T, ∀ i : Index, DifferentiableAt ℝ (fun z => g u z i j.succ) (y (q u,t))) →
    (∀ i : Index, FlightFrameTimeRate K q s T n (fun u t => φ u t * H i u (y (q u,t)))) →
    (∀ i : Axis, FlightFrameTimeRate K q s T n (fun u t =>
      W u * (φ u t * fderiv ℝ (H i.succ u) (y (q u,t)) (1,0)))) →
    FlightFrameTimeRate K q s T n (fun u t =>
      φ u t * fderiv ℝ (fun r => H 0 u ((p (q u,t)).1,r)) (y (q u,t)).2 (x (q u,t))) →
    FlightFrameTimeRate K q s T n (fun u t =>
      let r := (q u,t)
      let Z := fun (f : Ξ → Metric4) => (flightFrameTimeVector (f u) (p r)
        (c r).1 (c r).2.1 (c r).2.2 j (x r) : ℂ)
      W u * (φ u t * (Z h + Complex.I * Z g))) := by
  intro y H φ W hh hg hValues hDerivs hRadial
  let a (r : E × ℝ) : ℂ := (c r).1
  let b (r : E × ℝ) : ℂ := (c r).2.1
  let d (r : E × ℝ) : ℂ := (c r).2.2
  let X (i : Axis) (r : E × ℝ) : ℂ := x r i
  have ha (r) (hr : r ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ a r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hc r hr).fst
  have hb (r) (hr : r ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ b r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hc r hr).snd.fst
  have hd (r) (hr : r ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ d r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hc r hr).snd.snd
  have hX (i : Axis) (r) (hr : r ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ (X i) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp r (hx r hr))
  have hW (u : Ξ) : ‖W u‖ ≤ 1 := by
    dsimp only [W]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hHead := ((hValues 0).mul hq ha).bounded_mul hs zero_le_one hW
  have hShift := (FlightFrameTimeRate.sum Finset.univ
    (fun (i : Axis) u t => (-b (q u,t) * X i (q u,t)) * (φ u t * H i.succ u (y (q u,t))))
    (fun i _ => (hValues i.succ).mul hq (fun r hr => (hb r hr).neg.mul (hX i r hr)))
    hq hT).bounded_mul hs zero_le_one hW
  have hTime := FlightFrameTimeRate.sum Finset.univ
    (fun (i : Axis) u t =>
      (d (q u,t) * X i (q u,t)) * (W u * (φ u t * fderiv ℝ (H i.succ u) (y (q u,t)) (1,0))))
    (fun i _ => (hDerivs i).mul hq (fun r hr => (hd r hr).mul (hX i r hr))) hq hT
  have hTail := (hRadial.mul hq (fun r hr => (hd r hr).neg)).bounded_mul hs zero_le_one hW
  refine (((hHead.add hShift hq hT).add hTime hq hT).add hTail hq hT).congr hT ?_
  intro u t ht
  let r : E × ℝ := (q u,t)
  let Z (f : Ξ → Metric4) : ℂ :=
    flightFrameTimeVector (f u) (p r) (c r).1 (c r).2.1 (c r).2.2 j (x r)
  let radial : ℂ := fderiv ℝ (fun z => H 0 u ((p r).1,z)) (y r).2 (x r)
  have hVector : Z h + Complex.I * Z g =
      a r * H 0 u (y r) - b r * (∑ i : Axis, X i r * H i.succ u (y r)) +
        d r * ((∑ i : Axis, X i r * fderiv ℝ (H i.succ u) (y r) (1,0)) - radial) :=
    flight_frame_time_vector_complex (h u) (g u) (p r) (c r).1 (c r).2.1 (c r).2.2 j
      (x r) (hh u t ht) (hg u t ht)
  have hShiftSum :
      (∑ i : Axis, (-b r * X i r) * (φ u t * H i.succ u (y r))) =
        (-b r * φ u t) * ∑ i : Axis, X i r * H i.succ u (y r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hTimeSum :
      (∑ i : Axis, (d r * X i r) * (W u * (φ u t * fderiv ℝ (H i.succ u) (y r) (1,0)))) =
        (d r * (W u * φ u t)) * ∑ i : Axis, X i r * fderiv ℝ (H i.succ u) (y r) (1,0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change W u * (a r * (φ u t * H 0 u (y r))) +
      W u * (∑ i : Axis, (-b r * X i r) * (φ u t * H i.succ u (y r))) +
      (∑ i : Axis, (d r * X i r) * (W u * (φ u t * fderiv ℝ (H i.succ u) (y r) (1,0)))) +
      W u * (-d r * (φ u t * radial)) = W u * (φ u t * (Z h + Complex.I * Z g))
  rw [hVector, hShiftSum, hTimeSum]
  ring

end QG.Scalar.Fields
