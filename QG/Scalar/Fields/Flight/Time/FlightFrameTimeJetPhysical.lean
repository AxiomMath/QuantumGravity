import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePhysicalDerivative

/-! Pass from a spatial jet rate to the normalized physical time-derivative rate. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel
open scoped ContDiff Topology

set_option autoImplicit false

theorem FlightFrameTimeJetRate.physical {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T : ℝ} {n : ℕ}
    (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    (hT : 0 < T) (hs : ∀ x, 1 ≤ s x) (k : Ξ → ℤ)
    {J V : E × ℝ → ℝ × Space3}
    (hJ : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J p)
    (hV : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ V p)
    (hpos : ∀ p ∈ K ×ˢ Icc 0 T, 0 < (V p).1)
    (hd : ∀ x, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => J (q x,u)) (V (q x,t)) t)
    (F : Ξ → ℝ × Space3 → ℂ)
    (hF : ∀ x, ∀ t ∈ Icc 0 T, ContDiffAt ℝ ∞ (F x) (J (q x,t))) :
    let φ := fun x (t : ℝ) => (fourier (k x) (t : AddCircle T) : ℂ)
    FlightFrameTimeJetRate K q s T n (fun p => (J p).2) φ
      (fun x t r => F x ((J (q x,t)).1,r)) →
    FlightFrameTimeRate K q s T n (fun x t =>
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * (φ x t * fderiv ℝ (F x) (J (q x,t)) (1,0))) := by
  intro φ h
  apply flight_frame_time_physical_derivative hK hq hT hs k hJ hV hpos hd F hF h.2.1
  refine (h.2.2 (fun p => (V p).2) (fun p hp => (hV p hp).snd)).congr hT ?_
  intro x t ht
  let y := J (q x,t)
  have hSlice :
      HasFDerivAt (fun r : Space3 => F x (y.1,r))
        ((fderiv ℝ (F x) y).comp
          ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3))) y.2 :=
    ((hF x t ht).differentiableAt (by simp)).hasFDerivAt.comp y.2
      ((hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2))
  change φ x t * fderiv ℝ (fun r : Space3 => F x (y.1,r)) y.2 (V (q x,t)).2 =
    φ x t * fderiv ℝ (F x) y (0,(V (q x,t)).2)
  exact congrArg (φ x t * ·) (DFunLike.congr_fun hSlice.fderiv (V (q x,t)).2)

end QG.Scalar.Fields
