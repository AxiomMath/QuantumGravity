import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetPhysical
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate

/-! One Fourier price for every value and directional derivative
of the original metric and scalar. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

def flightFrameWardCoordinate (h : Source) (i : Option (Index × Index)) : Four → ℝ :=
  match i with
  | none => h.2
  | some p => fun x => h.1 x p.1 p.2

def flightFrameWardEntry (h : Source) (i : Option (Index × Index))
    (a : Option Four) (x : Four) : ℝ :=
  match a with
  | none => flightFrameWardCoordinate h i x
  | some v => fderiv ℝ (flightFrameWardCoordinate h i) x v

theorem FlightFrameTimeJetRate.entry {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T : ℝ} {n : ℕ}
    (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    (hT : 0 < T) (hs : ∀ x, 1 ≤ s x) (k : Ξ → ℤ)
    {J V : E × ℝ → Four}
    (hJ : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J p)
    (hV : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ V p)
    (hpos : ∀ p ∈ K ×ˢ Icc 0 T, 0 < (V p).1)
    (hd : ∀ x, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => J (q x,u)) (V (q x,t)) t)
    (w u : Ξ → Source) (i : Option (Index × Index))
    (hw : ∀ x, ∀ t ∈ Icc 0 T, ContDiffAt ℝ ∞ (flightFrameWardCoordinate (w x) i) (J (q x,t)))
    (hu : ∀ x, ∀ t ∈ Icc 0 T, ContDiffAt ℝ ∞ (flightFrameWardCoordinate (u x) i) (J (q x,t))) :
    let φ := fun x (t : ℝ) => (fourier (k x) (t : AddCircle T) : ℂ)
    let F := fun x p => (flightFrameWardCoordinate (w x) i p : ℂ) +
      Complex.I * (flightFrameWardCoordinate (u x) i p : ℂ)
    FlightFrameTimeJetRate K q s T n (fun p => (J p).2) φ
      (fun x t r => F x ((J (q x,t)).1,r)) →
    ∀ a : Option Four, FlightFrameTimeRate K q s T n (fun x t =>
      let Y := fun v => (flightFrameWardEntry v i a (J (q x,t)) : ℂ)
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * (φ x t * (Y (w x) + Complex.I * Y (u x)))) := by
  intro φ F h
  let W := fun x => (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹)
  have hW (x) : ‖W x‖ ≤ 1 := by
    dsimp only [W]
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hF (x) (t) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ ∞ (F x) (J (q x,t)) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hw x t ht)).add (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hu x t ht)))
  rintro (_|a)
  · exact h.2.1.bounded_mul hs zero_le_one hW
  have hTime := FlightFrameTimeJetRate.physical hK hq hT hs k hJ hV hpos hd F hF h
  have hSpace := h.2.2 (fun _ => a.2) (fun _ _ => contDiffAt_const)
  refine (((hTime.bounded_mul hs (a := fun _ => (a.1:ℂ)) (norm_nonneg (a.1:ℂ)) (fun _ => le_rfl))).add
    (hSpace.bounded_mul hs zero_le_one hW) hq hT).congr hT ?_
  intro x t ht
  let y := J (q x,t)
  have hSlice :
      HasFDerivAt (fun r : Space3 => F x (y.1,r))
        ((fderiv ℝ (F x) y).comp
          ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3))) y.2 :=
    ((hF x t ht).differentiableAt (by simp)).hasFDerivAt.comp y.2
      ((hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2))
  have hDeriv : fderiv ℝ (F x) y a =
      (flightFrameWardEntry (w x) i (some a) y : ℂ) +
        Complex.I * (flightFrameWardEntry (u x) i (some a) y : ℂ) := by
    have h₁ := Complex.ofRealCLM.hasFDerivAt.comp y
      ((hw x t ht).differentiableAt (by simp)).hasFDerivAt
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp y
      ((hu x t ht).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h₁.add (h₂.const_mul Complex.I)).fderiv a
  have hSplit : fderiv ℝ (F x) y a =
      (a.1:ℂ) * fderiv ℝ (F x) y (1,0) + fderiv ℝ (F x) y (0,a.2) := by
    conv_lhs => rw [show a = a.1 • ((1,0):Four) + (0,a.2) by simp]
    rw [map_add,map_smul,Complex.real_smul]
  change (a.1:ℂ) * (W x * (φ x t * fderiv ℝ (F x) y (1,0))) +
    W x * (φ x t * fderiv ℝ (fun r : Space3 => F x (y.1,r)) y.2 a.2) =
    W x * (φ x t * ((flightFrameWardEntry (w x) i (some a) y : ℂ) +
      Complex.I * (flightFrameWardEntry (u x) i (some a) y : ℂ)))
  rw [← hDeriv,hSplit,hSlice.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_apply]
  ring

end QG.Scalar.Fields
