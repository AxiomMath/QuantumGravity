import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedExpansion

/-! Transfer the signed comparison to the placed cut at both endpoints.
The final correction is a joint column too, at each chosen precision. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c}

private theorem SegmentDefect.replace {u v u' v' : x.H.E} {l t δ e : ℝ}
    (h : SegmentDefect x l t u v δ)
    (hu : ‖u' - u‖ ≤ δ) (hv : ‖v' - v‖ ≤ δ) (he : 3 * δ ≤ e) :
    SegmentDefect x l t u' v' e := by
  obtain ⟨p, p', a, R, hPath, hBudget⟩ := h
  refine ⟨p, p', a, R, hPath, ?_⟩
  have hStart := norm_sub_le_norm_sub_add_norm_sub u' u (p 0)
  have hEnd := norm_sub_le_norm_sub_add_norm_sub (p t) v v'
  rw [norm_sub_rev v' v] at hv
  linarith only [hStart, hEnd, hu, hv, hBudget, he]

/-- The fitted wait with the regular and particle maps at each end.
There is no low-square placement in the moving comparison itself. -/
def UnplacedExpansion (w : Field x) (f : Factors x) (S : Sectors x.H) (L t : ℕ → ℝ)
    (y z : ℕ → Amp) (V : ℕ → Unitary x.H x.H) : Prop :=
  let E := S.jointEnergy c.hbar 1
  (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) ∧
    ∀ v, JointColumn E L v → ∀ a > (0 : ℝ), ∃ u, JointColumn E L u ∧
      ∀ᶠ n in atTop, SegmentDefect x (L n) (t n)
        (unplacedFrame w f (L n) (y n) (v n))
        (unplacedFrame w f (L n) (z n) (V n (v n) - (L n : ℂ)⁻¹ • u n)) (L n ^ (-a))

/-- The opening mark can differ from the exit mark, for instance by a
zero-time impulse. Both are protected by the same original family. -/
theorem UnplacedExpansion.install {w : Field x} {f : Factors x} {S : Sectors x.H}
    {A : Shear c} {B : WhiteBasis} {e : Canonical.Background x} {U : Set History}
    {L t : ℕ → ℝ} {d h k : ℕ → History} {y z : ℕ → Amp} {V : ℕ → Unitary x.H x.H}
    (hExp : UnplacedExpansion w f S L t y z V)
    (hAssigned : Assigned x f) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {J : ℝ} (hProtect : Canonical.BH.protectedCentres w e J)
    (hLow : NewtonLowSquare f S J) (hGood : Canonical.GoodFamily e U)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hk : ∀ n, Mark (d n) (k n))
    (hy : FittedCentre c L y) (hz : FittedCentre c L z)
    (hStart : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (h n))) atTop (𝓝 0))
    (hEnd : Tendsto (fun n => xNorm 6 (z n - Canonical.follow e (k n))) atTop (𝓝 0)) :
    WaitExpansion w S L t y z V := by
  refine ⟨hExp.1, hExp.2.1, fun v hv p hp₀ => ?_⟩
  have hPrec : 0 < p + 1 := by positivity
  obtain ⟨u, hu, hDefect⟩ := hExp.2.2 v hv (p+1) hPrec
  have hOut := (hExp.1 v hv).sub (inverse_scale_column hL hu)
  have hLeft := cutFrame_placement w hAssigned hx hF hProtect hLow hGood hL hp hd hm
    hy hStart hv (p+1) hPrec
  have hRight := cutFrame_placement w hAssigned hx hF hProtect hLow hGood hL hp hd hk
    hz hEnd hOut (p+1) hPrec
  refine ⟨u, hu, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (3 : ℝ), hLeft, hRight, hDefect] with n hn ha hb hD
  apply hD.replace ha hb
  calc
    _ ≤ L n * L n ^ (-(p+1)) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (hp n).le _)
    _ = L n ^ (1 : ℝ) * L n ^ (-(p+1)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (hp n), show (1 : ℝ) + -(p+1) = -p by ring]

end QG.Scalar.Dynamics.Einstein
