import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainWeyl
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreMoment
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedExpansion
import QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

/-! Exact polynomial control of both orientations of a wait in the
moving cut. A linear allowance at each order suffices for the two
centre moments, which are subpower along the fitted paths. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Measurements.Laboratory.PlanePrice
open private shortPath_scaling_graph shortPath_inverse_scaling_graph
  from QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H}
  {B : WhiteBasis} {L t : ℕ → ℝ} {y z : ℕ → Amp}

def CentreMoments (c : Constants) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, X m (y n) ∧ Amplitude (toAmp c (y n)) ∧
    normAmp (toAmp c (y n)) + xNorm m (y n) ≤ L n

private theorem centre_weyl (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hL : Tendsto L atTop atTop) (hy : CentreMoments c L y) (m : ℕ) :
    let E := S.jointEnergy c.hbar 1
    ∀ᶠ n in atTop, ∀ a : ℝ, |a| ≤ L n →
      let f := a • dilate (L n) (toAmp c (y n))
      Amplitude f ∧ ∀ {v b}, E.graphBound m v b →
        E.graphBound m (A.W S B f v) ((L n)^(22*m) * b) := by
  intro E
  obtain ⟨C, hC, hW⟩ := plain_weyl_order A S B m
  obtain ⟨D, hD, hMoment⟩ := centre_moment c (m+2)
  filter_upwards [hL.eventually_ge_atTop C, hL.eventually_ge_atTop D, hy (m+2)]
    with n hCn hDn hCentre a ha
  obtain ⟨hX, hAmp, hBound⟩ := hCentre
  have hLn := hC.trans hCn
  have hLp := zero_lt_one.trans_le hLn
  let f := a • dilate (L n) (toAmp c (y n))
  have hf : Amplitude f := line_valid (dilate_valid hLp hAmp) a
  obtain ⟨hw,hPrice⟩ := hMoment hX hAmp hLn ha
  let M := (L n)^3
  have hM : 1 ≤ M := one_le_pow₀ hLn
  have hN : normAmp f ≤ M := by
    have h₀ : normAmp (toAmp c (y n)) ≤ L n :=
      (le_add_of_nonneg_right (show 0 ≤ xNorm (m+2) (y n) from Real.sqrt_nonneg _)).trans hBound
    have hNorm : normAmp (dilate (L n) (toAmp c (y n))) = normAmp (toAmp c (y n)) := by
      rw [normAmp, normAmp, dilate_pair hLp]
    rw [← ampLp_norm hf, show f = (a : ℂ) • dilate (L n) (toAmp c (y n)) from rfl,
      ampLp_smul _ (dilate_valid hLp hAmp),
      norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm (dilate_valid hLp hAmp), hNorm]
    exact (mul_le_mul ha h₀ (Real.sqrt_nonneg _) hLp.le).trans
      (by rw [← pow_two]; exact pow_le_pow_right₀ hLn (by decide : 2 ≤ 3))
  have hCost : D * L n * (normAmp (toAmp c (y n)) + xNorm (m+2) (y n)) ≤ M := by
    rw [show M = L n * L n * L n by unfold M; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hDn hLp.le) hBound
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  refine ⟨hf, fun {v b} hv => bound_enlarge (hW hM hf hN hw (hPrice.trans hCost) hv) ?_⟩
  have hb := bound_nonneg hv
  rw [pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans hC) (by positivity)) ?_ _) hb
  exact (mul_le_mul_of_nonneg_right hCn (by positivity : 0 ≤ M^7)).trans_eq
    (by unfold M; ring)

/-- The comparison in the laboratory is taken before the two scale
changes. No time bound or sign restriction occurs in the price. -/
theorem cutWait_powers (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hL : Tendsto L atTop atTop) (hy : CentreMoments c L y) (hz : CentreMoments c L z) :
    WaitPowers w S L t y z := by
  let E := S.jointEnergy c.hbar 1
  intro v hv m
  have hE : E.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨s, K, _, hK, hWait⟩ := orders.jointWait S hF (Nat.cast_nonneg m)
  let q := ⌈s⌉₊
  obtain ⟨D, hD, hInput⟩ := hv q 1 zero_lt_one
  refine ⟨((22*m + m + 22*q + 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop (K*D),
    hInput, centre_weyl A S B hL hy q, centre_weyl A S B hL hz m]
    with n hLn hLarge hV hIn hOut
  have hLp := zero_lt_one.trans_le hLn
  let f := L n • dilate (L n) (toAmp c (y n))
  let g := L n • dilate (L n) (toAmp c (z n))
  obtain ⟨hf,hFor⟩ := hIn (L n) (abs_of_pos hLp).le
  obtain ⟨hNeg,hReturn⟩ := hOut (-L n) (by rw [abs_neg, abs_of_pos hLp])
  rw [neg_smul] at hNeg hReturn
  have hg : Amplitude g := by simpa only [neg_neg] using amplitude_neg hNeg
  let u := A.W S B f (S.scaling (L n) (v n))
  let a := x.J.symm (x.wait (L n*t n) (x.J u))
  have hEntry (y : Amp) (hy : Amplitude (L n • dilate (L n) (toAmp c y))) (r : x.H.E) :
      cutFrame w (L n) y r =
        x.J (A.W S B (L n • dilate (L n) (toAmp c y)) (S.scaling (L n) r)) := by
    rw [cutFrame, cutEntry, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      hF, field_action x A S B hx w hy]
    rfl
  have hIdent : cutWait w (L n) (t n) (y n) (z n) (v n) =
      (S.scaling (L n)).symm (A.W S B (-g) a) := by
    apply (cutFrame w (L n) (z n)).injective
    rw [cutWait, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.trans_apply, hEntry _ hf, hEntry _ hg,
      LinearIsometryEquiv.apply_symm_apply, A.W_inv S B hg]
    exact (x.J.apply_symm_apply _).symm
  obtain ⟨y₀, hy₀, h₀⟩ := hV
  have h₁ := shortPath_scaling_graph S c.quantum hLn q hy₀
  obtain ⟨y₂, hy₂, h₂⟩ := hFor (bound_enlarge h₁ h₀)
  obtain ⟨y₃, hy₃, h₃⟩ := powerMono hE (show s ≤ (q : ℝ) from Nat.le_ceil s) hy₂
  have h₄ := hWait (L n*t n) u y₃ hy₃
  obtain ⟨y₅, hy₅, h₅⟩ := hReturn (bound_enlarge h₄ (mul_le_mul_of_nonneg_left (h₃.trans h₂) hK.le))
  rw [hIdent, Real.rpow_natCast]
  refine bound_enlarge (shortPath_inverse_scaling_graph S c.quantum hLn m hy₅)
    ((mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (L n)^m)).trans ?_)
  rw [Real.rpow_one]
  calc
    _ = L n ^ (22*m+m+22*q+1) * (K*D) := by simp only [pow_add, pow_one]; ring
    _ ≤ L n ^ (22*m+m+22*q+1) * L n := mul_le_mul_of_nonneg_left hLarge (by positivity)
    _ = _ := by rw [← pow_succ]

end QG.Scalar.Dynamics.Einstein
