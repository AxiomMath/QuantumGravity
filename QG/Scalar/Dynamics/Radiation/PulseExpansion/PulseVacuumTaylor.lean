import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerMarked
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOrientationPhysical
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOrientationTaylor

/-! The ideal Taylor calculation and the derivative of the actual closed pulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- Ideal residual after removal of the final displacement and the scalar
action. The phase is oriented at zero on the vacuum. -/
def innerResidual (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) (T : ℝ) (a : Amp) (L : ℝ) (g : ℝ → Amp) (q : ℝ → ℂ)
    (t : ℝ) : x.H.E :=
  (S.displacement (g t)).symm (q t • innerPulse x A S B Z T a L t S.vac)

/-- Only the signed first two derivatives of the undisplaced ideal vector
on the segment are used. The exact clock is differentiated at zero alone. -/
def InnerTaylor (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) (T : ℝ) (a : Amp) (L b : ℝ) (g : ℝ → Amp) (q : ℝ → ℂ) : Prop :=
  let V := innerResidual x A S B Z T a L g q
  V 0 = S.vac ∧ (∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), Amplitude (g t) ∧ normAmp (g t) ≤ C*t^2) ∧
    ∃ V₁ V₂ : ℝ → x.H.E, ⟪S.vac,V₁ 0⟫_ℂ = 0 ∧
      (∀ t ∈ uIcc 0 b, HasDerivAt V (V₁ t) t) ∧
      (∀ t ∈ uIcc 0 b, HasDerivAt V₁ (V₂ t) t) ∧
      ∀ t ∈ uIcc 0 b, ‖V₂ t‖ ≤ L^(1/8:ℝ)

private theorem inner_residual_error (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (L : ℝ) (g : ℝ → Amp) (q : ℝ → ℂ) (t : ℝ)
    (hq : ‖q t‖ = 1) :
    let P := innerIdentification x Z (x.J.trans x.energyMap) L
    let W := closingSpectralRun w (closingPulse c T z hz) L t x.F.o
    let a := amplitude c.hbar z
    ‖q t • W - P (S.displacement (g t) (innerResidual x A S B Z T a L g q t))‖ =
      ‖W - P (innerPulse x A S B Z T a L t S.vac)‖ := by
  intro P W a
  rw [innerResidual,LinearIsometryEquiv.apply_symm_apply,map_smul,← smul_sub,norm_smul,hq,one_mul]

/-- In one common output identification, the ideal first derivative
agrees with the true opening up to the strength-relative clock price.
The Taylor remainder is in the comoving Hilbert norm. -/
theorem inner_taylor_opening (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) (hZ : InnerBounds x A S B Z) :
    ∀ᶠ L : ℝ in atTop, ∀ (b : ℝ) (g : ℝ → Amp) (q : ℝ → ℂ), (∀ t, ‖q t‖ = 1) →
      InnerTaylor x A S B Z T (amplitude c.hbar z) L b g q →
      let P := innerIdentification x Z (x.J.trans x.energyMap) L
      let u := rareReturn_exitDerivative w (closingPulse c T z hz) L
      let V := innerResidual x A S B Z T (amplitude c.hbar z) L g q
      ‖V b - S.vac - b • P.symm u‖ ≤ L^(1/8:ℝ) * b^2 / 2 + |b| * L^(-(1/2:ℝ)) := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  filter_upwards [eventually_gt_atTop (0:ℝ),
    innerPulse_small_vacuum w A S B hx ha T z hz Z hZ.vacuum hZ.clock] with L hL hSmall
  intro b g q hq hTaylor P u V
  obtain ⟨h₀,⟨C,hg⟩,V₁,V₂,hOrth,h₁,h₂,hBound⟩ := hTaylor
  have hP : P S.vac = S.vac := innerIdentification_vacuum S hF ha Z hZ.vacuum hL
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), |L*t| ≤ 1 := by
    have h : Tendsto (fun t : ℝ => |L*t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have h₁ : ContinuousAt (fun t : ℝ => |L*t|) 0 := by fun_prop
      simpa using h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ he => le_of_lt he
  have hDeriv : ‖P (V₁ 0) - u‖ ≤ L^(-(1/2:ℝ)) := by
    apply closingList_rareOrientation_of_physical_comparison ha w A S B hx T z hz hL
      P hP h₀ (h₁ 0 left_mem_uIcc) hOrth (q := q) hg
    filter_upwards [ht] with t ht
    rw [inner_residual_error w A S B T z hz Z L g q t (hq t)]
    exact hSmall t ht
  have htaylor : ‖V b - (S.vac + b • V₁ 0)‖ ≤ L^(1/8:ℝ) * b^2 / 2 := by
    have h := closingList_rareOrientation_signedTaylor h₁ h₂ hBound
    rwa [h₀] at h
  have hLoss : ‖b • (V₁ 0-P.symm u)‖ ≤ |b| * L^(-(1/2:ℝ)) := by
    rw [norm_smul,Real.norm_eq_abs,← P.norm_map (V₁ 0-P.symm u),map_sub,P.apply_symm_apply]
    exact mul_le_mul_of_nonneg_left hDeriv (abs_nonneg _)
  rw [show V b-S.vac-b • P.symm u = V b-(S.vac+b • V₁ 0)+b • (V₁ 0-P.symm u) by
    rw [smul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add htaylor hLoss)

end QG.Scalar.Dynamics.Radiation
