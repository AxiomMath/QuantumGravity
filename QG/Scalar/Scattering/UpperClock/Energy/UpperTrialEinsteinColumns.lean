import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylor

/-! The strong Sobolev coordinates of the actual localized Taylor columns. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

private def trialStrongWeight (R : ℝ) : Space3 → ℂ :=
  (closedBall (0 : Space3) R).indicator fun k => ((1 + ‖k‖ ^ 2 : ℝ) : ℂ)

private theorem trialStrongWeight_measurable (R : ℝ) : Measurable (trialStrongWeight R) :=
  (show Measurable (fun k : Space3 => ((1 + ‖k‖ ^ 2 : ℝ) : ℂ)) by fun_prop).indicator
    isClosed_closedBall.measurableSet

private theorem trialStrongWeight_bound (R : ℝ) (k : Space3) :
    ‖trialStrongWeight R k‖ ≤ 1 + R ^ 2 := by
  by_cases hk : k ∈ closedBall (0 : Space3) R
  · rw [trialStrongWeight, indicator_of_mem hk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hk) 2) 1
  · rw [trialStrongWeight, indicator_of_notMem hk, norm_zero]
    positivity

/-- On the support of the outgoing taper this is the actual strong
coordinate weight. Its bounded extension away from the support is zero. -/
def trialStrongCoordinates (R : ℝ) : TrialColumnSpace →L[ℝ] TrialColumnSpace :=
  mulPhase (trialStrongWeight_measurable R) (trialStrongWeight_bound R)

theorem trialStrongCoordinates_norm_le (R : ℝ) : ‖trialStrongCoordinates R‖ ≤ 1 + R ^ 2 :=
  mulPhase_opNorm (trialStrongWeight_measurable R) (trialStrongWeight_bound R)

private theorem trialStrongCoordinates_ae {R : ℝ} (v : TrialColumnSpace) (a : Component)
    (hv : ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → v a k = 0) :
    ⇑(trialStrongCoordinates R v a) =ᵐ[volume] fun k => (bracket k ^ 2 : ℝ) • v a k := by
  filter_upwards [mulPhase_ae (trialStrongWeight_measurable R) (trialStrongWeight_bound R) v a,
    hv] with k h hk
  unfold trialStrongCoordinates
  rw [h]
  by_cases hball : k ∈ closedBall (0 : Space3) R
  · rw [trialStrongWeight, indicator_of_mem hball, bracket, Real.sq_sqrt (by positivity)]
    rfl
  · rw [hk hball, mul_zero, smul_zero]

/-- For physical data supported on the fixed ball the bounded map is
exactly the published strong-coordinate map. -/
theorem trialStrongCoordinates_physical {R : ℝ} {y : Amp} (hy₀ : X 0 y) (hy₂ : X 2 y)
    (hs : ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → y k = 0) :
    trialStrongCoordinates R (coordinates 0 y) = coordinates 2 y := by
  have hcoord (m : ℕ) (hy : X m y) (a : Component) :
      ⇑(coordinates m y a) =ᵐ[volume] fun k => xWeight m y k a := by
    rw [coordinates, dite_eq_left (hy.1 a)]
    exact (hy.1 a).coeFn_toLp
  funext a
  have he : ⇑(coordinates 0 y a) =ᵐ[volume] fun k => y k a :=
    (hcoord 0 hy₀ a).mono fun k hk => by simpa [xWeight, weightedAmp] using hk
  have hs' : ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R →
      coordinates 0 y a k = 0 := by
    filter_upwards [he, hs] with k hks hsy hk
    rw [hks, hsy hk]
    rfl
  apply Lp.ext
  filter_upwards [trialStrongCoordinates_ae (coordinates 0 y) a hs', he, hcoord 2 hy₂ a]
    with k hk h₀ h₂
  rw [hk, h₀, h₂]
  rfl

private theorem trialAmplitude_x_zero {y : Amp} (hy : Amplitude y) : X 0 y := by
  change Amplitude (fun k => bracket k ^ (0 : ℕ) • y k)
  simpa only [pow_zero, one_smul] using hy

/-- The unweighted coordinate energy is the physical free pairing. -/
theorem trialFreeColumnEnergy_physical {y : Amp} (hy : Amplitude y) :
    trialFreeColumnEnergy (coordinates 0 y) = (pairAmp y y).re := by
  have hX := trialAmplitude_x_zero hy
  have h (a : Component) : ⇑(coordinates 0 y a) =ᵐ[volume] fun k => y k a := by
    rw [coordinates, dite_eq_left (hX.1 a)]
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hX.1 a).coeFn_toLp
  unfold trialFreeColumnEnergy pairAmp
  have hInt (a : Component) : Integrable (fun k => conj (y k a) * y k a) volume :=
    (hy.1 a).star.integrable_mul (hy.1 a)
  rw [integral_finsetSum Finset.univ (fun a _ => hInt a), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (coordinates 0 y a)
  rw [L2.inner_def, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at he
  rw [← Complex.ofReal_re (‖coordinates 0 y a‖ ^ 2), ← he]
  congr 1
  apply integral_congr_ae
  filter_upwards [h a] with k hk
  simpa only [RCLike.inner_apply', mul_comm] using
    congrArg (fun z : ℂ => conj z * z) hk

/-- An inverse shear that agrees on physical amplitudes identifies the
stationary-action germ used by the differentiated rows. -/
theorem trialEinsteinRemainder_physical (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    {R : ℝ} {y z : Amp} (hy : Amplitude y) (hy₂ : X 2 y)
    (hs : ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → y k = 0)
    (hzs : SmoothEnergy z) (hz : inBall (einsteinStationary c).radius z)
    (hShear : coordinates 2 z = coordinates 2 y - S (coordinates 2 y) (coordinates 2 y)) :
    trialEinsteinRemainder c S (trialStrongCoordinates R) (coordinates 0 y) =
      Energy.action c z 0 ((einsteinStationary c).lift z) - (pairAmp y y).re := by
  have hX := trialAmplitude_x_zero hy
  rw [trialEinsteinRemainder, trialStrongCoordinates_physical hX hy₂ hs, ← hShear,
    trialFreeColumnEnergy_physical hy, ((einsteinStationary c).constrained z hz hzs).2.2.1]
  rfl

/-- In any linear family of finite test configurations on the outgoing
support, the Wick input is the literal mixed derivative of the physical
stationary action after applying the inverse shear to that family. -/
theorem trialEinsteinTaylor_physicalFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    {R : ℝ} (L : E →L[ℝ] TrialColumnSpace) (y z : E → Amp)
    (h : ∀ᶠ u in 𝓝 0,
      L u = coordinates 0 (y u) ∧ Amplitude (y u) ∧ X 2 (y u) ∧
      (∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → y u k = 0) ∧
      SmoothEnergy (z u) ∧ inBall (einsteinStationary c).radius (z u) ∧
      coordinates 2 (z u) = coordinates 2 (y u) - S (coordinates 2 (y u)) (coordinates 2 (y u)))
    (n : ℕ) (v : Fin n → E) :
    (trialDifferentiatedTerm (trialEinsteinRemainder c S (trialStrongCoordinates R)) n).form
      (fun i => L (v i)) =
    ((iteratedFDeriv ℝ n (fun u => Energy.action c (z u) 0 ((einsteinStationary c).lift (z u)) -
      (pairAmp (y u) (y u)).re) 0 v / (Nat.factorial n : ℝ) : ℝ) : ℂ) := by
  apply trialDifferentiatedTerm_comp (trialEinsteinRemainder_analytic c S (trialStrongCoordinates R))
  filter_upwards [h] with u hu
  obtain ⟨hL, hy, hy₂, hs, hzs, hz, hS⟩ := hu
  change _ = trialEinsteinRemainder c S (trialStrongCoordinates R) (L u)
  rw [hL, trialEinsteinRemainder_physical c S hy hy₂ hs hzs hz hS]

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- Each weighted Taylor column uses the exact phase-space weight on its
original screened Fourier column, including the amplitude-to-energy factor. -/
theorem trialStrongCoordinates_localizedColumn_ae {R : ℝ}
    (hs : Function.support θ' ⊆ closedBall (0 : Space3) R)
    (c : Constants) (d a : Component) (k : Space3) :
    ⇑(trialStrongCoordinates R (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k) a) =ᵐ[volume]
      fun p => (bracket p ^ 2 : ℝ) •
        ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * trialLocalizedColumn g θ θ' a d p k) := by
  let z := trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k
  let v := trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k
  let α : ℂ := Real.sqrt (c.hbar * ‖k‖)
  have hv : ⇑(v a) =ᵐ[volume] fun p => α * trialLocalizedColumn g θ θ' a d p k := by
    filter_upwards [Lp.coeFn_smul α z, trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d k]
      with p hp hq
    change (α • z) p = _
    rw [hp]
    change α * z p = _
    rw [hq]
  have hv' : ∀ᵐ p ∂(volume : Measure Space3), p ∉ closedBall (0 : Space3) R → v a p = 0 := by
    filter_upwards [hv] with p hp hb
    have hz : θ' p = 0 := not_not.mp fun hn => hb (hs hn)
    rw [hp, trialLocalizedColumn_output_support g θ θ' a d hz, mul_zero]
  exact (trialStrongCoordinates_ae v a hv').trans
    (hv.mono fun p hp => congrArg (fun w : ℂ => (bracket p ^ 2 : ℝ) • w) hp)

end QG.Scalar.Scattering
