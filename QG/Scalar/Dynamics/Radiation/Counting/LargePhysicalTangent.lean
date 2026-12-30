import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointReached
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels

/-! The inverse adjoint on the physical screen, and the covariance
of each normalized field in the moving comparison. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Scalar.Laboratory
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- The implementer acts on the screened L² space. Only the inverse
has to converge strongly in the covariance comparison. -/
def FittedTangentAt (S : Sectors H) (V : ℕ → Unitary H H) (l : Filter ℕ) : Prop :=
  ∃ (T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace)
    (F : amplitudeSpace ≃ₗᵢ[ℂ] amplitudeSpace) (B : ℝ),
    (∀ n u v, (⟪T n u,T n v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
    (∀ u, Tendsto (fun n => (T n).symm u) l (𝓝 (F.symm u))) ∧
    (∀ᶠ n in l, ‖(T n).symm.toContinuousLinearMap‖ ≤ B) ∧
    ∀ᶠ n in l, ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      T n (amplitudePoint hf) = amplitudePoint hg →
      ∀ v, S.displacement g (V n v) = V n (S.displacement f v)

private theorem point_line {g : Amp} (hg : Amplitude g) (t : ℝ) :
    amplitudePoint (amplitude_smul (t : ℂ) (amplitude_smul Complex.I hg)) =
      t • (Complex.I • amplitudePoint hg) := by
  apply Subtype.ext
  change ampLp ((t : ℂ) • (Complex.I • g)) = t • (Complex.I • ampLp g)
  rw [ampLp_smul _ (amplitude_smul Complex.I hg), ampLp_smul _ hg]
  rfl

set_option maxHeartbeats 800000 in
private theorem tangent_line
    (T : amplitudeSpace ≃L[ℝ] amplitudeSpace)
    (hT : ∀ u v, (⟪T u,T v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)
    {p g : Amp} (hp : Amplitude p) (hg : Amplitude g)
    (h : amplitudePoint hp = T.toContinuousLinearMap.adjoint (amplitudePoint hg)) (t : ℝ) :
    T (amplitudePoint (amplitude_smul (t : ℂ) (amplitude_smul Complex.I hp))) =
      amplitudePoint (amplitude_smul (t : ℂ) (amplitude_smul Complex.I hg)) := by
  have hp' : amplitudePoint hp = (-Complex.I) • T.symm (Complex.I • amplitudePoint hg) :=
    h.trans (symplectic_adjoint_apply T hT _)
  have hI : Complex.I • amplitudePoint hp = T.symm (Complex.I • amplitudePoint hg) := by
    rw [hp', smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [point_line hp, point_line hg, hI, map_smul, T.apply_symm_apply]

/-- Apply the screen adjoint to the actual labels, realizing the result
by valid amplitudes before differentiating the implemented Weyl lines. -/
theorem fittedClock_wick_of_tangent (S : Sectors x.H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    {b : ℕ → ℝ} {C : ℕ → Four} {ψ : ℕ → x.H.E} {l : Filter ℕ}
    (hψ : ∀ᶠ n in l, ‖ψ n‖ = 1)
    (J V : ℕ → Unitary x.H x.H) (hV : FittedTangentAt S V l)
    (g : ℕ → Index → ValidAmp) (Lg : ∀ n i, OneDateLadder S (g n i).val)
    (hLabel : ∀ i, Tendsto (fun n => amplitudePoint (g n i).property) l
      (𝓝 (amplitudePoint (chargeGaussian_coordinate_valid hr he i))))
    (hPrice : FittedClockPrices S J V (fun n i => (Lg n i).Y) b C ψ l) :
    FittedClockWickComparison r b C ψ l := by
  obtain ⟨T,F,B,hT,hInv,hB,hW⟩ := hV
  have hRep (n : ℕ) (i : Index) : ∃ p : ValidAmp,
      amplitudePoint p.property = (T n).toContinuousLinearMap.adjoint
        (amplitudePoint (g n i).property) := by
    obtain ⟨p,hp,h⟩ := point_repr ((T n).toContinuousLinearMap.adjoint
      (amplitudePoint (g n i).property))
    exact ⟨⟨p,hp⟩,h⟩
  choose p hp using hRep
  let Lp (n : ℕ) (i : Index) := (oneDateLadder_exists S (p n i).property).some
  refine fittedClock_wick_of_reached_suffixes S hr he hψ J V g p Lg Lp ?_ F.symm ?_ hPrice
  · filter_upwards [hW] with n hw
    intro i t v
    exact hw _ _ (tangent_line (T n) (hT n) (p n i).property (g n i).property (hp n i) t) v
  · intro i
    simp_rw [hp]
    exact symplectic_adjoint_tendsto T F hT hInv hB (hLabel i)

/-- Fix a representative also before the start of the estimates. -/
def clockLabel (f : Amp) : ValidAmp := by
  classical
  exact if hf : Amplitude f then ⟨f,hf⟩ else ⟨0,zero_amplitude⟩

theorem clockLabel_valid {f : Amp} (hf : Amplitude f) : (clockLabel f).val = f := by
  simp [clockLabel,hf]

theorem clockLabel_tendsto {l : Filter ℕ} {f : ℕ → Amp} {g : Amp} (h : L2Limit l f g) :
    Tendsto (fun n => amplitudePoint (clockLabel (f n)).property) l (𝓝 (amplitudePoint h.1)) := by
  apply tendsto_subtype_rng.mpr
  apply (fittedEndpoint_label_ambient_limit h).congr'
  filter_upwards [h.2.1] with n hn
  exact congrArg ampLp (clockLabel_valid hn).symm

end QG.Scalar.Dynamics.Radiation
