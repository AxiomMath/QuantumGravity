import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUniform
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurnPolynomial
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRapidGraph
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

/-! Bidirectional comparison on the short response scale. Use one
column-independent phase and keep all energy powers of the installed
turn and its inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

open scoped ComplexConjugate
open private broad_flat_flow_inverse from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatPass

/-- Rapid Hilbert agreement in the two orientations with a common phase. -/
def ResponseAgreement {H : Hilbert} (E : Spectrum H) (s : ResponseScale)
    (U V : ℕ → Unitary H H) : Prop :=
  ∃ ω : ℕ → ℂ, (∀ n, ‖ω n‖ = 1) ∧
    ∀ {v}, ScaleColumn E s 1 v → ∀ p > (0:ℝ), ∀ᶠ n in atTop,
      ‖U n (v n) - ω n • V n (v n)‖ ≤ s.L n^(-p) ∧
      ‖(U n).symm (v n) - conj (ω n) • (V n).symm (v n)‖ ≤ s.L n^(-p)

theorem ResponseAgreement.congr {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U U' V : ℕ → Unitary H H} (h : ResponseAgreement E s U V) (he : U =ᶠ[atTop] U') :
    ResponseAgreement E s U' V := by
  obtain ⟨ω,hω,hb⟩ := h
  refine ⟨ω,hω,fun hv p hp => ?_⟩
  filter_upwards [hb hv p hp,he] with n hn h'
  rwa [← h']

theorem ResponseEvolution.reverse {H : Hilbert} {J : Spectrum H}
    {T : ℝ → Module.End ℂ (movingEnergyCore J)} {V : ℝ → ℝ → Unitary H H}
    (h : ResponseEvolution J T V) (r t : ℝ) : (V r t).symm = V t r := by
  ext v
  apply (V r t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,h.compose,h.identity]

variable {s : ResponseScale} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp}
    {z : Bool} {t : ℝ} {V : ℕ → ℝ → ℝ → Auto} {θ : ℕ → ℝ → ℝ}

include Y in
theorem MiddleArc.agreement
    (h : MiddleArc cube Z.window I s.L (fun n => openingRadius W 1 (s.L n)) x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hI : ∀ n, MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1) (hV : ResponsePropagation (base c).F.energy t V)
    (hRev : ∀ᶠ n in atTop, (V n 0 t).symm = V n t 0)
    (hSol : ∀ᶠ n in atTop, MiddleLeading cube Z.window (I n) (s.L n) t (F z)
      (fun r => toEnergy c (f n r)) (V n 0) (θ n)) :
    let D : ℕ → Amp → Auto := fun n y => pulseLabFrame (base c) completedSectors (s.L n)
      (s.L n • toAmp c (toEnergy c y))
    let U : ℕ → Auto := fun n => ((D n (x n)).trans ((F z).flow ((-1/c.hbar)*t))).trans (D n (f n t)).symm
    ResponseAgreement (base c).F.energy s U (fun n => V n 0 t) ∧
      ScaleTransport (base c).F.energy s U U := by
  intro D U
  let E : Spectrum completedHilbert := (base c).F.energy
  let ω := fun n => cis (θ n t)
  have hω (n : ℕ) : ‖ω n‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ n t)
  let A := fun n => broadPhased (V n 0 t) (θ n t)
  have hAdj (n : ℕ) (v : completedHilbert.E) :
      (A n).symm v = conj (ω n) • (V n 0 t).symm v :=
    phasedCut_symm_apply (V n 0 t) (ω n) (hω n) v
  have hA {v} (hv : ScaleColumn E s 1 v) : ScaleColumn E s 1 (fun n => A n (v n)) :=
    (hV.apply hv (r := fun _ => 0) (q := fun _ => t)
      (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)).smul
        (a := ω) zero_le_one (.of_forall fun n => (hω n).le)
  have hB {v} (hv : ScaleColumn E s 1 v) : ScaleColumn E s 1 (fun n => (A n).symm (v n)) := by
    apply ((hV.apply hv (r := fun _ => t) (q := fun _ => 0)
      (fun _ => right_mem_uIcc) (fun _ => left_mem_uIcc)).smul
        (a := fun n => conj (ω n)) zero_le_one
        (.of_forall fun n => by rw [Complex.norm_conj,hω])).congr
    filter_upwards [hRev] with n hn
    rw [hAdj,hn]
    rfl
  have hApprox {v} (hv : ScaleColumn E s 1 v) :
      ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖U n (v n) - A n (v n)‖ ≤ s.L n^(-p) :=
    h.response_rapid Y (s := s) hF hδ ha hI ht hV hSol hv
  have hInv {v} (hv : ScaleColumn E s 1 v) :=
    response_inverse_rapid U A (fun {_} hu => hB hu) (fun {_} hu => hApprox hu) hv
  have hSmall := response_opening_small W s.large
  have hx := (h.entry.labels (c := c) s.large hSmall).1.centre
  have hg := ((h.exit ht).labels (c := c) s.large hSmall).1.centre
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have hOne : ∀ᶠ n in atTop, 1 ≤ (1 : ℕ → ℝ) n ∧ (1 : ℕ → ℝ) n ≤ s.L n^2 :=
    (s.large.eventually_ge_atTop 1).mono fun _ h₁ => ⟨le_rfl,one_le_pow₀ h₁⟩
  change ResponseAgreement E s U (fun n => V n 0 t) ∧ ScaleTransport E s U U
  refine ⟨⟨ω,hω,fun hv p hp => ?_⟩,ScaleTransport.of_clock ?_ ?_⟩
  · filter_upwards [hApprox hv p hp,hInv hv p hp] with n hn hn'
    rw [hAdj] at hn'
    exact ⟨hn,hn'⟩
  · intro v hv
    refine ⟨ScaleColumn.of_rapid hE (hA hv) hOne (response_turn_polynomial hF z ht hx hg hv)
      (hApprox hv),?_⟩
    simp only [sub_self]
    exact ScaleColumn.zero E s s.clock_nonneg
  · intro v hv
    have hnt : -t ∈ Icc (-1:ℝ) 1 := ⟨neg_le_neg ht.2,by linarith only [ht.1]⟩
    have hPoly := response_turn_polynomial hF z hnt hg hx hv
    simp only [mul_neg,broad_flat_flow_inverse] at hPoly
    refine ⟨ScaleColumn.of_rapid hE (hB hv) hOne hPoly (hInv hv),?_⟩
    simp only [sub_self]
    exact ScaleColumn.zero E s s.clock_nonneg

end QG.Scalar.Dynamics.Einstein
