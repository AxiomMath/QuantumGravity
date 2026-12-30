import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardPhase
import QG.Scalar.Measurements.Stations.Readout.StationPulledPlane

/-! Interpret phase-corrected flight limits in the mark algebra and its commutant. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Canonical.Null QG.Witness QG.Scalar.Laboratory
open QG.Scalar.Dynamics.Einstein (phasedCut)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private flightUnitary from QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : QG.ScalarModel.Null.Harmonics}
  {positive : Bool}

/-- Phase-corrected Weyl limits supply unitary approximations in the pulled
mark algebra for completed profiles and in its commutant for their symplectic complement. -/
theorem stationMarkLimits (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent) (A : Set QG.ScalarModel.Null.Profile)
    (hA : ∀ F ∈ A, QG.ScalarModel.Null.completed D.B F)
    {α : Type} (l : Filter α) (L t : α → ℝ) (hL : ∀ᶠ a in l, 0 < L a)
    (hRet : ∀ g : Amp, Amplitude g → ∃ φ : α → ℂ, (∀ a, ‖φ a‖ = 1) ∧
      ∀ v, Tendsto (fun a => (φ a • (faceFlight w z (L a) (t a)).pull
        (unitaryOp (w.W (dilate (L a) ((S [(z, t a)]).direct g))))) v) l
        (𝓝 (x.F.D g v))) :
    let M := fun a => (faceFlight w z (L a) (t a)).pull '' atMark w V S (L a) (t a) A
    (∀ᶠ a in l, generated (M a) = M a) ∧
    (∀ F ∈ A, ∃ U : α → Unitary x.H x.H,
      (∀ᶠ a in l, unitaryOp (U a) ∈ M a) ∧
      ∀ v, Tendsto (fun a => U a v) l (𝓝 (x.F.D (V.f F) v))) ∧
    (∀ g : Amp, Amplitude g → (∀ F ∈ A, (pairAmp g (V.f F)).im = 0) →
      ∃ U : α → Unitary x.H x.H,
      (∀ᶠ a in l, unitaryOp (U a) ∈ commutant (M a)) ∧
      ∀ v, Tendsto (fun a => U a v) l (𝓝 (x.F.D g v))) := by
  intro M
  let P (a : α) := flightUnitary w z (L a) (t a)
  let f (a : α) (g : Amp) := dilate (L a) ((S [(z, t a)]).direct g)
  have hPull (a : α) (T : Op x.H) : (faceFlight w z (L a) (t a)).pull T = pullOp (P a) T :=
    rotationPull (P a) T
  have hM (a : α) : M a =
      generated (Set.range fun F : A => pullOp (P a) (unitaryOp (w.W (f a (V.f F))))) := by
    dsimp only [M]
    simp_rw [hPull, atMark, markPull_generated, Set.image_image]
    congr 1
    ext T
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩
    · rintro ⟨F, rfl⟩
      exact ⟨F, F.property, rfl⟩
  have hValid (a : α) (ha : 0 < L a) {g : Amp} (hg : Amplitude g) : Amplitude (f a g) := by
    obtain ⟨B, hB⟩ := (S [(z, t a)]).continuous.1
    exact dilate_valid ha (hB _ hg).1
  have hProfile (F : QG.ScalarModel.Null.Profile) (hF : F ∈ A) : Amplitude (V.f F) :=
    (V.norm F (hA F hF)).1
  let plane (a : α) (ha : 0 < L a) :=
    stationPulledPlane w (P a) (fun F : A => f a (V.f F))
      (fun F => hValid a ha (hProfile F F.property))
  have hApprox (g : Amp) (hg : Amplitude g) :
      ∃ (φ : α → ℂ) (U : α → Unitary x.H x.H),
        (∀ a, unitaryOp (U a) = φ a • pullOp (P a) (unitaryOp (w.W (f a g)))) ∧
        ∀ v, Tendsto (fun a => U a v) l (𝓝 (x.F.D g v)) := by
    obtain ⟨φ, hφ, hLim⟩ := hRet g hg
    let U (a : α) := phasedCut (((P a).trans (w.W (f a g))).trans (P a).symm) (φ a) (hφ a)
    have hOp (a : α) : unitaryOp (U a) = φ a • pullOp (P a) (unitaryOp (w.W (f a g))) := by
      ext v
      rfl
    refine ⟨φ, U, hOp, fun v => ?_⟩
    have hv := hLim v
    simp only [hPull] at hv
    exact hv.congr fun a => (congrArg (fun T : Op x.H => T v) (hOp a)).symm
  refine ⟨hL.mono (fun a ha => ?_), ?_, ?_⟩
  · rw [hM a]
    exact (plane a ha).1
  · intro F hF
    obtain ⟨φ, U, hU, hLim⟩ := hApprox (V.f F) (hProfile F hF)
    refine ⟨U, hL.mono fun a ha => ?_, hLim⟩
    rw [hU a, hM a]
    exact (plane a ha).2.1 ⟨F, hF⟩ (φ a)
  · intro g hg hPair
    obtain ⟨φ, U, hU, hLim⟩ := hApprox g hg
    refine ⟨U, hL.mono fun a ha => ?_, hLim⟩
    rw [hU a, hM a]
    refine (plane a ha).2.2 (f a g) (hValid a ha hg) (fun F => ?_) (φ a)
    dsimp only [f]
    rw [dilate_pair ha, (S [(z, t a)]).symplectic _ _ hg (hProfile F F.property)]
    exact hPair F F.property

end QG.Scalar.Measurements.Stations
