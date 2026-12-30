import QG.Scalar.Geometry.Radial.Evolution.RadialCompletedOperatorContinuity
import QG.Scalar.Geometry.Radial.Regularity.RadialControlledUpperPath
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedSignedEnergy

/-! The all-order signed path of the literal selected Einstein generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}

/-- A single family of loss-one realizations on the compact interval,
with strong continuity at order six. -/
theorem radial_completed_rate_operators (A : Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ B : ℕ → ℝ → Phase →L[ℝ] Phase,
      (∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ a ∈ I, ‖B m a‖ ≤ C) ∧
      (∀ m, 6 ≤ m → ∀ a ∈ I, ∀ w : smoothEnergies,
        B m a (coordinates (m+1) w) = coordinates m (radialCompletedRate A a w)) ∧
      ∀ p, ContinuousOn (fun a => B 6 a p) I := by
  obtain ⟨C₆,hC₆,B₆,hB₆,hTime⟩ := radial_completed_orderSix_continuous_operator A hI
  choose C hC B hB using fun m : {m : ℕ // 6 ≤ m} =>
    radial_completed_rate_operator A hI m.2
  let G (m : ℕ) : ℝ → Phase →L[ℝ] Phase :=
    if m = 6 then B₆ else if h : 6 ≤ m then B ⟨m,h⟩ else 0
  refine ⟨G, fun m hm => ?_, fun m hm a ha w => ?_, fun p => ?_⟩
  · by_cases he : m = 6
    · subst m
      exact ⟨C₆,hC₆,fun a ha => by simpa only [G,ite_eq_left rfl] using (hB₆ a ha).1⟩
    · exact ⟨C ⟨m,hm⟩,hC ⟨m,hm⟩,fun a ha => by
        simpa only [G,ite_eq_right he,dite_eq_left hm] using (hB ⟨m,hm⟩ a ha).1⟩
  · by_cases he : m = 6
    · subst m
      simpa only [G,ite_eq_left rfl] using (hB₆ a ha).2 w
    · simpa only [G,ite_eq_right he,dite_eq_left hm] using (hB ⟨m,hm⟩ a ha).2 w
  · simpa only [G,ite_eq_left rfl] using hTime p

/-- The selected smooth rate on its Fourier domain. The arbitrary value
off the domain has no role in the evolution. -/
def radialSignedGenerator (A : Canonical.BH.Continuation g J) (a : ℝ) (w : Amp) : Amp :=
  if h : SmoothEnergy w then radialCompletedRate A a ⟨w,h⟩ else 0

theorem radial_signed_generator_spec (A : Canonical.BH.Continuation g J) (a : ℝ)
    {w : Amp} (hw : SmoothEnergy w) :
    SmoothEnergy (radialSignedGenerator A a w) ∧
      RadialAffinePhaseRate A a w (coordinates 6 (radialSignedGenerator A a w)) := by
  rw [radialSignedGenerator,dite_eq_left hw]
  exact ⟨(radialCompletedRate A a ⟨w,hw⟩).property, radial_completed_rate_spec A a ⟨w,hw⟩⟩

/-- The signed uncut path exists for every annular input, on any fixed
compact time interval. At each phase order the bound is common to all
inputs on that interval. -/
theorem radial_selected_smooth_path (A : Canonical.BH.Continuation g J) (d : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ x : Amp, SmoothEnergy (toEnergy units x) →
      ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
        (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
          ∀ m, xNorm m (toEnergy units (w s)) ≤ C (max m 6) * xNorm (max m 6) (toEnergy units x)) ∧
        ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
          (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
            (coordinates m (radialSignedGenerator A (d+s) (toEnergy units (w s)))) s) ∧
          RadialAffinePhaseRate A (d+s) (toEnergy units (w s))
            (coordinates 6 (radialSignedGenerator A (d+s) (toEnergy units (w s)))) := by
  let I := Icc (d-H-1) (d+H+1)
  have hDate (s : ℝ) (hs : s ∈ Icc (-H-1) (H+1)) : d+s ∈ I :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨B,hBound,hRead,hTime⟩ := radial_completed_rate_operators A (I := I) isCompact_Icc
  let L (s : ℝ) := radialSignedGenerator A (d+s)
  have hH : 0 ≤ H := hT.trans hTH.le
  have hGenerator (s : ℝ) (hs : s ∈ Icc (-H-1) (H+1)) (y : Amp) (hy : SmoothEnergy y) :
      SmoothEnergy (L s y) ∧
        (∀ m, 6 ≤ m → B m (d+s) (coordinates (m+1) y) = coordinates m (L s y)) ∧
        RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)) := by
    have h := radial_signed_generator_spec A (d+s) hy
    refine ⟨h.1,fun m hm => ?_,h.2⟩
    simpa only [L,radialSignedGenerator,dite_eq_left hy] using hRead m hm (d+s) (hDate s hs) ⟨y,hy⟩
  choose C hC hEnergy using fun m : {m : ℕ // 6 ≤ m} =>
    radial_upper_taper_energy_at_order A d m.2 hH L
      (fun s _ y hy => radial_signed_generator_spec A (d+s) hy)
  let D (m : ℕ) := if hm : 6 ≤ m then C ⟨m,hm⟩ else 0
  have hD (m : ℕ) : 0 ≤ D m := by
    by_cases hm : 6 ≤ m
    · simpa only [D,dite_eq_left hm] using hC ⟨m,hm⟩
    · simp only [D,dite_eq_right hm,le_refl]
  refine ⟨D,hD,fun x hx => ?_⟩
  exact radial_smooth_path_of_controlled_upper_tapers A d hT hTH (L := L) (fun m s => B m (d+s))
    hGenerator
    (fun m hm => by
      obtain ⟨E,hE,hBound⟩ := hBound m hm
      exact ⟨E,hE,fun s hs => hBound (d+s) (hDate s hs)⟩)
    (fun p => (hTime p).comp (continuous_const.add continuous_id).continuousOn hDate)
    hx (K := fun m => D m * xNorm m (toEnergy units x)) (fun m hm n u hInit hSmooth hDiff s hs => by
      simpa only [D,dite_eq_left hm] using hEnergy ⟨m,hm⟩ n u _ (hx m) hInit hSmooth
        (fun s hs => hDiff s hs m) s hs)

theorem radial_selected_signed_path (A : Canonical.BH.Continuation g J) (d : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ x : Amp, Annular x →
      ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
        (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
          ∀ m, xNorm m (toEnergy units (w s)) ≤ C (max m 6) * xNorm (max m 6) (toEnergy units x)) ∧
        ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
          (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
            (coordinates m (radialSignedGenerator A (d+s) (toEnergy units (w s)))) s) ∧
          RadialAffinePhaseRate A (d+s) (toEnergy units (w s))
            (coordinates 6 (radialSignedGenerator A (d+s) (toEnergy units (w s)))) := by
  obtain ⟨C,hC,hPath⟩ := radial_selected_smooth_path A d hT hTH
  exact ⟨C,hC,fun x hx => hPath x (annular_toEnergy_smooth hx)⟩

end QG.Scalar.Geometry.Dirichlet
