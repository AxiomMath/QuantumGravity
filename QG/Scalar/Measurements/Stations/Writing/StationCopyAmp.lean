import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

/-! Transport of ordinary amplitude labels into an isometric screen copy. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson
open QG.Scalar.Laboratory.Enlargement (screenWeyl)
open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private physicalWeyl_congr from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false

variable (E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen)

/-- Take the screen representative of a transported amplitude, with zero
as the value on invalid inputs. -/
def stationCopyAmp (f : Amp) : Amp := if h : Amplitude f then
    frameRep (E (Geometry.amplitudePoint h) : RealFrameAmbient) else 0

theorem stationCopyAmp_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (stationCopyAmp E f) ∧ ampLp (stationCopyAmp E f) =
      (E (Geometry.amplitudePoint hf) : RealFrameAmbient) ∧
      normAmp (stationCopyAmp E f) = normAmp f := by
  rw [stationCopyAmp, dite_eq_left hf]
  let a : QG.Scalar.Laboratory.dialScreen := E (Geometry.amplitudePoint hf)
  refine ⟨dialScreen_valid a, dialScreen_rep a, ?_⟩
  rw [← ampLp_norm (dialScreen_valid a), dialScreen_rep a]
  change ‖E (Geometry.amplitudePoint hf)‖ = normAmp f
  exact (E.norm_map (Geometry.amplitudePoint hf)).trans (ampLp_norm hf)

private theorem stationCopyAmp_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (stationCopyAmp E f) (stationCopyAmp E g) = pairAmp f g := by
  obtain ⟨hf', hLf, _⟩ := stationCopyAmp_valid E hf
  obtain ⟨hg', hLg, _⟩ := stationCopyAmp_valid E hg
  rw [← ampLp_inner hf' hg', hLf, hLg]
  change ⟪E (Geometry.amplitudePoint hf), E (Geometry.amplitudePoint hg)⟫_ℂ = pairAmp f g
  exact (LinearIsometry.inner_map_map (𝕜 := ℂ) (E := QG.Scalar.Laboratory.dialScreen) (E' := QG.Scalar.Laboratory.dialScreen)
    E (Geometry.amplitudePoint hf) (Geometry.amplitudePoint hg)).trans
    (Geometry.amplitudePoint_inner hf hg)

/-- Transport preserves the symplectic relations of a shift frame. -/
theorem stationCopyAmp_shift {ι : Type} {q p : ι → Amp} (h : Shift q p) :
    Shift (fun i => stationCopyAmp E (q i)) (fun i => stationCopyAmp E (p i)) := by
  refine ⟨fun i => ⟨(stationCopyAmp_valid E (h.1 i).1).1,
    (stationCopyAmp_valid E (h.1 i).2).1⟩, fun i j => ?_⟩
  simpa only [stationCopyAmp_pair E (h.1 i).1 (h.1 j).1,
    stationCopyAmp_pair E (h.1 i).2 (h.1 j).2,
    stationCopyAmp_pair E (h.1 i).1 (h.1 j).2] using h.2 i j

/-- The copy relation on screen Weyl operators intertwines the full ordinary
Weyl line of each valid amplitude. -/
theorem stationCopyAmp_weyl {H K : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    (J : Split H K H) (hJ : ∀ u, J.left.pull (unitaryOp (screenWeyl F u)) =
      unitaryOp (screenWeyl F (E u))) {f : Amp} (hf : Amplitude f) (t : ℝ) :
    J.left.pull (unitaryOp (F.D (t • f))) = unitaryOp (F.D (t • stationCopyAmp E f)) := by
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  let a : QG.Scalar.Laboratory.dialScreen := Geometry.amplitudePoint ht
  have ha : a = (t : ℂ) • (Geometry.amplitudePoint hf : QG.Scalar.Laboratory.dialScreen) :=
    Subtype.ext (ampLp_smul (t : ℂ) hf)
  have hOriginal : screenWeyl F a = F.D (t • f) := by
    change F.D (frameRep (a : RealFrameAmbient)) = _
    exact physicalWeyl_congr F (dialScreen_valid a) ht (dialScreen_rep a)
  obtain ⟨hf', hLf, _⟩ := stationCopyAmp_valid E hf
  have hCopy : screenWeyl F (E a) = F.D (t • stationCopyAmp E f) := by
    change F.D (frameRep (E a : RealFrameAmbient)) = _
    apply physicalWeyl_congr F (dialScreen_valid (E a)) (amplitude_smul (t : ℂ) hf')
    rw [dialScreen_rep, ampLp_smul (t : ℂ) hf', hLf]
    exact congrArg Subtype.val ((congrArg E ha).trans
      (E.map_smul (t : ℂ) (Geometry.amplitudePoint hf)))
  simpa only [hOriginal, hCopy] using hJ a

end QG.Scalar.Measurements.Stations
