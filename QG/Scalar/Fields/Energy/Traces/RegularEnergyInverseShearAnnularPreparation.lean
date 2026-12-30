import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAction
import QG.Scalar.Geometry.Normalization.RecenterShear
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation

/-! The annular Hamiltonian vector field and the literal tapered preparation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private smoothEnergy_of_bounded_support from QG.Scalar.Geometry.Normalization.RecenterShear

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2048

variable {c : Constants} {lo hi : ℝ}

private theorem regularEnergyAnnularCubic_polynomial (A : RegularEnergyAnnularCubic c lo hi)
    (u v : realFrameSpace) (t : ℝ) :
    A.form (u + t • v) (u + t • v) (u + t • v) =
      A.form u u u + 3 * t * A.form u u v + 3 * t ^ 2 * A.form u v v +
        t ^ 3 * A.form v v v := by
  have h₁ : A.form u v u = A.form u u v := A.swap₂ _ _ _
  have h₂ : A.form v u u = A.form u u v := (A.swap₁ _ _ _).trans h₁
  have h₃ : A.form v u v = A.form u v v := A.swap₁ _ _ _
  have h₄ : A.form v v u = A.form u v v := (A.swap₂ _ _ _).trans h₃
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, h₁, h₂, h₃, h₄]
  ring

/-- The derivative of the literal annular cubic density's integral on a
physical amplitude line is its original symplectic pairing with the
selected Riesz shift. -/
theorem regularEnergyAnnularCubic_hasDerivAt (A : RegularEnergyAnnularCubic c lo hi)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    HasDerivAt
      (fun t : ℝ => (∫ p, regularEnergyAnnularCubicDensity c lo hi
        (frameRep (shift (z + t • w))) p).re)
      (2 * c.hbar * (pairAmp (regularEnergyAnnularShift A z) w).im) 0 := by
  let u := shift z
  let v := shift w
  have hLin (t : ℝ) : shift (z + t • w) = u + t • v := by
    have he : t • w = (t : ℂ) • w := by
      funext k i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he, shift_add hz (amplitude_smul _ hw), shift_smul t hw]
  simp_rw [← A.diagonal, hLin, regularEnergyAnnularCubic_polynomial]
  rw [regularEnergyAnnularShift_pairing A z hw]
  have hId := hasDerivAt_id (0 : ℝ)
  have h₁ := (hId.const_mul 3).mul_const (A.form u u v)
  have h₂ := ((hId.pow 2).const_mul 3).mul_const (A.form u v v)
  have h₃ := (hId.pow 3).mul_const (A.form v v v)
  convert ((h₁.const_add (A.form u u u)).add h₂).add h₃ using 1
  · rfl
  · norm_num [u, v]

/-- On the taper plateau the actual annular inverse shear can be evaluated
using the tapered input, with a low pass on the untouched amplitude. -/
theorem regularEnergyAnnularInverse_prepare {s : Schedule} {j : ℕ}
    (S : Stage s j) (A : RegularEnergyAnnularCubic units lo hi)
    (hBand : hi ≤ s.band j / 2) {z : Amp} (hz : Amplitude z) :
    let taper := weightedAmp z fun k => S.taper ‖k‖
    regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) z =
      toEnergy units (taper - regularEnergyAnnularShift A ((regularEnergyAnnularBand lo hi).indicator taper)) := by
  intro taper
  have he : regularEnergyAnnularInverse A z =
      z - regularEnergyAnnularShift A ((regularEnergyAnnularBand lo hi).indicator z) :=
    congrArg (z - ·) (regularEnergyAnnularShift_restrict A hz)
  unfold regularEnergyInverseShearPrepare
  rw [he]
  exact regularEnergyInverseShearPrepare_annular S lo hi hBand (regularEnergyAnnularShift A)
    (regularEnergyAnnularShift_support A) z

/-- Preparation with the literal inverse shear supplies every Fourier energy
weight. The band bound survives the active physical dilation. -/
theorem regularEnergyAnnularInverse_smoothEnergy_of_pos {s : Schedule} {j : ℕ}
    (S : Stage s j) (A : RegularEnergyAnnularCubic units lo hi)
    {L : ℝ} (hL : 0 < L) {z : Amp} (hz : Amplitude z) :
    SmoothEnergy (dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) z)) := by
  let w (k : Space3) := S.taper ‖k‖
  let f := regularEnergyAnnularInverse A z
  have hf : Amplitude f := amplitude_sub hz (regularEnergyAnnularShift_valid A z)
  have hX : X 0 f := by
    have he : xWeight 0 f = f := by
      funext k
      simp [xWeight, weightedAmp]
    unfold X
    rwa [he]
  have hTaper : Continuous S.taper := by
    have ht : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using ht
  have hW : Amplitude (weightedAmp f w) :=
    (weighted_amplitude_of_X hX (hTaper.measurable.comp measurable_norm)
      (B := 1) fun k => by
        have h := taper_interval S ‖k‖
        change |S.taper ‖k‖| ≤ 1 * bracket k ^ 0
        simpa only [abs_of_nonneg h.1, pow_zero, mul_one] using h.2).1
  have hSupport : ∀ᵐ k ∂volume, s.band j < ‖k‖ → weightedAmp f w k = 0 := by
    refine .of_forall fun k hk => ?_
    have he : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ hk.le]
    simp [weightedAmp, w, he]
  have hEnergy := smoothEnergy_of_bounded_support hW hSupport
  exact fun m => (dilatedEnergy_X_of_pos hL (hEnergy m)).1

theorem regularEnergyAnnularInverse_smoothEnergy {s : Schedule} {j : ℕ}
    (S : Stage s j) (A : RegularEnergyAnnularCubic units lo hi)
    {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4) {z : Amp} (hz : Amplitude z) :
    SmoothEnergy (dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) z)) :=
  regularEnergyAnnularInverse_smoothEnergy_of_pos S A ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1) hz

end QG.Scalar.Fields
