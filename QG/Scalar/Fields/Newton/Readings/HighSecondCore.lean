import QG.Boson.LabelBounds
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelSeparation
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential

/-! Extend the signed symmetrizer identity from weighted labels by symmetry. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Dynamics.Radiation Canonical.BH.RegularFlow
open QG.Scalar.Geometry (AmpCore toEnergy_X_two)
open private amplitude_congr from QG.Scalar.Geometry.Flow.FlowSelection
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private pairAmp_im_real_smul from QG.Scalar.Fields.Newton.Readings.NewtonJetLine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A smooth symmetric symmetrizer agreeing with the signed differential
on weighted tests agrees on the entire amplitude core. -/
theorem high_second_core {I : Set ℝ} {s : ℝ} (hs : s ∈ I)
    {R : ℝ → ValidAmp → Amp} (hR : BroadDifferential I R) (c : Constants)
    (r : ℝ) {S : Amp → Amp}
    (hS : ∀ x, SmoothEnergy x → SmoothEnergy (S x))
    (hSym : ∀ x y, SmoothEnergy x → SmoothEnergy y →
      (pairAmp (S x) y).re = (pairAmp x (S y)).re)
    (hWeighted : ∀ x, ∀ hx : AmpCore c x,
      (∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c x))) →
      newtonSignedLabel c (S x) =ᵐ[volume] r • newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩) :
    ∀ x, ∀ hx : AmpCore c x,
      newtonSignedLabel c (S x) =ᵐ[volume] r • newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩ := by
  intro x hx
  let X₀ : ValidAmp := ⟨toAmp c x, hx.2⟩
  have hValid (z : ValidAmp) : Amplitude (R s z) :=
    (hR.curve (fun _ => z) continuousOn_const).valid s hs
  have hLabel {a : Amp} (ha : SmoothEnergy a) : Amplitude (newtonSignedLabel c a) :=
    amplitude_smul Complex.I (toEnergy_X_two c (ha 2)).1
  have hPairRight {a b : Amp} (he : a =ᵐ[volume] b) (v : Amp) :
      pairAmp v a = pairAmp v b := by
    rw [← pair_conj a v, ← pair_conj b v, pair_congr_left he]
  have hSigned (a b : Amp) : (pairAmp (newtonSignedLabel c a) b).im =
      -(pairAmp a (toEnergy c b)).re := by
    linarith only [newton_signed_label_pair c a b]
  have hSignedCore (a : Amp) :
      (pairAmp (newtonSignedLabel c a) (toAmp c x)).im = -(pairAmp a x).re := by
    rw [hSigned, hPairRight (toEnergy_toAmp c x)]
  refine newton_label_separation c.quantum (hLabel (hS x hx.1))
    (amplitude_add (line_valid (hLabel hx.1) r) (hValid X₀)) ?_
  intro z
  let v := amplitude c.hbar z
  let y := toEnergy c v
  have hv : Amplitude v := amplitude_valid c.quantum z
  have hvW (m : ℕ) : Amplitude (weightAmp (labelWeight m) v) :=
    weighted_amplitude_valid m c.quantum z
  have hRep : toAmp c y =ᵐ[volume] v := toAmp_toEnergy c v
  have hy : AmpCore c y :=
    ⟨fun m => (newton_energy_label c m hv (hvW (m + 1))).1, (amplitude_congr hRep).mpr hv⟩
  have hyW (m : ℕ) : Amplitude (weightAmp (labelWeight m) (toAmp c y)) :=
    (amplitude_congr (hRep.mono fun k hk => by simp only [weightAmp, hk])).mpr (hvW m)
  let Y₀ : ValidAmp := ⟨toAmp c y, hy.2⟩
  have hPairS : (pairAmp (newtonSignedLabel c (S x)) v).im =
      (pairAmp (newtonSignedLabel c (S y)) (toAmp c x)).im := by
    rw [hSigned, hSignedCore]
    change -(pairAmp (S x) y).re = -(pairAmp (S y) x).re
    rw [hSym x y hx.1 hy.1, ← pair_conj x (S y), Complex.conj_re]
  have hPairFree : (pairAmp (newtonSignedLabel c y) (toAmp c x)).im =
      (pairAmp (newtonSignedLabel c x) v).im := by
    rw [hSignedCore, hSigned]
    change -(pairAmp y x).re = -(pairAmp x y).re
    rw [← pair_conj x y, Complex.conj_re]
  have hPairR : (pairAmp (R s Y₀) (toAmp c x)).im = (pairAmp (R s X₀) v).im := by
    rw [← hPairRight hRep (R s X₀), ← pair_conj (toAmp c x) (R s Y₀),
      ← pair_conj (toAmp c y) (R s X₀), Complex.conj_im, Complex.conj_im]
    exact congrArg Neg.neg (hR.symmetry s hs Y₀ X₀)
  change (pairAmp (newtonSignedLabel c (S x)) v).im =
    (pairAmp (r • newtonSignedLabel c x + R s X₀) v).im
  rw [hPairS, pair_congr_left (hWeighted y hy hyW),
    pair_add_left (line_valid (hLabel hy.1) r) (hValid Y₀) hx.2,
    pair_add_left (line_valid (hLabel hx.1) r) (hValid X₀) hv,
    Complex.add_im, Complex.add_im, pairAmp_im_real_smul, pairAmp_im_real_smul, hPairFree, hPairR]

end QG.Scalar.Fields
