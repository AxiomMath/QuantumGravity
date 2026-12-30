import QG.Scalar.Fields.Newton.Readings.HighSecondCore
import QG.Scalar.Fields.Newton.Readings.HighSecondValue
import QG.Scalar.Fields.Newton.Readings.HighSecondPhase
import QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry
import QG.Scalar.Fields.Newton.Readings.HighFreeHessian

/-! Polarize the Weyl scalar of the full quadratic coefficient on the
strong phase. The unbounded free term stays in the common real pairing. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Dynamics.Radiation Canonical Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Spectral Scattering
open QG.Scalar.Geometry (AmpCore toEnergy_X_two x_add)
open private finite_free_label from QG.Scalar.Fields.Newton.Readings.HighFiniteSlope
open private high_phase_pair from QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry
open private amplitude_congr from QG.Scalar.Geometry.Flow.FlowSelection
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private pairAmp_im_real_smul from QG.Scalar.Fields.Newton.Readings.NewtonJetLine
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

private theorem signed_pair_core (c : Constants) (z x : Amp) :
    (pairAmp (newtonSignedLabel c z) (toAmp c x)).im = -(pairAmp z x).re := by
  have he : pairAmp z (toEnergy c (toAmp c x)) = pairAmp z x := by
    rw [← pair_conj, ← pair_conj x z, pair_congr_left (toEnergy_toAmp c x)]
  linarith only [newton_signed_label_pair c z (toAmp c x), congrArg Complex.re he]

variable {c : Constants} {F : E → ℝ} {y : Amp} {a : Amp → ℝ}
    {Q : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    {I : Set ℝ} {s r : ℝ} {R : ℝ → ValidAmp → Amp}

private theorem signed_diagonal (hF : NewtonKernelPair F) (hSmooth : ContDiff ℝ ∞ (newtonGradient F))
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f), F (trialStrongPoint hf) = a f)
    (hy : X 2 y) (hf : Amplitude (toAmp c y))
    (hSecond : HighSecond c (toAmp c y) a Q)
    (hHess : BroadHessianAt c (fun v => r • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val)
      + R s v) (highFreeEnergy c + Q))
    {x : Amp} (hx : AmpCore c x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c x))) :
    (pairAmp (newtonSignedLabel c (highPhaseSymmetrizer F (newtonPoint y) x)) (toAmp c x)).im =
      (pairAmp (r • newtonSignedLabel c x + R s ⟨toAmp c x,hx.2⟩) (toAmp c x)).im := by
  let v : ValidAmp := ⟨toAmp c x,hx.2⟩
  let S := highPhaseSymmetrizer F (newtonPoint y)
  obtain ⟨_,g,hg,hDeriv⟩ := hSecond _ hx.2 hw
  have hRound := toEnergy_toAmp c x
  have hx' : X 2 (toEnergy c (toAmp c x)) := x_of_ae (hx.1 2) hRound.symm
  have hPoint : newtonPoint (toEnergy c (toAmp c x)) = newtonPoint x := by
    rw [newton_point_eq hx', newton_point_eq (hx.1 2)]
    exact Subtype.ext (SmallBranch.coordinates_congr hx' (hx.1 2) hRound)
  have he := hDeriv.unique (high_second_phase c hF hSmooth hVal hy hf hx.2 hx')
  rw [hPoint] at he
  have hS : X 2 (S x) := high_phase_lift_X _ _
  have hLift : newtonPoint (S x) = newtonPoint x +
      fderiv ℝ (newtonGradient F) (newtonPoint y) (newtonPoint x) :=
    high_phase_lift_point _ _
  have hP := high_phase_pair hS (hx.1 2)
  rw [hLift, map_add, add_apply, high_phase_pair (hx.1 2) (hx.1 2)] at hP
  have hFree := HighFreeHessian.high_free_hessian c v hw
  have hScalar := high_hessian_scalar hx.2 hw (BroadHessian.add hx.2 hFree hg) (hHess v hw)
  dsimp only [v] at hScalar
  rw [finite_free_label] at hScalar
  have hg' : Amplitude g := hg.choose_spec.1.amplitude
  have hX := amplitude_smul Complex.I (toEnergy_X_two c (hx.1 2)).1
  rw [pair_add_right (show Amplitude (newtonSignedLabel c x) from hX) hg' hx.2, Complex.add_im,
    ← pair_conj (newtonSignedLabel c x), Complex.conj_im, signed_pair_core] at hScalar
  rw [signed_pair_core, ← pair_conj (toAmp c x), Complex.conj_im, ← hScalar]
  change -(pairAmp (S x) x).re = _
  linarith only [he,hP]

/-- The energy symmetrizer, lifted from the physical bank, is the
same linearized Hamiltonian as the Weyl tangent on the amplitude core. -/
theorem high_second_polarization (hF : NewtonKernelPair F)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient F))
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f), F (trialStrongPoint hf) = a f)
    (hy : X 2 y) (hf : Amplitude (toAmp c y))
    (hSecond : HighSecond c (toAmp c y) a Q)
    (hs : s ∈ I) (hR : BroadDifferential I R)
    (hHess : BroadHessianAt c (fun v => r • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val)
      + R s v) (highFreeEnergy c + Q)) :
    let S := highPhaseSymmetrizer F (newtonPoint y)
    (∀ x, SmoothEnergy x → SmoothEnergy (S x)) →
    (∀ x z, SmoothEnergy x → SmoothEnergy z → (pairAmp (S x) z).re = (pairAmp x (S z)).re) →
    ∀ x, ∀ hx : AmpCore c x, newtonSignedLabel c (S x) =ᵐ[volume]
      r • newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩ := by
  intro S hS hSym
  refine high_second_core hs hR c r hS hSym ?_
  let D (x : Amp) (hx : AmpCore c x) := r • newtonSignedLabel c x + R s ⟨toAmp c x,hx.2⟩
  let P (x : Amp) (hx : AmpCore c x) (z : Amp) :=
    (pairAmp (newtonSignedLabel c (S x)) (toAmp c z)).im - (pairAmp (D x hx) (toAmp c z)).im
  have hValid (x : Amp) (hx : AmpCore c x) : Amplitude (R s ⟨toAmp c x,hx.2⟩) :=
    (hR.curve (fun _ => ⟨toAmp c x,hx.2⟩) continuousOn_const).valid s hs
  have hLabel {x : Amp} (hx : SmoothEnergy x) : Amplitude (newtonSignedLabel c x) :=
    amplitude_smul Complex.I (toEnergy_X_two c (hx 2)).1
  have hD (x : Amp) (hx : AmpCore c x) : Amplitude (D x hx) :=
    amplitude_add (line_valid (hLabel hx.1) r) (hValid x hx)
  have hSwap (x z : Amp) (hx : AmpCore c x) (hz : AmpCore c z) : P x hx z = P z hz x := by
    have hT := hR.symmetry s hs ⟨toAmp c x,hx.2⟩ ⟨toAmp c z,hz.2⟩
    dsimp only at hT
    dsimp only [P,D]
    rw [pair_add_left (line_valid (hLabel hx.1) r) (hValid x hx) hz.2,
      pair_add_left (line_valid (hLabel hz.1) r) (hValid z hz) hx.2,
      Complex.add_im,Complex.add_im,pairAmp_im_real_smul,pairAmp_im_real_smul,
      signed_pair_core,signed_pair_core,signed_pair_core,signed_pair_core,
      hSym x z hx.1 hz.1, ← pair_conj z x, ← pair_conj (S z) x,
      Complex.conj_re,Complex.conj_re, ← pair_conj (toAmp c z) (R s _),
      ← pair_conj (toAmp c x) (R s _),Complex.conj_im,Complex.conj_im,hT]
  have hSum (x z : Amp) : toAmp c (x + z) = toAmp c x + toAmp c z := by
    funext k
    exact smul_add _ _ _
  have hAdd (x z w : Amp) (hx : AmpCore c x) (hz : AmpCore c z) (hw : AmpCore c w) :
      P x hx (z + w) = P x hx z + P x hx w := by
    dsimp only [P]
    rw [hSum, pair_add_right hz.2 hw.2 (hLabel (hS x hx.1)),
      pair_add_right hz.2 hw.2 (hD x hx),Complex.add_im,Complex.add_im]
    ring
  have hZero (x : Amp) (hx : AmpCore c x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c x))) :
      P x hx x = 0 :=
    sub_eq_zero.mpr (signed_diagonal hF hSmooth hVal hy hf hSecond hHess hx hw)
  intro x hx hw
  refine newton_label_separation c.quantum (hLabel (hS x hx.1)) (hD x hx) ?_
  intro l
  let v := amplitude c.hbar l
  let z := toEnergy c v
  have hv : Amplitude v := amplitude_valid c.quantum l
  have hv' (m : ℕ) : Amplitude (weightAmp (labelWeight m) v) := weighted_amplitude_valid m c.quantum l
  have hRep : toAmp c z =ᵐ[volume] v := toAmp_toEnergy c v
  have hz : AmpCore c z :=
    ⟨fun m => (newton_energy_label c m hv (hv' (m+1))).1, (amplitude_congr hRep).mpr hv⟩
  have hzW (m : ℕ) : Amplitude (weightAmp (labelWeight m) (toAmp c z)) :=
    (amplitude_congr (hRep.mono fun k hk => by simp only [weightAmp,hk])).mpr (hv' m)
  have hxz : AmpCore c (x + z) := ⟨fun m => x_add (hx.1 m) (hz.1 m),
    hSum x z ▸ amplitude_add hx.2 hz.2⟩
  have he := hZero (x + z) hxz (fun m => by
    rw [hSum,weighted_amp_add]
    exact amplitude_add (hw m) (hzW m))
  rw [hAdd _ _ _ hxz hx hz, hSwap _ _ hxz hx, hSwap _ _ hxz hz,
    hAdd _ _ _ hx hx hz, hAdd _ _ _ hz hx hz, hZero _ hx hw, hZero _ hz hzW,
    hSwap _ _ hz hx] at he
  have hEq : (pairAmp (newtonSignedLabel c (S x)) (toAmp c z)).im =
      (pairAmp (D x hx) (toAmp c z)).im := sub_eq_zero.mp (show P x hx z = 0 by linarith only [he])
  have hRight (b : Amp) : pairAmp b (toAmp c z) = pairAmp b v := by
    rw [← pair_conj, ← pair_conj v b, pair_congr_left hRep]
  rw [hRight,hRight] at hEq
  exact hEq

end QG.Scalar.Fields
