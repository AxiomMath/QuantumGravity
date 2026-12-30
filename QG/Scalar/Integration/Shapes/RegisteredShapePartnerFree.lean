import QG.Scalar.Integration.Shapes.RegisteredShapePartnerSplit
import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy

/-! Coherent partner amplitudes and radial evolution on the stationary opening. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding QG.Scalar.Microscopic QG.Boson

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Canonical.BH.IdleLaw (Opening)
open private rotMatrix from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private sign_mask rotation_mask from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions
open private free_expVec from QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
open private gridAmplitude_valid from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} (P : OriginalWalk x H F s)

private def radialPhase (m : ℝ → ℂ) (f : Amp) : Amp := fun k => m ‖k‖ • f k

private theorem sign_radialPhase (m : ℝ → ℂ) (f : Amp) :
    signAmp (radialPhase m f) = radialPhase m (signAmp f) := by
  funext k i
  by_cases hi : i = sc <;> simp [signAmp, radialPhase, hi]

private theorem rotation_radialPhase (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (m : ℝ → ℂ) (f : Amp) :
    transformAmp L (radialPhase m f) = radialPhase m (transformAmp L f) := by
  have hr (k : Space3) : ‖(L.L.symm (nullVec k)).2‖ = ‖k‖ := by
    rw [vacancyLorentzRotation_inverse_apply L hL]
    exact (vacancyLorentzRotation L hL).val.symm.norm_map k
  have hsum (a : Axis → Axis → ℂ) (z : ℂ) (b : Axis → Axis → ℂ) :
      (∑ i, ∑ j, a i j * (z * b i j)) = z * (∑ i, ∑ j, a i j * b i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  funext k i
  rcases i with ⟨i,j⟩ | ⟨⟩ <;>
    simp only [transformAmp, radialPhase, Pi.smul_apply, smul_eq_mul, hr, hsum] <;>
    ring

private def partnerAmplitude (T : Amp → Amp) (f : Amp) : Amp :=
  PartnerSplit.ordinaryAmp P.ports f + PartnerSplit.partnerAmp P.ports (T f)

private theorem partnerAmplitude_valid {T : Amp → Amp} {f : Amp}
    (hf : Amplitude f) (hT : Amplitude (T f)) : Amplitude (partnerAmplitude P T f) :=
  amplitude_add (PartnerSplit.ordinaryAmplitude P.ports hf) (PartnerSplit.partnerAmplitude P.ports hT)

private theorem partnerAmplitude_off {T : Amp → Amp} (f : Amp) (k : Space3)
    (hk : frequency c k ∉ PartnerSplit.partnerBand P.ports) :
    partnerAmplitude P T f k = f k := by
  simp [partnerAmplitude, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp,
    PartnerSplit.partnerMomenta, hk]

private theorem partnerAmplitude_radial {T : Amp → Amp}
    (hRadial : ∀ m : ℝ → ℂ, ∀ f, T (radialPhase m f) = radialPhase m (T f))
    (m : ℝ → ℂ) (f : Amp) :
    partnerAmplitude P T (radialPhase m f) = radialPhase m (partnerAmplitude P T f) := by
  unfold partnerAmplitude
  rw [hRadial]
  funext k
  by_cases hk : k ∈ PartnerSplit.partnerMomenta P.ports <;>
    simp [PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk, radialPhase]

private theorem partnerMask_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (f : Amp) :
    transformAmp L (PartnerSplit.partnerAmp P.ports f) =
      PartnerSplit.partnerAmp P.ports (transformAmp L f) :=
  rotation_mask L hL _ (fun k => by simp [PartnerSplit.partnerMomenta, frequency]) f

private theorem partner_coherent_of {U V : Unitary x.H x.H} {T : Amp → Amp}
    (hV : ∀ v, P.axes.split (V v) = P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (hU : ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (T f))
    (hMask : ∀ f, T (PartnerSplit.partnerAmp P.ports f) = PartnerSplit.partnerAmp P.ports (T f))
    {f : Amp} (hf : Amplitude f) (hTf : Amplitude (T f)) :
    V (x.F.expVec f) = x.F.expVec (partnerAmplitude P T f) := by
  let g := partnerAmplitude P T f
  have hOrdinary : PartnerSplit.ordinaryAmp P.ports g = PartnerSplit.ordinaryAmp P.ports f := by
    funext k
    by_cases hk : k ∈ PartnerSplit.partnerMomenta P.ports <;>
      simp [g, partnerAmplitude, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk]
  have hPartner : PartnerSplit.partnerAmp P.ports g = PartnerSplit.partnerAmp P.ports (T f) := by
    funext k
    by_cases hk : k ∈ PartnerSplit.partnerMomenta P.ports <;>
      simp [g, partnerAmplitude, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk]
  apply P.axes.split.injective
  change P.axes.split (V (x.F.expVec f)) = P.axes.split (x.F.expVec g)
  rw [hV, P.axes.exponential f hf, P.axes.exponential g (partnerAmplitude_valid P hf hTf),
    P.axes.tensor.second, hOrdinary, hPartner]
  change P.axes.tensor.pair (x.F.expVec (PartnerSplit.ordinaryAmp P.ports f))
    (U (x.F.expVec (PartnerSplit.partnerAmp P.ports f))) = _
  rw [hU _ (PartnerSplit.partnerAmplitude P.ports hf), hMask]

private theorem sign_on_coherent {f : Amp} (hf : Amplitude f) :
    partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign (x.F.expVec f) =
      x.F.expVec (partnerAmplitude P signAmp f) :=
  partner_coherent_of P (partnerOnly_sign_split P) x.θ.boundary.symmetry.onSign
    (sign_mask _) hf (sign_valid hf)

private theorem rotation_on_coherent (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) {f : Amp}
    (hf : Amplitude f) :
    partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L) (x.F.expVec f) =
      x.F.expVec (partnerAmplitude P (transformAmp L) f) :=
  partner_coherent_of P (partnerOnly_rotation_split P L hL) (x.F.helicity L)
    (partnerMask_rotation P L hL) hf (transform_valid L hf)

private theorem commute_radial_of (V : Unitary x.H x.H) (A : Op x.H) (m : ℝ → ℂ)
    {T : Amp → Amp} (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hRadial : ∀ m : ℝ → ℂ, ∀ f, T (radialPhase m f) = radialPhase m (T f))
    (hV : ∀ f, Amplitude f → V (x.F.expVec f) = x.F.expVec (partnerAmplitude P T f))
    (hA : ∀ f, Amplitude f → A (x.F.expVec f) = x.F.expVec (radialPhase m f))
    (hm : ∀ f, Amplitude f → Amplitude (radialPhase m f)) : Function.Commute V A := by
  have he : (unitaryOp V).comp A = A.comp (unitaryOp V) := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change V (A (x.F.expVec f)) = A (V (x.F.expVec f))
    rw [hA f hf, hV _ (hm f hf), hV f hf, hA _ (partnerAmplitude_valid P hf (hT f hf)),
      partnerAmplitude_radial P hRadial]
  intro v
  exact DFunLike.congr_fun he v

private theorem commute_step_of (V : Unitary x.H x.H) {T : Amp → Amp}
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hRadial : ∀ m : ℝ → ℂ, ∀ f, T (radialPhase m f) = radialPhase m (T f))
    (hV : ∀ f, Amplitude f → V (x.F.expVec f) = x.F.expVec (partnerAmplitude P T f)) :
    Function.Commute V P.walk.S :=
  commute_radial_of P V (unitaryOp P.walk.S)
    (fun r => cis (-period P.d * (c.length * r - IdleLaw.center s (c.length * r))))
    hT hRadial hV P.walk.step (fun _ hf => visitFreeAmplitude_valid P.d hf)

private theorem commute_free_of (V : Unitary x.H x.H) {T : Amp → Amp}
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hRadial : ∀ m : ℝ → ℂ, ∀ f, T (radialPhase m f) = radialPhase m (T f))
    (hV : ∀ f, Amplitude f → V (x.F.expVec f) = x.F.expVec (partnerAmplitude P T f)) (t : ℝ) :
    Function.Commute V (x.F.free t) :=
  commute_radial_of P V (x.F.free t) (fun r => Complex.exp (-Complex.I * (t * r : ℝ)))
    hT hRadial hV (fun _ hf => free_expVec t hf) (fun _ hf => freeFlight_valid t hf)

/-- The scalar partner action commutes with the actual stationary walk step. -/
theorem partnerOnly_sign_step :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) P.walk.S :=
  commute_step_of P _ (fun _ => sign_valid) sign_radialPhase (fun _ => sign_on_coherent P)

/-- The rest-rotation partner action commutes with the actual stationary walk step. -/
theorem partnerOnly_rotation_step (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)) P.walk.S :=
  commute_step_of P _ (fun _ => transform_valid L) (rotation_radialPhase L hL)
    (fun _ => rotation_on_coherent P L hL)

/-- The scalar partner action commutes with physical free flight at every time. -/
theorem partnerOnly_sign_free (t : ℝ) :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) (x.F.free t) :=
  commute_free_of P _ (fun _ => sign_valid) sign_radialPhase (fun _ => sign_on_coherent P) t

/-- The rest-rotation partner action commutes with physical free flight at every time. -/
theorem partnerOnly_rotation_free (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (t : ℝ) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)) (x.F.free t) :=
  commute_free_of P _ (fun _ => transform_valid L) (rotation_radialPhase L hL)
    (fun _ => rotation_on_coherent P L hL) t

private theorem coherent_grid_of (V : Unitary x.H x.H) {T : Amp → Amp}
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hRadial : ∀ m : ℝ → ℂ, ∀ f, T (radialPhase m f) = radialPhase m (T f))
    (hV : ∀ f, Amplitude f → V (x.F.expVec f) = x.F.expVec (partnerAmplitude P T f))
    (f : Amp) (hf : Amplitude f) :
    ∃ g, Amplitude g ∧ V (x.F.expVec f) = x.F.expVec g ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • g k)) ∧
      (∀ k, frequency c k ∉ PartnerSplit.partnerBand P.ports → g k = f k) := by
  refine ⟨partnerAmplitude P T f, partnerAmplitude_valid P hf (hT f hf), hV f hf, ?_,
    partnerAmplitude_off P f⟩
  intro t
  let m (r : ℝ) := forward 1 t (IdleLaw.center s (c.length * r))
  change V (x.F.expVec (radialPhase m f)) = x.F.expVec (radialPhase m (partnerAmplitude P T f))
  have hPhase : Amplitude (radialPhase m f) := gridAmplitude_valid (c := c) (s := s) t hf
  rw [hV (radialPhase m f) hPhase, partnerAmplitude_radial P hRadial]

/-- The coherent scalar partner action preserves the grid phase and fixes
the amplitude pointwise outside the reserved partner frequencies. -/
theorem partnerOnly_sign_coherent (f : Amp) (hf : Amplitude f) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    ∃ g, Amplitude g ∧ V (x.F.expVec f) = x.F.expVec g ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • g k)) ∧
      (∀ k, frequency c k ∉ PartnerSplit.partnerBand P.ports → g k = f k) :=
  coherent_grid_of P _ (fun _ => sign_valid) sign_radialPhase (fun _ => sign_on_coherent P) f hf

/-- The coherent rest-rotation partner action preserves the grid phase and
fixes the amplitude pointwise outside the reserved partner frequencies. -/
theorem partnerOnly_rotation_coherent (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (f : Amp) (hf : Amplitude f) :
    let V := partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)
    ∃ g, Amplitude g ∧ V (x.F.expVec f) = x.F.expVec g ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • g k)) ∧
      (∀ k, frequency c k ∉ PartnerSplit.partnerBand P.ports → g k = f k) :=
  coherent_grid_of P _ (fun _ => transform_valid L) (rotation_radialPhase L hL)
    (fun _ => rotation_on_coherent P L hL) f hf

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {factors : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w factors J F} {s : IdleLaw.Setting} (P : Opening B s)

/-- The scalar partner action commutes with the actual stationary walk step. -/
theorem partnerOnly_sign_step :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) P.walk.S :=
  OriginalWalk.partnerOnly_sign_step (OriginalWalk.ofOpening P)

/-- The rest-rotation partner action commutes with the actual stationary walk step. -/
theorem partnerOnly_rotation_step (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)) P.walk.S :=
  OriginalWalk.partnerOnly_rotation_step (OriginalWalk.ofOpening P) L hL

/-- The scalar partner action commutes with physical free flight at every time. -/
theorem partnerOnly_sign_free (t : ℝ) :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) (x.F.free t) :=
  OriginalWalk.partnerOnly_sign_free (OriginalWalk.ofOpening P) t

/-- The rest-rotation partner action commutes with physical free flight at every time. -/
theorem partnerOnly_rotation_free (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (t : ℝ) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)) (x.F.free t) :=
  OriginalWalk.partnerOnly_rotation_free (OriginalWalk.ofOpening P) L hL t

/-- The coherent scalar partner action preserves the grid phase and fixes
the amplitude pointwise outside the reserved partner frequencies. -/
theorem partnerOnly_sign_coherent (f : Amp) (hf : Amplitude f) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    ∃ g, Amplitude g ∧ V (x.F.expVec f) = x.F.expVec g ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • g k)) ∧
      (∀ k, frequency c k ∉ PartnerSplit.partnerBand P.ports → g k = f k) :=
  OriginalWalk.partnerOnly_sign_coherent (OriginalWalk.ofOpening P) f hf

/-- The coherent rest-rotation partner action preserves the grid phase and
fixes the amplitude pointwise outside the reserved partner frequencies. -/
theorem partnerOnly_rotation_coherent (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (f : Amp) (hf : Amplitude f) :
    let V := partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)
    ∃ g, Amplitude g ∧ V (x.F.expVec f) = x.F.expVec g ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • g k)) ∧
      (∀ k, frequency c k ∉ PartnerSplit.partnerBand P.ports → g k = f k) :=
  OriginalWalk.partnerOnly_rotation_coherent (OriginalWalk.ofOpening P) L hL f hf

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
