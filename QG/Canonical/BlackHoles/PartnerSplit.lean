import QG.Canonical.BlackHoles.PartnerPorts
import QG.ScalarModel.BlackHoles.Emission
import QG.Boson.Vacuum

/-! Volume V · Separate the physical frequency bands before rotating the ordinary field. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Canonical.PartnerSplit

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Null.Harmonics} {F : Barrier}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ}

def partnerBand (P : PartnerPorts.Data x H F d D) : Set ℝ :=
  ⋃ l ∈ P.lines, PartnerPorts.portBand d l

def partnerMomenta (P : PartnerPorts.Data x H F d D) : Set Space3 :=
  frequency c ⁻¹' partnerBand P

def ordinaryAmp (P : PartnerPorts.Data x H F d D) (f : Amp) : Amp :=
  (partnerMomenta P)ᶜ.indicator f

def partnerAmp (P : PartnerPorts.Data x H F d D) (f : Amp) : Amp :=
  (partnerMomenta P).indicator f

theorem partnerMomenta_measurable (P : PartnerPorts.Data x H F d D) :
    MeasurableSet (partnerMomenta P) := by
  have hc : Continuous (frequency c) := continuous_const.mul continuous_norm
  apply hc.measurable
  apply Finset.measurableSet_biUnion
  intro l _
  apply MeasurableSet.preimage measurableSet_Ioo
  exact ((continuous_id.sub continuous_const).div_const _).measurable

private theorem indicator_amplitude {S : Set Space3} {f : Amp}
    (hS : MeasurableSet S) (hf : Amplitude f) : Amplitude (S.indicator f) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [show (fun k => S.indicator f k i) = S.indicator (fun k => f k i) by
      funext k
      by_cases hk : k ∈ S <;> simp [hk]]
    exact (hf.1 i).indicator hS.nullMeasurableSet
  · filter_upwards [hf.2] with k hk
    by_cases h : k ∈ S
    · simpa only [Set.indicator_of_mem h] using hk
    · simp only [Set.indicator_of_notMem h]
      simp [Screen]

theorem ordinaryAmplitude (P : PartnerPorts.Data x H F d D) {f : Amp} (hf : Amplitude f) :
    Amplitude (ordinaryAmp P f) :=
  indicator_amplitude (partnerMomenta_measurable P).compl hf

theorem partnerAmplitude (P : PartnerPorts.Data x H F d D) {f : Amp} (hf : Amplitude f) :
    Amplitude (partnerAmp P f) :=
  indicator_amplitude (partnerMomenta_measurable P) hf

/-- The physical action on one Fock space. Spatial inversion acts on every
polarization, and the second sign acts on the scalar alone. -/
def signedAction (x : Realized c) (U I : Unitary x.H x.H)
    (a : PartnerFrame.Signs) : Unitary x.H x.H :=
  let id := LinearIsometryEquiv.refl ℂ x.H.E
  (U.trans (if a.1 then I else id)).trans
    (if a.2 then x.θ.boundary.symmetry.sign else id)

structure Data (P : PartnerPorts.Data x H F d D) where
  tensorSpace : Hilbert
  tensor : Split x.H x.H tensorSpace
  split : Iso x.H tensorSpace
  exponential : ∀ f, Amplitude f →
    split (x.F.expVec f) =
      tensor.pair (x.F.expVec (ordinaryAmp P f)) (x.F.expVec (partnerAmp P f))
  packetSplit : ∀ slot j, split (P.packet slot j) = tensor.pair x.o (P.packet slot j)
  rotation : Mat3 → Unitary x.H x.H
  physical : ∀ g, spinFrame g → angularFrame x g (rotation g)
  parity : Unitary x.H x.H
  parityAction : ∀ f, Amplitude f →
    parity (x.F.expVec f) = x.F.expVec (fun k => f (-k))
  rotate : Mat3 → PartnerFrame.Signs → Unitary x.H x.H
  controlled : ∀ g, spinFrame g → ∀ a v,
    split (rotate g a v) =
      tensor.left.pull (unitaryOp (signedAction x (rotation g) parity a)) (split v)

variable {P : PartnerPorts.Data x H F d D}

def Data.full (W : Data P) (g : Mat3) (a : PartnerFrame.Signs) : Unitary x.H x.H :=
  signedAction x (W.rotation g) W.parity a

/-- Compress the ordinary operator tensored with the identity on the partner. -/
def Data.pull (W : Data P) (A : Op x.H) : Op x.H :=
  W.split.toContinuousLinearMap.adjoint.comp
    ((W.tensor.left.pull A).comp W.split.toContinuousLinearMap)

theorem Data.pull_pair (W : Data P) (A : Op x.H) {v w u u' z z' : x.H.E}
    (hv : W.split v = W.tensor.pair u z) (hw : W.split w = W.tensor.pair u' z') :
    ⟪v, W.pull A w⟫_ℂ = ⟪u, A u'⟫_ℂ * ⟪z,z'⟫_ℂ := by
  change ⟪v, W.split.toContinuousLinearMap.adjoint
    (W.tensor.left.pull A (W.split w))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪W.split v, W.tensor.left.pull A (W.split w)⟫_ℂ = _
  rw [hv, hw, W.tensor.first, W.tensor.inner]

theorem Data.rotate_pair (W : Data P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) {v u z : x.H.E} (hv : W.split v = W.tensor.pair u z) :
    W.split (W.rotate g a v) = W.tensor.pair (W.full g a u) z := by
  rw [W.controlled g hg, hv, W.tensor.first]
  rfl

theorem Data.rotate_eq_pull (W : Data P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) : unitaryOp (W.rotate g a) = W.pull (unitaryOp (W.full g a)) := by
  apply ContinuousLinearMap.ext
  intro v
  change W.rotate g a v = W.split.toContinuousLinearMap.adjoint
    (W.tensor.left.pull (unitaryOp (signedAction x (W.rotation g) W.parity a)) (W.split v))
  rw [← W.controlled g hg a v]
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (W.split.inner_map_map u _).symm

theorem Data.full_vacuum (W : Data P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) : W.full g a x.o = x.o := by
  obtain ⟨L, _, _, hL⟩ := W.physical g hg
  have ho : x.o = x.F.expVec 0 := x.Q.vacuum
  have hb : W.rotation g x.o = x.o := by
    rw [hL, ho, x.F.helicity L 0 QG.Boson.zero_amplitude]
    congr 1
    funext k i
    cases i <;> simp [transformAmp]
  have hp : W.parity x.o = x.o := by
    rw [ho, W.parityAction 0 QG.Boson.zero_amplitude]
    rfl
  have hs : x.θ.boundary.symmetry.sign x.o = x.o := by
    rw [ho, x.θ.boundary.symmetry.onSign 0 QG.Boson.zero_amplitude]
    congr 1
    funext k i
    simp [signAmp]
  obtain ⟨p, q⟩ := a
  cases p <;> cases q <;> simp [Data.full, signedAction, hb, hp, hs]

theorem Data.rotate_packet (W : Data P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (slot : ℤ) (j : D.Index) :
    W.rotate g a (P.packet slot j) = P.packet slot j := by
  apply W.split.injective
  rw [W.rotate_pair hg a (W.packetSplit slot j), W.full_vacuum hg, W.packetSplit]

end QG.Canonical.PartnerSplit
