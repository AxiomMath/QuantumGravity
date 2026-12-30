import QG.Scalar.Laboratory.Communication.Apertures.MonitorTests
import QG.Scalar.Laboratory.Communication.Controllers.RetainBank
import QG.Scalar.Laboratory.Communication.Controllers.RetainEquipment
import QG.Scalar.Laboratory.Communication.Offers.StageDesign

/-! The same aperture and packet bounds work before choosing the registered cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.Timing
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants}

namespace Registration

variable (r : Registration c)

private def apertureUnitary : Unitary (base c).H (base c).H :=
  (base c).J.symm.trans r.x.J

private theorem apertureUnitary_chart (v : (base c).H.E) :
    r.apertureUnitary ((base c).J v) = r.x.J v := by
  change r.x.J ((base c).J.symm ((base c).J v)) = r.x.J v
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem apertureFieldGraph {f : Amp} (hf : Amplitude f)
    (u y : (base c).H.E) :
    Graph ((baseField c).Φ f).operator u y ↔
      Graph (r.field.Φ f).operator (r.apertureUnitary u) (r.apertureUnitary y) := by
  obtain ⟨u, rfl⟩ := (base c).J.surjective u
  obtain ⟨y, rfl⟩ := (base c).J.surjective y
  rw [r.apertureUnitary_chart, r.apertureUnitary_chart]
  exact (Fields.field_graph (base c) (lateShear c) completedSectors whiteBasis
    rfl (baseField c) hf Recognition.freqMeas u y).symm.trans
    (Fields.field_graph r.x (lateShear c) completedSectors whiteBasis
      rfl r.field hf Recognition.freqMeas u y)

private def apertureModes {d : ℕ} (A : OscFrame (baseField c) (Fin d)) :
    OscFrame r.field (Fin d) where
  rem := A.rem
  V i := r.apertureUnitary.toLinearIsometry.comp (A.V i)
  orthogonal i j hij u v := by
    change ⟪r.apertureUnitary (A.V i u), r.apertureUnitary (A.V j v)⟫_ℂ = 0
    rw [r.apertureUnitary.inner_map_map]
    exact A.orthogonal i j hij u v
  total := by
    let U := r.apertureUnitary
    have h : (⋃ i, range (fun v => U (A.V i v))) = U '' (⋃ i, range (A.V i)) := by
      rw [image_iUnion]
      congr 1
      funext i
      exact range_comp U (A.V i)
    change Dense ((Submodule.span ℂ (⋃ i, range (fun v => U (A.V i v)))) : Set (base c).H.E)
    rw [h]
    change Dense ((Submodule.span ℂ (U.toLinearMap '' (⋃ i, range (A.V i)))) : Set (base c).H.E)
    rw [← Submodule.map_span]
    exact U.surjective.denseRange.dense_image U.continuous A.total
  q := A.q
  p := A.p
  skew := A.skew
  numbers i a v := by
    let up := Real.sqrt ((a i : ℝ) + 1) • r.apertureUnitary (A.V (changeNumber a i (a i + 1)) v)
    let down := Real.sqrt (a i : ℝ) • r.apertureUnitary (A.V (changeNumber a i (a i - 1)) v)
    change Graph (r.field.Φ (A.q i)).operator (r.apertureUnitary (A.V a v))
      ((Real.sqrt 2)⁻¹ • (up + down)) ∧
      Graph (r.field.Φ (A.p i)).operator (r.apertureUnitary (A.V a v))
        ((Complex.I / Real.sqrt 2) • (up - down))
    obtain ⟨hq, hp⟩ := A.numbers i a v
    simpa only [up, down, ← Complex.coe_smul, map_smul, map_add, map_sub] using
      And.intro ((r.apertureFieldGraph (A.skew.1 i).1 _ _).mp hq)
        ((r.apertureFieldGraph (A.skew.1 i).2 _ _).mp hp)

private theorem apertureEvent_inner {d : ℕ}
    (I : Instrument (base c).H (base c).H Unit (Readings d))
    (B : Set (Readings d)) (u v : (base c).H.E) :
    let U := r.apertureUnitary
    ⟪U u, ((Witness.reframe U U I).event () B).pull 1 (U v)⟫_ℂ =
      ⟪u, (I.event () B).pull 1 v⟫_ℂ := by
  let U := r.apertureUnitary
  change ⟪U u, (Witness.rotateEvent U U (I.event () B)).pull 1 (U v)⟫_ℂ = _
  rw [Witness.rotatedPull, Transport.pulled, Function.comp_apply, Function.comp_apply,
    Witness.unitPull, ← Witness.rotationPull]
  simpa only [U.symm_apply_apply] using
    Witness.rotationInner U.symm ((I.event () B).pull 1) (U u) (U v)

/-- The registered aperture retains its mode labels and free projection.
The same chart change carries the oscillator columns and the entire instrument. -/
def aperture {j d : ℕ} (Z : Aperture (baseField c) j d) : Aperture r.field j d where
  f := Z.f
  tag := Z.tag
  all := Z.all
  R := Z.R
  finite := Z.finite
  basis := Z.basis
  P := Z.P
  finitePlane := Z.finitePlane
  modes := r.apertureModes Z.modes
  axes := Z.axes
  POVM := Witness.reframe r.apertureUnitary r.apertureUnitary Z.POVM
  measured := by
    intro B hB a b u v
    refine (r.apertureEvent_inner Z.POVM B (Z.modes.V a u) (Z.modes.V b v)).trans ?_
    exact Z.measured B hB a b u v

private theorem apertureFailure_ev_registered {j d : ℕ} (Z : Aperture (baseField c) j d)
    (u : (base c).H.E) :
    ev (r.apertureUnitary u) (apertureFailure (x := r.x) (r.aperture Z)) =
      ev u (apertureFailure Z) := by
  obtain ⟨u, rfl⟩ := (base c).J.surjective u
  let B := {z : Readings d | Z.R ^ 2 < radiusSq z}
  let M := ((r.aperture Z).POVM.event () B).pull 1
  have hTail : ev (r.x.J u) M = ev ((base c).J u) ((Z.POVM.event () B).pull 1) :=
    (congrArg (fun v : r.x.H.E => ev v M) (r.apertureUnitary_chart u)).symm.trans
      (r.apertureEvent_inner Z.POVM B ((base c).J u) ((base c).J u))
  calc
    _ = ev (r.x.J u) (apertureFailure (x := r.x) (r.aperture Z)) :=
      congrArg (fun v : r.x.H.E => ev v (apertureFailure (x := r.x) (r.aperture Z)))
        (r.apertureUnitary_chart u)
    _ = ((‖(1 - Z.P) u‖ ^ 2 : ℝ) : ℂ) + ev (r.x.J u) M :=
      aperture_failure_ev (x := r.x) (r.aperture Z) u
    _ = ((‖(1 - Z.P) u‖ ^ 2 : ℝ) : ℂ) + ev ((base c).J u) ((Z.POVM.event () B).pull 1) :=
      congrArg (fun t => ((‖(1 - Z.P) u‖ ^ 2 : ℝ) : ℂ) + t) hTail
    _ = _ := (aperture_failure_ev (x := base c) Z u).symm

private theorem baseBandReader {j : ℕ} {S : Sectors (base c).H}
    {T : (base c).H.E →L[ℂ] FrameSpace (base c).H} (hT : BandReader r.x S j T) :
    BandReader (base c) S j T :=
  ⟨hT.bound, hT.coherent, fun D v => hT.selected (r.labels D) v⟩

end Registration

/-- The aperture radius, dimension bound and scale tail are chosen on the elementary chart.
Each continuation retains the packet bounds for every band reader and failure factor. -/
theorem StageDesign.uniform_packetTests {k : ℕ} (A : StageDesign (baseField c) k)
    (b : Budget k) (I : Finset (PacketTest (base c))) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j : ℕ in atTop,
      ∀ (r : Registration c) (E : Equipment r.field (physicalS j) (linkCount k)),
      ∃ (d : ℕ) (Z : Aperture r.field j d),
        Z.R = radius ∧ d ≤ bound ∧ pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧
        Canonical.Timing.approximates Z E.modes
          (ScaledBank.bank A.E.B (PresetScale.unit_fock (r.equipment A.E)) E.hS (r.bank A.K.bank)) τ ∧
        ∀ {T : r.x.H.E →L[ℂ] FrameSpace r.x.H}, BandReader r.x A.E.B j T →
        ∀ (H : Hilbert) (V : r.x.H.E →L[ℂ] H.E),
          (∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ)) →
          ∀ i ∈ I, ‖V (r.x.J (insertPacket T (modulatedEnvelopes b.packet i.freq) j
            (A.E.B.scaling (physicalS j) i.v)))‖ ≤ γ := by
  obtain ⟨radius, bound, hA⟩ := A.K.eventually_packetTests (w := baseField c) b I hτ hγ
  refine ⟨radius, bound, hA.mono fun j hj r E => ?_⟩
  obtain ⟨E₀, _, _, _⟩ := Equipment.exists_at (baseField c) A.E.a A.E.B A.E.b A.E.hx E.hn E.hS
  have hq : E₀.modes.q = E.modes.q :=
    funext fun i => (E₀.axes.2.2 i).1.trans (E.axes.2.2 i).1.symm
  have hp : E₀.modes.p = E.modes.p :=
    funext fun i => (E₀.axes.2.2 i).2.trans (E.axes.2.2 i).2.symm
  obtain ⟨d, Z, hR, hd, hMesh, hApprox, hTest⟩ := hj E₀
  refine ⟨d, r.aperture Z, hR, hd, hMesh, ?_, fun {T} hT H V hV i hi => ?_⟩
  · refine ⟨fun i => ?_, hApprox.2⟩
    change normAmp (projectOn Z.f (E.modes.q i) - E.modes.q i) ≤ τ ∧
      normAmp (projectOn Z.f (E.modes.p i) - E.modes.p i) ≤ τ
    simpa only [hq, hp] using hApprox.1 i
  · let V₀ := V.comp r.apertureUnitary.toLinearIsometry.toContinuousLinearMap
    have hV₀ (u : (base c).H.E) : ev u (apertureFailure Z) = ((‖V₀ u‖ ^ 2 : ℝ) : ℂ) :=
      (r.apertureFailure_ev_registered Z u).symm.trans (hV (r.apertureUnitary u))
    let u := insertPacket (x := base c) T (modulatedEnvelopes b.packet i.freq) j
      (A.E.B.scaling (physicalS j) i.v)
    have h : ‖V (r.apertureUnitary ((base c).J u))‖ ≤ γ :=
      hTest (r.baseBandReader hT) H V₀ hV₀ i hi
    rw [r.apertureUnitary_chart] at h
    exact h

end QG.Scalar.Measurements.Laboratory
