import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftCanonicalFlight

/-! The converted prompt column is isometric on the same arms, including at freeze. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private splitFamily_total id_total from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncident

variable {H P K : Hilbert} {arms : Fin 5 → Channel K H} {spare : Channel K P}

private theorem physicalTensor_total (B : PhysicalSplit arms spare) :
    Total (fun p : (Fin 5 → H.E) × P.E => B.tensor p.1 p.2) := by
  have hc : Total (B.copies.tensor : (Fin 5 → H.E) → B.optical.E) := (totalSpan _).mpr B.copies.full
  exact splitFamily_total (v := B.copies.tensor) (w := id) B.split hc (id_total P)

/-- The physical product of the five individual unitary operations is isometric. -/
def armWord (B : PhysicalSplit arms spare) (U : Fin 5 → Unitary H H) : Iso K K :=
  let op := (List.ofFn fun a => (arms a).pull (unitaryOp (U a))).prod
  { toLinearMap := op.toLinearMap
    norm_map' := op.norm_map_iff_adjoint_comp_self.mpr (by
      apply onTotal (physicalTensor_total B)
      rintro ⟨v,z⟩
      apply eqByTotal (physicalTensor_total B)
      rintro ⟨w,t⟩
      change ⟪B.tensor w t, op.adjoint (op (B.tensor v z))⟫_ℂ = ⟪B.tensor w t, B.tensor v z⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hv : op (B.tensor v z) = B.tensor (fun a => U a (v a)) z := B.tensor_arms _ _ _
      have hw : op (B.tensor w t) = B.tensor (fun a => U a (w a)) t := B.tensor_arms _ _ _
      rw [hv, hw, B.tensor_inner, B.tensor_inner]
      simp only [LinearIsometryEquiv.inner_map_map]) }

private def phaseIso {H : Hilbert} (p : ℂ) (hp : ‖p‖ = 1) : Iso H H where
  toLinearMap := p • LinearMap.id
  norm_map' v := by change ‖p • v‖ = ‖v‖; rw [norm_smul, hp, one_mul]

variable {c : Constants} {x : Realized c} {P₀ : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s} {y : QG.Canonical.Aperture.Optics b l}
  {H₀ : Harmonics} {L : QG.Canonical.BH.Labelled E l} {R : ℝ}
  {arms₀ : Fin 5 → Channel x.H x.H} {spare₀ : Channel x.H P₀}
  (B : PhysicalSplit arms₀ spare₀)

/-- The literal prompt displacements act after the advancing release isometry. -/
def convertedPrompt {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H₀ L U}
    (G : Flight H₀ L I y R) (_hArms : G.arms = arms₀) (g : Wave) (u : ℝ) : Iso U.ports x.H :=
  let p := (Real.sqrt (M l*total l*prompt l)) • g
  let displace a := x.F.D (armMode (c := c) H₀ monopole l (G.promptAt u p) a)
  ((armWord B displace).comp (G.fly u)).comp I.enter.toLinearIsometry

theorem convertedPrompt_apply {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H₀ L U}
    (G : Flight H₀ L I y R) (hArms : G.arms = arms₀) (g : Wave) (u : ℝ) (v : U.ports.E) :
    convertedPrompt B G hArms g u v = G.applyConverted g u v := by
  let p := (Real.sqrt (M l*total l*prompt l)) • g
  let W (a : Fin 5) := unitaryOp (x.F.D (armMode (c := c) H₀ monopole l (G.promptAt u p) a))
  let z := G.fly u (I.enter v)
  exact congrArg (fun A : Fin 5 → Channel x.H x.H => (List.ofFn fun a => (A a).pull (W a)).prod z) hArms.symm

variable {e : ℝ} {input : ∀ X, FourCurrents x e X} (incident : QG.Canonical.SpatialInput.Incident input)
  {g : Wave} {r : Recoil x R l}

/-- The exact opening column transported to the fixed incident carrier,
with the phase of the row included before any free modulation. -/
def openingColumn (A : Row H₀ L (input (centre l)) y g r) (hArms : A.flight.arms = arms₀) :
    Iso incident.H x.H :=
  let age := IdleLaw.opens (IdleLaw.key l)
  ((phaseIso (A.phase age) (A.phaseUnit age)).comp (convertedPrompt B A.flight hArms g age)).comp
    (incident.identify (centre l)).symm.toLinearIsometry

theorem openingColumn_identify (A : Row H₀ L (input (centre l)) y g r) (hArms : A.flight.arms = arms₀)
    (v : (input (centre l)).ports.E) :
    openingColumn B incident A hArms (incident.identify (centre l) v) =
      A.phase (IdleLaw.opens (IdleLaw.key l)) • A.flight.applyConverted g (IdleLaw.opens (IdleLaw.key l)) v := by
  let age := IdleLaw.opens (IdleLaw.key l)
  let Id := incident.identify (centre l)
  change A.phase age • convertedPrompt B A.flight hArms g age (Id.symm (Id v)) = _
  rw [Id.symm_apply_apply, convertedPrompt_apply]

theorem openingColumn_vacuum (A : Row H₀ L (input (centre l)) y g r) (hArms : A.flight.arms = arms₀) :
    openingColumn B incident A hArms incident.vacuum = r.Φ (IdleLaw.opens (IdleLaw.key l)) := by
  let age := IdleLaw.opens (IdleLaw.key l)
  have hv := openingColumn_identify B incident A hArms ((input (centre l)).analyse x.o)
  rw [incident.keepsVacuum] at hv
  exact hv.trans (A.vacuumColumn age).symm

/-- Pointwise opening columns descend to a common frozen operator exactly
when they agree on fibres of the prescribed old label map. -/
theorem exists_frozen_iff {α : Type*} (label : α → QG.Canonical.SpatialInput.OldLabel)
    (opening : α → Iso incident.H x.H) :
    (∃ frozen : QG.Canonical.SpatialInput.OldLabel → Iso incident.H x.H,
      ∀ a, opening a = frozen (label a)) ↔
    ∀ a b, label a = label b → opening a = opening b := by
  constructor
  · rintro ⟨frozen, hf⟩ a b hab
    exact (hf a).trans ((congrArg frozen hab).trans (hf b).symm)
  · intro h
    let frozen (p : QG.Canonical.SpatialInput.OldLabel) :=
      if hb : ∃ a, label a = p then opening hb.choose else incident.field.toLinearIsometry
    refine ⟨frozen, fun a => ?_⟩
    have he : ∃ b, label b = label a := ⟨a,rfl⟩
    have hf : frozen (label a) = opening he.choose := by
      unfold frozen
      rw [dite_eq_left he]
    exact (h a he.choose he.choose_spec.symm).trans hf.symm

end QG.Scalar.Barriers.ApertureCoherentLift
