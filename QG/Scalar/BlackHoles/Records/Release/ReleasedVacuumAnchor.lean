import QG.Scalar.BlackHoles.Records.Release.ReleasedVacuumFlight
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftFrozen

/-! Recover the installed horizontal anchor in the physical spectator coordinates. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition InnerProductSpace
open QG.Canonical.ReleasedColumn
open QG.Scalar.Barriers.ApertureCoherentLift
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open private physicalTensor_total from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftFrozen
open private withLeft from QG.Canonical.BlackHoles.TravelSplit
open private id_total from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncident

variable {H P K : Hilbert} {arms : Fin 5 → Channel K H} {spare : Channel K P}
  (B : PhysicalSplit arms spare) (Ω : H.E)

private def purifiedVacuumEmbed (hΩ : ⟪Ω, Ω⟫_ℂ = 1) : Iso P K where
  toLinearMap := (withLeft B.split (B.copies.tensor fun _ => Ω)).toLinearMap
  norm_map' z := by
    change ‖B.tensor (fun _ => Ω) z‖ = ‖z‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (B.tensor (fun _ => Ω) z),
      B.tensor_inner, norm_eq_sqrt_re_inner (𝕜 := ℂ) z]
    simp only [hΩ, Finset.prod_const_one, one_mul]

private theorem purifiedVacuum_word (hΩ : ⟪Ω, Ω⟫_ℂ = 1) :
    (List.ofFn fun i => (arms i).pull (rankOne ℂ Ω Ω)).prod =
      projector (purifiedVacuumEmbed B Ω hΩ) := by
  let C := purifiedVacuumEmbed B Ω hΩ
  apply onTotal (physicalTensor_total B)
  rintro ⟨a, z⟩
  have hAdj : C.toContinuousLinearMap.adjoint (B.tensor a z) =
      (∏ i, ⟪Ω, a i⟫_ℂ) • z := by
    apply eqByTotal (id_total P)
    intro q
    change ⟪q, C.toContinuousLinearMap.adjoint (B.tensor a z)⟫_ℂ =
      ⟪q, (∏ i, ⟪Ω, a i⟫_ℂ) • z⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    exact B.tensor_inner _ _ _ _
  change (List.ofFn fun i => (arms i).pull (rankOne ℂ Ω Ω)).prod (B.tensor a z) =
    C (C.toContinuousLinearMap.adjoint (B.tensor a z))
  rw [B.tensor_arms, hAdj, map_smul]
  apply eqByTotal (physicalTensor_total B)
  rintro ⟨b,t⟩
  change ⟪B.tensor b t, B.tensor (fun i => rankOne ℂ Ω Ω (a i)) z⟫_ℂ =
    ⟪B.tensor b t, (∏ i, ⟪Ω, a i⟫_ℂ) • B.tensor (fun _ => Ω) z⟫_ℂ
  simp only [rankOne_apply, B.tensor_inner, inner_smul_right, Finset.prod_mul_distrib]
  ring

private theorem purifiedVacuum_fixed (hΩ : ⟪Ω, Ω⟫_ℂ = 1) (v : K.E)
    (he : ev v ((List.ofFn fun i => (arms i).pull (rankOne ℂ Ω Ω)).prod) = ⟪v,v⟫_ℂ) :
    purifiedVacuumEmbed B Ω hΩ ((purifiedVacuumEmbed B Ω hΩ).toContinuousLinearMap.adjoint v) = v := by
  let C := purifiedVacuumEmbed B Ω hΩ
  let w := C (C.toContinuousLinearMap.adjoint v)
  have hvw : ⟪v,w⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [purifiedVacuum_word B Ω hΩ] at he
    exact he
  have hwv : ⟪w,v⟫_ℂ = ⟪v,v⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) hvw
    simpa only [inner_conj_symm] using h
  have hww : ⟪w,w⟫_ℂ = ⟪v,v⟫_ℂ := by
    change ⟪C (C.toContinuousLinearMap.adjoint v), C (C.toContinuousLinearMap.adjoint v)⟫_ℂ = _
    rw [C.inner_map_map]
    exact (ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap
      (C.toContinuousLinearMap.adjoint v) v).trans hvw
  change w = v
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, hww, hwv, hvw, sub_self]

variable {c : Constants} {x : Realized c}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {y y' : QG.Canonical.Aperture.Optics b l}
  {h : Harmonics} {L : QG.Canonical.BH.Labelled E l} {R e : ℝ}
  {U : FourCurrents x e (centre l)} {I : BandIdentification h L U}
  {physicalArms : Fin 5 → Channel x.H x.H} {physicalSpare : Channel x.H P}
  (split : PhysicalSplit physicalArms physicalSpare)

private theorem fockVacuum_inner (x : Realized c) : ⟪x.F.o, x.F.o⟫_ℂ = 1 := by
  rw [← x.Q.vacuum]
  exact x.D.S.normalized

private theorem flight_anchor_fixed (G : Flight h L I y R) (hArms : G.arms = physicalArms)
    (z : G.horizontal.rest.E) :
    let C := purifiedVacuumEmbed split x.F.o (fockVacuum_inner x)
    C (C.toContinuousLinearMap.adjoint (G.horizontal.anchor z)) = G.horizontal.anchor z := by
  intro C
  apply purifiedVacuum_fixed
  have he := G.outputVacuum (fun _ => rankOne ℂ x.F.o x.F.o) z z
  have hWord := congrArg (fun channel : Fin 5 → Channel x.H x.H =>
    (List.ofFn fun i => (channel i).pull (rankOne ℂ x.F.o x.F.o)).prod) hArms
  rw [ev, ← hWord, he, G.horizontal.anchor.inner_map_map]
  simp only [ev, rankOne_apply, fockVacuum_inner, one_smul, Finset.prod_const_one, one_mul]

/-- The installed anchor has an exact isometric spectator coordinate in
the supplied physical split, recovered by the vacuum embedding's adjoint. -/
def releasedFlight_anchorSpectator (G : Flight h L I y R) (hArms : G.arms = physicalArms) :
    Iso G.horizontal.rest P :=
  let C := purifiedVacuumEmbed split x.F.o (fockVacuum_inner x)
  { toLinearMap := C.toContinuousLinearMap.adjoint.toLinearMap.comp G.horizontal.anchor.toLinearMap
    norm_map' z := by
      change ‖C.toContinuousLinearMap.adjoint (G.horizontal.anchor z)‖ = ‖z‖
      rw [← C.norm_map, flight_anchor_fixed split G hArms, G.horizontal.anchor.norm_map] }

/-- In the common physical split, the anchor consists of five vacua and the
particular spectator coordinate forced by the installed anchor vector. -/
theorem releasedFlight_anchor_eq_tensor (G : Flight h L I y R) (hArms : G.arms = physicalArms)
    (z : G.horizontal.rest.E) :
    G.horizontal.anchor z =
      split.tensor (fun _ => x.F.o) (releasedFlight_anchorSpectator split G hArms z) :=
  (flight_anchor_fixed split G hArms z).symm

/-- A common physical spectator coordinate, a shared entering seed and
common output packet Weyls yield one passive transport on the full original
incident carrier. -/
theorem releasedFlight_fly_eq_of_purificationAgreement
    (G : Flight h L I y R) (G' : Flight h L I y' R)
    (hArms : G.arms = physicalArms) (hArms' : G'.arms = physicalArms)
    {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l) (hBand : G.releaseBand ⊆ G'.releaseBand)
    (identify : G.horizontal.rest.E → G'.horizontal.rest.E)
    (hSeed : ∀ z, G.horizontal.seed z = G'.horizontal.seed (identify z))
    (hSpectator : ∀ z, releasedFlight_anchorSpectator split G hArms z =
      releasedFlight_anchorSpectator split G' hArms' (identify z))
    (hWeyl : ∀ p ∈ incidentPackets l E G.releaseBand,
      outputWeyl h L y G.releaseBand G.travelBand G.arms u p =
        outputWeyl h L y' G'.releaseBand G'.travelBand G'.arms u p) :
    G.fly u = G'.fly u := by
  apply G.horizontal.unique hu
  · intro z
    rw [hSeed, G'.horizontal.fixed u hu,
      releasedFlight_anchor_eq_tensor split G' hArms',
      releasedFlight_anchor_eq_tensor split G hArms, hSpectator]
  · intro p hp v
    rw [hWeyl p hp]
    exact G'.horizontal.transport u hu p ⟨hp.1, hp.2.1, hp.2.2.trans hBand⟩ v

/-- On a registered age, a shared passive transport in the physical
purification and identical prompt waves identify the recoil using its
original scalar phase. -/
theorem releasedRow_vacuum_of_purificationAgreement {g : Wave} {r : Recoil x R l}
    (A : Row h L U y g r) (G : Flight h L A.band y' R)
    (hArms : A.flight.arms = physicalArms) (hArms' : G.arms = physicalArms)
    {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hBand : A.flight.releaseBand ⊆ G.releaseBand)
    (identify : A.flight.horizontal.rest.E → G.horizontal.rest.E)
    (hSeed : ∀ z, A.flight.horizontal.seed z = G.horizontal.seed (identify z))
    (hSpectator : ∀ z, releasedFlight_anchorSpectator split A.flight hArms z =
      releasedFlight_anchorSpectator split G hArms' (identify z))
    (hWeyl : ∀ p ∈ incidentPackets l E A.flight.releaseBand,
      outputWeyl h L y A.flight.releaseBand A.flight.travelBand A.flight.arms u p =
        outputWeyl h L y' G.releaseBand G.travelBand G.arms u p)
    (hPrompt : A.flight.promptAt u ((Real.sqrt (M l * total l * prompt l)) • g) =
      G.promptAt u ((Real.sqrt (M l * total l * prompt l)) • g)) :
    r.Φ u = A.phase u • G.applyPrompt g u x.o := by
  have hFly := releasedFlight_fly_eq_of_purificationAgreement split A.flight G hArms hArms'
    hu hBand identify hSeed hSpectator hWeyl
  exact releasedRow_vacuum_of_promptAgreement A G u (hArms.trans hArms'.symm) hPrompt
    (congrArg (fun Q : Iso A.band.carrier x.H => Q (A.band.enter (U.analyse x.o))) hFly)

/-- On the same travel, the shutter, stage and aperture step determine
the entire optical operation. -/
theorem releasedOptics_eq_of_windows (hShut : y.shut = y'.shut)
    (hStage : y.stage = y'.stage) (hStep : y.η = y'.η) : y = y' := by
  cases y
  cases y'
  cases hShut
  cases hStage
  cases hStep
  rfl

/-- If the installed and proposed optical windows coincide on the original
travel, the shared release band and physical arms give all prompt and
packet identities on the registered interval, including the opening.
The only flight comparison is then the entering seed and its
physical spectator coordinate. -/
theorem releasedRow_vacuum_of_matchingWindows {g : Wave} {r : Recoil x R l}
    (A : Row h L U y g r) (G : Flight h L A.band y' R)
    (hArms : A.flight.arms = physicalArms) (hArms' : G.arms = physicalArms)
    {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hBand : A.flight.releaseBand = G.releaseBand)
    (hShut : y.shut = y'.shut) (hStage : y.stage = y'.stage) (hStep : y.η = y'.η)
    (identify : A.flight.horizontal.rest.E → G.horizontal.rest.E)
    (hSeed : ∀ z, A.flight.horizontal.seed z = G.horizontal.seed (identify z))
    (hSpectator : ∀ z, releasedFlight_anchorSpectator split A.flight hArms z =
      releasedFlight_anchorSpectator split G hArms' (identify z)) :
    r.Φ u = A.phase u • G.applyPrompt g u x.o := by
  have hOptics := releasedOptics_eq_of_windows hShut hStage hStep
  apply releasedRow_vacuum_of_purificationAgreement split A G hArms hArms' hu
    (hBand ▸ Set.Subset.rfl) identify hSeed hSpectator
  · intro p _
    rw [hBand, A.flight.chart, G.chart, hArms, hArms']
    exact congrArg (fun optic => outputWeyl h L optic G.releaseBand
      {k | QG.Canonical.Aperture.chartBand l k} physicalArms u p) hOptics
  · rw [A.flight.promptThroughOpening u hu, G.promptThroughOpening u hu, A.flight.chart, G.chart]
    exact congrArg (fun optic => promptWaves optic {k | QG.Canonical.Aperture.chartBand l k} u
      ((Real.sqrt (M l * total l * prompt l)) • g)) hOptics

/-- Retype the entire installed row on equal optics, keeping the original
physical purification, full recoil and free modulator. -/
def releasedRow_onEqualOptics {g : Wave} {r : Recoil x R l}
    (A : Row h L U y g r) (hOptics : y = y') : Row h L U y' g r :=
  hOptics ▸ A

theorem releasedRow_onEqualOptics_data {g : Wave} {r : Recoil x R l}
    (A : Row h L U y g r) (hOptics : y = y') :
    let A' := releasedRow_onEqualOptics A hOptics
    A'.band = A.band ∧ HEq A'.flight A.flight ∧ A'.phase = A.phase ∧ A'.modulated = A.modulated := by
  subst y'
  exact ⟨rfl, HEq.rfl, rfl, rfl⟩

/-- The retyped flight has exactly the installed vacuum rank-one read at
each real age, including ages outside the registered horizontal domain. -/
theorem releasedRow_onEqualOptics_rankOne {g : Wave} {r : Recoil x R l}
    (A : Row h L U y g r) (hOptics : y = y') (u : ℝ) :
    let A' := releasedRow_onEqualOptics A hOptics
    let v := A.flight.applyPrompt g u x.o
    let v' := A'.flight.applyPrompt g u x.o
    ev v (rankOne ℂ v' v') = 1 := by
  subst y'
  let v := A.flight.applyPrompt g u x.o
  have hv : ‖v‖ = 1 := by
    have he := congrArg norm (A.vacuumColumn u)
    rw [norm_smul, A.phaseUnit u, one_mul] at he
    exact he.symm.trans (r.gauge u).1
  change ev v (rankOne ℂ v v) = 1
  rw [ev, inner_right_rankOne_apply, inner_self_eq_norm_sq_to_K, hv]
  norm_num

end QG.Scalar.Records
