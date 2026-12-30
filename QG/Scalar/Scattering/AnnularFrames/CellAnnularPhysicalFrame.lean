import QG.Scalar.Scattering.AnnularFrames.CellAnnularFrameSourceData
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRadialCoefficient
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! The active projection and exchange constructed from the physical
annular injection on the original source geometry. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Recognition

open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private adjoint_commute_of_projection from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private adjoint_intertwines_of_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
    (F : FrameSourceData x M X) (ϑ : Cutoff)

local notation "J" => Injection.map (F.physicalSourceInjection ϑ)

/-- The new active projection uses the physical injection and the given
source projection on the original Hilbert space. -/
def physicalActiveProjection : Op x.H :=
  J * F.Qa * (J).adjoint

private theorem source_number_zero (n : ℕ) (hn : n < 4) : numberAt x n * F.Qa = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hs := (F.source_hasSum_cells v).mapL (numberAt x n)
  have hrow (j : ℕ) : numberAt x n (F.Qa (cellProjection x M j v)) = 0 := by
    let P := cellProjection x M j
    let B := countCut x M j
    have hB : B (F.Qa (P v)) = F.Qa (P v) := by
      have h := F.sourceCount j
      change B * (P * F.Qa) = P * F.Qa at h
      rw [← (F.sourceCells j).eq] at h
      exact DFunLike.congr_fun h v
    have hNB : numberAt x n * B = 0 := by
      change x.F.number.P {(n : ℝ)} * x.F.number.P (Set.Icc 4 ((1 + M.edge (j+1)) ^ 12)) = 0
      have hdis : ({(n : ℝ)} : Set ℝ) ∩ Set.Icc 4 ((1 + M.edge (j+1)) ^ 12) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨ht, hb⟩
        rw [Set.mem_singleton_iff.mp ht] at hb
        exact (not_le_of_gt (by exact_mod_cast hn : (n : ℝ) < 4)) hb.1
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Icc, hdis, jointEvent_empty x.F.number]
    exact (congrArg (numberAt x n) hB.symm).trans (DFunLike.congr_fun hNB (F.Qa (P v)))
  change numberAt x n (F.Qa v) = 0
  exact hs.unique (hasSum_zero.congr_fun hrow)

private theorem source_mul_number_zero (n : ℕ) (hn : n < 4) :
    F.Qa * numberAt x n = 0 := by
  have h := congrArg star (source_number_zero F n hn)
  have hN : IsSelfAdjoint (numberAt x n) := x.F.number.symm _ (measurableSet_singleton _)
  simpa only [star_mul, F.sourceProjection.1.star_eq, hN.star_eq, star_zero] using h

private theorem source_pair_orthogonal : F.Qa * F.pair.Pb = 0 := by
  calc
    _ = F.Qa * (numberAt x 2 * F.pair.Pb) := congrArg (F.Qa * ·) F.pair.pairCount.symm
    _ = 0 := by rw [← mul_assoc, source_mul_number_zero F 2 (by decide), zero_mul]

private theorem source_orthogonal_physical : F.Qa * J = 0 := by
  have hQN := source_mul_number_zero F 3 (by decide)
  calc
    _ = F.Qa * (numberAt x 3 * J) := congrArg (F.Qa * ·) (F.physicalSourceInjection ϑ).three.symm
    _ = _ := by rw [← mul_assoc, hQN, zero_mul]

private theorem physical_metric_source : (J).adjoint * J * F.Qa = F.Qa := by
  rw [(F.physicalSourceInjection ϑ).metric, mul_assoc, F.sourceHigh, F.sourceMass]

/-- The active projection is the orthogonal range projection of the new
partial isometry on the original source. -/
theorem physicalActiveProjection_projection : IsProjection (physicalActiveProjection F ϑ) := by
  have hQ : star F.Qa = F.Qa := F.sourceProjection.1.star_eq
  let P := physicalActiveProjection F ϑ
  have hp : IsSelfAdjoint P := by
    change star (J * F.Qa * (J).adjoint) = J * F.Qa * (J).adjoint
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul, hQ, star_star, mul_assoc]
  have hP : P * P = P := by
    change (J * F.Qa * (J).adjoint) * (J * F.Qa * (J).adjoint) = J * F.Qa * (J).adjoint
    calc
      _ = J * (F.Qa * ((J).adjoint * J * F.Qa)) * (J).adjoint := by noncomm_ring
      _ = _ := by rw [physical_metric_source F ϑ, F.sourceProjection.2]
  exact ⟨hp, hP⟩

/-- The new active range is in the exact three-particle projection. -/
theorem physicalActiveProjection_count :
    numberAt x 3 * physicalActiveProjection F ϑ = physicalActiveProjection F ϑ := by
  change numberAt x 3 * (J * F.Qa * (J).adjoint) = J * F.Qa * (J).adjoint
  rw [← mul_assoc, ← mul_assoc, (F.physicalSourceInjection ϑ).three]

private theorem physicalActiveProjection_orthogonal :
    F.Qa * physicalActiveProjection F ϑ = 0 ∧ physicalActiveProjection F ϑ * F.Qa = 0 := by
  let P := physicalActiveProjection F ϑ
  have h : F.Qa * P = 0 := by
    change F.Qa * (J * F.Qa * (J).adjoint) = 0
    rw [← mul_assoc, ← mul_assoc, source_orthogonal_physical F ϑ, zero_mul, zero_mul]
  have hstar := congrArg star h
  rw [star_mul, (physicalActiveProjection_projection F ϑ).1.star_eq, F.sourceProjection.1.star_eq,
    star_zero] at hstar
  exact ⟨h, hstar⟩

private def physicalSwapOp : Op x.H :=
  J * F.Qa + (J).adjoint * physicalActiveProjection F ϑ + (1 - F.Qa - physicalActiveProjection F ϑ)

private theorem physicalSwapOp_laws :
    IsSelfAdjoint (physicalSwapOp F ϑ) ∧ physicalSwapOp F ϑ * physicalSwapOp F ϑ = 1 := by
  let P := physicalActiveProjection F ϑ
  let Q := F.Qa
  let T := J * Q
  let D := T.adjoint
  have hQ := F.sourceProjection
  have hP := physicalActiveProjection_projection F ϑ
  obtain ⟨hQP, hPQ⟩ := physicalActiveProjection_orthogonal F ϑ
  have hD : D = Q * (J).adjoint := by
    change star (J * Q) = Q * (J).adjoint
    rw [star_mul, hQ.1.star_eq]
    rfl
  have hDP : (J).adjoint * P = D := by
    rw [hD]
    change (J).adjoint * (J * Q * (J).adjoint) = Q * (J).adjoint
    rw [← mul_assoc, ← mul_assoc, physical_metric_source F ϑ]
  have hDT : D * T = Q := by
    rw [hD]
    change (Q * (J).adjoint) * (J * Q) = Q
    rw [mul_assoc, ← mul_assoc (J).adjoint, physical_metric_source F ϑ, hQ.2]
  have hTD : T * D = P := by
    rw [hD]
    change (J * Q) * (Q * (J).adjoint) = J * Q * (J).adjoint
    rw [← mul_assoc, mul_assoc J, hQ.2]
  have hTQ : T * Q = T := by
    change J * Q * Q = J * Q
    rw [mul_assoc, hQ.2]
  have hQT : Q * T = 0 := by
    change Q * (J * Q) = 0
    rw [← mul_assoc, source_orthogonal_physical F ϑ, zero_mul]
  have hTT : T * T = 0 := by
    change J * Q * T = 0
    rw [mul_assoc, hQT, mul_zero]
  have hPT : P * T = T := by rw [← hTD, mul_assoc, hDT, hTQ]
  have hTP : T * P = 0 := by rw [← hTD, ← mul_assoc, hTT, zero_mul]
  have hQstar : star Q = Q := hQ.1.star_eq
  have hPstar : star P = P := hP.1.star_eq
  have hDQ : D * Q = 0 := by
    have h := congrArg star hQT
    rw [star_mul, hQstar, star_zero] at h
    exact h
  have hQD : Q * D = D := by
    have h := congrArg star hTQ
    rw [star_mul, hQstar] at h
    exact h
  have hPD : P * D = 0 := by
    have h := congrArg star hTP
    rw [star_mul, hPstar, star_zero] at h
    exact h
  have hDP' : D * P = D := by rw [← hTD, ← mul_assoc, hDT, hQD]
  have hDD : D * D = 0 := by
    simpa only [star_mul, star_zero, ContinuousLinearMap.star_eq_adjoint] using congrArg star hTT
  let E := (1 : Op x.H) - Q - P
  have hET : E * T = 0 := by
    change (1 - Q - P) * T = 0
    rw [sub_mul, sub_mul, one_mul, hQT, sub_zero, hPT, sub_self]
  have hTE : T * E = 0 := by
    change T * (1 - Q - P) = 0
    rw [mul_sub, mul_sub, mul_one, hTQ, sub_self, hTP, sub_zero]
  have hED : E * D = 0 := by
    change (1 - Q - P) * D = 0
    rw [sub_mul, sub_mul, one_mul, hQD, sub_self, hPD, sub_zero]
  have hDE : D * E = 0 := by
    change D * (1 - Q - P) = 0
    rw [mul_sub, mul_sub, mul_one, hDQ, sub_zero, hDP', sub_self]
  have hEE : E * E = E := by
    change (1 - Q - P) * (1 - Q - P) = 1 - Q - P
    calc
      _ = 1 - Q - Q + Q * Q - P - P + Q * P + P * Q + P * P := by noncomm_ring
      _ = _ := by rw [hQ.2, hP.2, hPQ, hQP]; noncomm_ring
  have hS : physicalSwapOp F ϑ = T + D + E := by
    change T + (J).adjoint * P + E = T + D + E
    rw [hDP]
  rw [hS]
  constructor
  · change star (T + D + E) = T + D + E
    have hE : star E = E := by
      change star (1 - Q - P) = 1 - Q - P
      rw [star_sub, star_sub, star_one, hQ.1.star_eq, hP.1.star_eq]
    rw [star_add, star_add, hE, show star T = D from rfl, show star D = T from star_star T, add_comm D T]
  · calc
      _ = T * T + T * D + T * E + D * T + D * D + D * E + E * T + E * D + E * E := by
        noncomm_ring
      _ = 1 := by
        rw [hTT, hTD, hTE, hDT, hDD, hDE, hET, hED, hEE]
        change 0 + P + 0 + Q + 0 + 0 + 0 + 0 + (1 - Q - P) = 1
        abel

/-- Exchange the source with its explicit annular image and act as
the identity on their orthogonal complement. -/
def physicalSwap : Unitary x.H x.H := by
  let S := physicalSwapOp F ϑ
  obtain ⟨hS, hS₂⟩ := physicalSwapOp_laws F ϑ
  let I := S.toLinearMap.isometryOfInner (fun u v => by
    change ⟪S u, S v⟫_ℂ = ⟪u, v⟫_ℂ
    rw [← S.adjoint_inner_left, hS.adjoint_eq]
    exact congrArg (fun a => ⟪a, v⟫_ℂ) (DFunLike.congr_fun hS₂ u))
  exact LinearIsometryEquiv.ofSurjective I fun u => ⟨S u, DFunLike.congr_fun hS₂ u⟩

/-- The exchange formula uses the physical injection on both legs. -/
theorem physicalSwap_exchange :
    unitaryOp (physicalSwap F ϑ) =
      J * F.Qa + (J).adjoint * physicalActiveProjection F ϑ + (1 - F.Qa - physicalActiveProjection F ϑ) := rfl

private theorem physicalActiveProjection_commute {B : Op x.H}
    (hQ : Commute F.Qa B) (hJ : Commute J B) (hJd : Commute (J).adjoint B) :
    Commute (physicalActiveProjection F ϑ) B :=
  (hJ.mul_left hQ).mul_left hJd

private theorem physicalSwap_commute {B : Op x.H}
    (hQ : Commute F.Qa B) (hJ : Commute J B) (hJd : Commute (J).adjoint B) :
    Commute (unitaryOp (physicalSwap F ϑ)) B := by
  rw [physicalSwap_exchange F ϑ]
  have hP := physicalActiveProjection_commute F ϑ hQ hJ hJd
  exact ((hJ.mul_left hQ).add_left (hJd.mul_left hP)).add_left
    (((Commute.one_left B).sub_left hQ).sub_left hP)

private theorem physicalInjection_commutes_energy {B : Set ℝ} (hB : MeasurableSet B) :
    Commute J (x.F.energy.P B) := by
  rw [x.F.totalEnergy B hB]
  exact (F.physicalSourceInjection ϑ).charge _ (measurable_fst hB)

/-- The active projection decays along free time because the physical
injection commutes with free energy and the source projection decays. -/
theorem physicalActiveProjection_decay : decaysOnFree x (physicalActiveProjection F ϑ) := by
  intro out v
  have h (B : Set ℝ) (hB : MeasurableSet B) : Commute (J).adjoint (x.F.energy.P B) :=
    adjoint_commute_of_projection (physicalInjection_commutes_energy F ϑ hB) (x.F.energy.symm B hB)
  have hfree (t : ℝ) : Commute (J).adjoint (x.F.free t) :=
    QG.Scalar.Fields.bounded_commutes_of_events x.F.energy (J).adjoint h (forwardBB c.hbar t)
  have ht := ((J).continuous.tendsto 0).comp (F.sourceDecay out ((J).adjoint v))
  rw [map_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  change J (F.Qa (x.F.free t ((J).adjoint v))) = J (F.Qa ((J).adjoint (x.F.free t v)))
  exact congrArg (fun u => J (F.Qa u)) (DFunLike.congr_fun (hfree t).eq.symm v)

private theorem physicalActiveProjection_pair :
    physicalActiveProjection F ϑ * F.pair.Pb = 0 := by
  have hN : IsSelfAdjoint (numberAt x 3) := x.F.number.symm _ (measurableSet_singleton _)
  have hp := congrArg star (physicalActiveProjection_count F ϑ)
  rw [star_mul, (physicalActiveProjection_projection F ϑ).1.star_eq, hN.star_eq] at hp
  have h32 : numberAt x 3 * numberAt x 2 = 0 := by
    change x.F.number.P {(3 : ℝ)} * x.F.number.P {(2 : ℝ)} = 0
    have hd : ({(3 : ℝ)} : Set ℝ) ∩ {2} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by norm_num))
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hd,
      jointEvent_empty x.F.number]
  have hb : numberAt x 3 * F.pair.Pb = 0 := by rw [← F.pair.pairCount, ← mul_assoc, h32, zero_mul]
  calc
    _ = (physicalActiveProjection F ϑ * numberAt x 3) * F.pair.Pb := congrArg (· * F.pair.Pb) hp.symm
    _ = _ := by rw [mul_assoc, hb, mul_zero]

private theorem upperCut_vacuum_zero : upperCut x F.high x.F.o = 0 := by
  have hF : 0 < F.high := M.low.trans F.highAboveThreshold
  let E := highEvent (c := c) F.high
  have hE := highEvent_measurable (c := c) F.high
  have h0 : E ∩ {(0 : ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨he, hzero⟩
    obtain rfl := Set.mem_singleton_iff.mp hzero
    exact hF.not_ge (by simpa [E, highEvent] using he)
  have hv : x.F.energy.P {(0 : ℝ)} x.F.o = x.F.o :=
    projectGround _ _ (Boson.vacuum_energy x.F)
  change x.F.energy.P E x.F.o = 0
  rw [← hv]
  have h := congrArg (fun T : Op x.H => T x.F.o) (x.F.energy.inter E {(0 : ℝ)} hE (measurableSet_singleton 0))
  rw [h0, jointEvent_empty x.F.energy] at h
  exact h.symm

private theorem source_vacuum_zero : F.Qa x.F.o = 0 := by
  have hQ := congrArg star F.sourceHigh
  have hE : IsSelfAdjoint (upperCut x F.high) :=
    x.F.energy.symm _ (highEvent_measurable (c := c) F.high)
  rw [star_mul, F.sourceProjection.1.star_eq, hE.star_eq] at hQ
  have h := DFunLike.congr_fun hQ x.F.o
  change F.Qa (upperCut x F.high x.F.o) = F.Qa x.F.o at h
  rw [upperCut_vacuum_zero F, map_zero] at h
  exact h.symm

private theorem physicalActiveProjection_vacuum_zero : physicalActiveProjection F ϑ x.F.o = 0 := by
  let E := highEvent (c := c) F.high
  have hE := highEvent_measurable (c := c) F.high
  have hJ := physicalInjection_commutes_energy F ϑ hE
  have hP : upperCut x F.high * physicalActiveProjection F ϑ = physicalActiveProjection F ϑ := by
    have hh := hJ.eq.symm
    change upperCut x F.high * J = J * upperCut x F.high at hh
    change upperCut x F.high * (J * F.Qa * (J).adjoint) = J * F.Qa * (J).adjoint
    rw [← mul_assoc, ← mul_assoc, hh, mul_assoc J, F.sourceHigh]
  have hP' := congrArg star hP
  have hs : IsSelfAdjoint (upperCut x F.high) := x.F.energy.symm E hE
  rw [star_mul, (physicalActiveProjection_projection F ϑ).1.star_eq, hs.star_eq] at hP'
  have h := DFunLike.congr_fun hP' x.F.o
  change physicalActiveProjection F ϑ (upperCut x F.high x.F.o) = _ at h
  rw [upperCut_vacuum_zero F, map_zero] at h
  exact h.symm

private theorem physicalSwap_symmetric :
    x.θ.boundary.symmetry.equivariant (physicalSwap F ϑ) := by
  let m := x.θ.boundary.symmetry
  have hJu := (F.physicalSourceInjection ϑ).equivariant
  have hQu := F.sourceEquivariant
  have linearAction (U : Unitary x.H x.H)
      (hQ : Commute F.Qa (unitaryOp U)) (hJ : Commute J (unitaryOp U)) :
      Function.Commute (physicalSwap F ϑ) U := by
    have hJ' : Function.Commute J U := fun v => DFunLike.congr_fun hJ.eq v
    have hD := adjoint_intertwines_of_inner J U id U.surjective U.inner_map_map hJ'
    have hDc : Commute (J).adjoint (unitaryOp U) := ContinuousLinearMap.ext hD
    exact fun v => DFunLike.congr_fun (physicalSwap_commute F ϑ hQ hJ hDc).eq v
  refine ⟨?_, linearAction m.sign hQu.2.2.1 hJu.2.2.1, ?_, ?_, ?_⟩
  · have h := DFunLike.congr_fun (physicalSwap_exchange F ϑ) x.F.o
    change physicalSwap F ϑ x.F.o =
      J (F.Qa x.F.o) + (J).adjoint (physicalActiveProjection F ϑ x.F.o) +
        (x.F.o - F.Qa x.F.o - physicalActiveProjection F ϑ x.F.o) at h
    rwa [source_vacuum_zero F, physicalActiveProjection_vacuum_zero F ϑ,
      map_zero, map_zero, zero_add, zero_add, sub_zero, sub_zero] at h
  · let T := QG.Scalar.Binding.RowMate.mateOp m
    have hJ : Function.Commute J m.mate := hJu.2.2.2
    have hQ : Function.Commute F.Qa m.mate := hQu.2.2.2
    have hD := adjoint_intertwines_of_inner J m.mate star m.involutive.surjective m.anti hJ
    have hP (v : x.H.E) : physicalActiveProjection F ϑ (T v) = T (physicalActiveProjection F ϑ v) := by
      change J (F.Qa ((J).adjoint (m.mate v))) = m.mate (J (F.Qa ((J).adjoint v)))
      rw [hD v, hQ ((J).adjoint v), hJ (F.Qa ((J).adjoint v))]
    intro v
    change J (F.Qa (T v)) + (J).adjoint (physicalActiveProjection F ϑ (T v)) +
      (T v - F.Qa (T v) - physicalActiveProjection F ϑ (T v)) =
        T (J (F.Qa v) + (J).adjoint (physicalActiveProjection F ϑ v) +
          (v - F.Qa v - physicalActiveProjection F ϑ v))
    rw [map_add, map_add, map_sub, map_sub, hP, show F.Qa (T v) = T (F.Qa v) from hQ v,
      show J (T (F.Qa v)) = T (J (F.Qa v)) from hJ (F.Qa v),
      show (J).adjoint (T (physicalActiveProjection F ϑ v)) =
        T ((J).adjoint (physicalActiveProjection F ϑ v)) from hD (physicalActiveProjection F ϑ v)]
  · apply QG.Scalar.Binding.BindingEquivariance.spatial_character_of_events x.F (physicalSwap F ϑ)
    intro B hB v
    let P := x.F.charge.P (Prod.snd ⁻¹' B)
    have hJ : Commute J P := hJu.1 B hB
    have hQ : Commute F.Qa P := hQu.1 B hB
    have hD := adjoint_commute_of_projection hJ (x.F.charge.symm _ (measurable_snd hB))
    exact DFunLike.congr_fun (physicalSwap_commute F ϑ hQ hJ hD).eq v
  · intro A hA
    exact linearAction (x.F.boost A) (hQu.2.1 A hA) (hJu.2.1 A hA)

/-- Assemble the frame from its original source and pair geometry
once the physical image has a Cartesian fibre frame. -/
def physicalFrame (active : FibreFrame c M)
    (hactive : active.projects x (physicalActiveProjection F ϑ)) : Data x M X := by
  refine {
    massFloor := F.massFloor
    high := F.high
    massAboveThreshold := F.massAboveThreshold
    highAboveThreshold := F.highAboveThreshold
    reference := F.pair.reference
    Qa := F.Qa
    Pb := F.pair.Pb
    sourceProjection := F.sourceProjection
    pairProjection := F.pair.pairProjection
    subprojection := F.subprojection
    sourceMass := F.sourceMass
    sourceHigh := F.sourceHigh
    sourceCount := F.sourceCount
    sourceEquivariant := F.sourceEquivariant
    pairCount := F.pair.pairCount
    pairAboveThreshold := F.pair.pairAboveThreshold
    pairEquivariant := F.pair.pairEquivariant
    pairContains := F.pair.pairContains
    sourceFrame := F.sourceFrame
    sourceFibres := F.sourceFibres
    pairFibres := F.pair.pairFibres
    sourceDecay := F.sourceDecay
    pairDecay := F.pair.pairDecay
    injection := F.physicalSourceInjection ϑ
    Pa := physicalActiveProjection F ϑ
    swap := physicalSwap F ϑ
    activeProjection := physicalActiveProjection_projection F ϑ
    activeRange := rfl
    activeCount := physicalActiveProjection_count F ϑ
    activeFrame := active
    activeFibres := hactive
    orthogonal := physicalActiveProjection_orthogonal F ϑ
    orthogonalPair := ⟨source_pair_orthogonal F, physicalActiveProjection_pair F ϑ⟩
    cells := ?_
    exchange := physicalSwap_exchange F ϑ
    symmetric := physicalSwap_symmetric F ϑ
    activeDecay := physicalActiveProjection_decay F ϑ }
  intro j
  have hJ : Commute J (cellProjection x M j) :=
    physicalInjection_commutes_energy F ϑ (UpperClock.cellEvent_measurable c M j)
  have hD := adjoint_commute_of_projection hJ (UpperClock.cellProjection_selfAdjoint x M j)
  have hQ := F.sourceCells j
  exact ⟨hQ, physicalActiveProjection_commute F ϑ hQ hJ hD, F.pair.cells j,
    physicalSwap_commute F ϑ hQ hJ hD⟩

/-- The constructed frame has the exact source injection. -/
theorem physicalFrame_sourceMatch (active : FibreFrame c M)
    (hactive : active.projects x (physicalActiveProjection F ϑ)) :
    let G := physicalFrame F ϑ active hactive
    G.Jw * G.Qa = (physicalSourceInjection G ϑ).map * G.Qa := rfl

/-- The source leg of the constructed frame has the original common
three-particle mass sections. -/
theorem physicalFrame_sourceMassSections (active : FibreFrame c M)
    (hactive : active.projects x (physicalActiveProjection F ϑ)) (v : x.H.E) :
    let G := physicalFrame F ϑ active hactive
    tripleMassSections x ϑ F.mass_pos (massCutInput x F.massFloor (G.swap (G.Qa v))) =
      physicalSourceMassSections G ϑ (F.Qa v) := by
  let G := physicalFrame F ϑ active hactive
  let C := (tripleMassSections x ϑ F.mass_pos).comp (massCutInput x F.massFloor)
  change C (G.swap (G.Qa v)) = _
  have hrow : C (J (F.Qa v)) = physicalSourceMassSections G ϑ (F.Qa v) :=
    physicalAnnularInjection_commonInverse x ϑ F.mass_pos F.high F.profile 1
      (annularProfile_abs_le_one F.profile) F.starts (F.Qa v)
  exact (congrArg C (G.swap_source v)).trans hrow

end QG.Scalar.Scattering.AnnularFrame
