import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut

/-! The physical lower band cut on every Fock leg and its exact action
on the ordinary stationary slot coordinates. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private cutObservable shellProjection shellProjection_wave
  shellProjection_project allLegs_measurable allLegs_perm from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
open private visitCenter_measurable from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private center_of_port_support centeredWave centeredWave_valid from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private slotProjection slotProjection_fixed from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private gridCoherentTotal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private partnerSlotTotal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private visitExit_intertwines from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
open private partnerEmpty_recovers from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit

variable {c : Constants} {s : IdleLaw.Setting} (x : Realized c) (β : ℝ)

private def inBand (p : Space3) : Prop := β ≤ IdleLaw.center s (frequency c p)

private theorem measurable_inBand : MeasurableSet {p | inBand (c := c) (s := s) β p} :=
  measurableSet_le measurable_const (visitCenter_measurable.comp (by unfold frequency; fun_prop))

private def bandProjection : Op x.H :=
  shellProjection x (cutObservable (fun _ k => ∀ j, inBand (c := c) (s := s) β (k j))
    (fun _ => allLegs_measurable _ (measurable_inBand (c := c) (s := s) β))
    (fun _ => allLegs_perm _))

private theorem bandProjection_wave (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (bandProjection (s := s) x β v) k =
      if ∀ j, inBand (c := c) (s := s) β (k j) then x.F.wave n v k else 0 := by
  have h := shellProjection_wave x (fun _ k => ∀ j, inBand (c := c) (s := s) β (k j))
    (fun _ => allLegs_measurable _ (measurable_inBand (c := c) (s := s) β))
    (fun _ => allLegs_perm _) n v
  filter_upwards [h] with k hk
  by_cases he : ∀ j, inBand (c := c) (s := s) β (k j)
  · simpa only [bandProjection, ite_eq_left he] using hk
  · simpa only [bandProjection, ite_eq_right he] using hk

private def bandAmplitude (f : Amp) : Amp :=
  fun k => if inBand (c := c) (s := s) β k then f k else 0

private theorem bandAmplitude_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (bandAmplitude (c := c) (s := s) β f) := by
  refine ⟨fun j => ?_, ?_⟩
  · convert (hf.1 j).indicator (measurable_inBand (c := c) (s := s) β).nullMeasurableSet using 1
    funext k
    by_cases h : inBand (c := c) (s := s) β k <;> simp [bandAmplitude, Set.indicator, h]
  · filter_upwards [hf.2] with k hk
    by_cases h : inBand (c := c) (s := s) β k
    · simpa [bandAmplitude, h] using hk
    · simpa [bandAmplitude, h] using screen_zero k

private theorem bandProjection_exp {f : Amp} (hf : Amplitude f) :
    bandProjection (s := s) x β (x.F.expVec f) =
      x.F.expVec (bandAmplitude (c := c) (s := s) β f) := by
  apply (visitSectors x).ext
  intro n
  filter_upwards [bandProjection_wave (s := s) x β (x.F.expVec f) n,
    x.F.exponential f hf n, x.F.exponential _ (bandAmplitude_valid (c := c) (s := s) β hf) n]
    with k hP hf' hg
  change x.F.wave n (bandProjection (s := s) x β (x.F.expVec f)) k =
    x.F.wave n (x.F.expVec (bandAmplitude (c := c) (s := s) β f)) k
  rw [hP, hf', hg]
  funext a
  by_cases h : ∀ j, inBand (c := c) (s := s) β (k j)
  · rw [ite_eq_left h]
    simp [exponentialSector, bandAmplitude, h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : bandAmplitude (c := c) (s := s) β f (k j) (a j) = 0 := by
      simp [bandAmplitude, hj]
    have hp : (∏ i, bandAmplitude (c := c) (s := s) β f (k i) (a i)) = 0 :=
      Finset.prod_eq_zero (f := fun i => bandAmplitude (c := c) (s := s) β f (k i) (a i))
        (Finset.mem_univ j) hz
    simp only [exponentialSector, hp, zero_div, Pi.zero_apply]

variable {d : Mesh s} (H : Harmonics) (hs : 0 < spacing s)

include hs in
private theorem bandAmplitude_pair (i : Bin) (n : ℤ) (f : Amp) :
    pairAmp (IdleLaw.wave c H d i n) (bandAmplitude (c := c) (s := s) β f) =
      if β ≤ IdleLaw.mass s i.2 then pairAmp (IdleLaw.wave c H d i n) f else 0 := by
  let u := IdleLaw.wave c H d i n
  have hpair (k : Space3) (a : Component) :
      conj (u k a) * bandAmplitude (c := c) (s := s) β f k a =
        if β ≤ IdleLaw.mass s i.2 then conj (u k a) * f k a else 0 := by
    by_cases h : frequency c k ∈ tsupport (port d i.2 n)
    · have hq := center_of_port_support d hs h
      by_cases he : β ≤ IdleLaw.mass s i.2 <;> simp [bandAmplitude, inBand, hq, he]
    · have hport := image_eq_zero_of_notMem_tsupport h
      have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
      have hfreq : ‖c.length • k‖ = frequency c k := by
        simp [frequency, norm_smul, abs_of_pos hlen]
      have hu : u k a = 0 := by
        simp [u, IdleLaw.wave, dilate, mode, hfreq, hport]
      simp [hu]
  unfold pairAmp
  by_cases hb : β ≤ IdleLaw.mass s i.2
  · rw [ite_eq_left hb]
    exact integral_congr_ae (.of_forall fun k => Finset.sum_congr rfl fun a _ =>
      (hpair k a).trans (ite_eq_left hb))
  · rw [ite_eq_right hb, ← integral_zero]
    exact integral_congr_ae (.of_forall fun k => by
      apply Finset.sum_eq_zero
      intro a _
      exact (hpair k a).trans (ite_eq_right hb))

private theorem bandProjection_free :
    Function.Commute (visitFree d x) (bandProjection (s := s) x β) := by
  let L := unitaryOp (visitFree d x)
  let Q := bandProjection (s := s) x β
  have h : L.comp Q = Q.comp L := by
    apply onTotal (gridCoherentTotal x)
    intro f
    change visitFree d x (Q (x.F.expVec f.val)) = Q (visitFree d x (x.F.expVec f.val))
    rw [show Q (x.F.expVec f.val) = _ from bandProjection_exp x β f.property,
      visitFree_expVec d x _ (bandAmplitude_valid (c := c) (s := s) β f.property),
      visitFree_expVec d x _ f.property]
    change x.F.expVec (centeredWave c (period d) (bandAmplitude (c := c) (s := s) β f.val)) =
      Q (x.F.expVec (centeredWave c (period d) f.val))
    rw [show Q (x.F.expVec (centeredWave c (period d) f.val)) = _ from
      bandProjection_exp x β (visitFreeAmplitude_valid d f.property)]
    congr 1
    funext k
    by_cases hk : inBand (c := c) (s := s) β k <;> simp [bandAmplitude, centeredWave, hk]
  exact DFunLike.congr_fun h

private theorem bandProjection_selfAdjoint (s : IdleLaw.Setting) :
    (bandProjection (s := s) x β).adjoint = bandProjection (s := s) x β :=
  (shellProjection_project x _).1.adjoint_eq

include hs in
private theorem bandProjection_vacuum {v : x.H.E}
    (hv : v ∈ visitSlotSpace x H d (· ≠ 0)) :
    bandProjection (s := s) x β v ∈ visitSlotSpace x H d (· ≠ 0) := by
  let S := visitSlotSpace x H d (· ≠ 0)
  let Q := bandProjection (s := s) x β
  have hspan : Submodule.span ℂ {v | ∃ f, Amplitude f ∧
      (∀ i : VisitPositiveBin × ℤ, ¬(i.2 ≠ 0) →
        pairAmp (IdleLaw.wave c H d i.1.val i.2) f = 0) ∧
      v = (visitSectors x).expVec f} ≤ S.comap Q.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, hcut, rfl⟩
    change Q ((visitSectors x).expVec f) ∈ S
    rw [visitSectors_expVec x f hf, show Q (x.F.expVec f) = _ from bandProjection_exp x β hf]
    rw [← visitSectors_expVec x _ (bandAmplitude_valid (c := c) (s := s) β hf)]
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨_, bandAmplitude_valid (c := c) (s := s) β hf, ?_, rfl⟩
    intro i hi
    change pairAmp (IdleLaw.wave c H d i.1.val i.2) (bandAmplitude (c := c) (s := s) β f) = 0
    rw [bandAmplitude_pair β H hs, hcut i hi, ite_self]
  exact closure_minimal hspan ((Submodule.isClosed_topologicalClosure _).preimage Q.continuous) hv

private def wordInBand (ν : IdleLaw.Word) : Prop :=
  ∀ i ∈ ν.support, β ≤ IdleLaw.mass s i.2

include hs in
private theorem bandInsertions (ν : IdleLaw.Word) (f : Amp) :
    insertions c H d (bandAmplitude (c := c) (s := s) β f) ν =
      if wordInBand (s := s) β ν then insertions c H d f ν else 0 := by
  by_cases hν : wordInBand (s := s) β ν
  · rw [ite_eq_left hν]
    unfold insertions Finsupp.prod
    apply Finset.prod_congr rfl
    intro i hi
    dsimp only
    rw [bandAmplitude_pair β H hs, ite_eq_left (hν i hi)]
  · rw [ite_eq_right hν]
    simp only [wordInBand, not_forall] at hν
    obtain ⟨i, hi, hnot⟩ := hν
    unfold insertions Finsupp.prod
    refine Finset.prod_eq_zero hi ?_
    dsimp only
    rw [bandAmplitude_pair β H hs, ite_eq_right hnot,
      zero_pow (Finsupp.mem_support_iff.mp hi), zero_div]

variable {F : Barrier} {g : Gates F d}
variable {x H}
variable (Y : Walk x H g)

private abbrev vacuumSlot := Y.slot.V PartnerWalk.vacuumWord

private def remBandProjection : Op Y.slot.rem :=
  (vacuumSlot Y).toContinuousLinearMap.adjoint.comp
    ((bandProjection (s := s) x β).comp (vacuumSlot Y).toContinuousLinearMap)

include hs in
private theorem bandProjection_vacuumSlot
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (v : Y.slot.rem.E) :
    bandProjection (s := s) x β (vacuumSlot Y v) = vacuumSlot Y (remBandProjection β Y v) := by
  have hv : vacuumSlot Y v ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) := by
    rw [← hY]
    exact mem_range_self v
  have hu : bandProjection (s := s) x β (vacuumSlot Y v) ∈
      (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    bandProjection_vacuum x β H hs hv
  rw [← hY] at hu
  obtain ⟨u, hu⟩ := hu
  change _ = vacuumSlot Y ((vacuumSlot Y).toContinuousLinearMap.adjoint
    (bandProjection (s := s) x β (vacuumSlot Y v)))
  rw [← hu, adjointIso]

include hs in
private theorem bandProjection_slot
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (ν : PartnerWalk.Occupation) (v : Y.slot.rem.E) :
    bandProjection (s := s) x β (Y.slot.V ν v) =
      if wordInBand (s := s) β ν.val then Y.slot.V ν (remBandProjection β Y v) else 0 := by
  apply eqByTotal (gridCoherentTotal x)
  intro f
  let Q := bandProjection (s := s) x β
  change ⟪x.F.expVec f.val, Q (Y.slot.V ν v)⟫_ℂ =
      ⟪x.F.expVec f.val, if wordInBand (s := s) β ν.val
        then Y.slot.V ν (remBandProjection β Y v) else 0⟫_ℂ
  rw [← inner_conj_symm, ← inner_conj_symm (x.F.expVec f.val)]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, show Q.adjoint = Q from bandProjection_selfAdjoint x β s,
    show Q (x.F.expVec f.val) = _ from bandProjection_exp x β f.property,
    Y.allocation ν _ (bandAmplitude_valid (c := c) (s := s) β f.property),
    bandInsertions β H hs, ← bandProjection_exp x β f.property,
    ← ContinuousLinearMap.adjoint_inner_left,
    show Q.adjoint = Q from bandProjection_selfAdjoint x β s]
  change _ * ⟪Q (vacuumSlot Y v), x.F.expVec f.val⟫_ℂ = _
  rw [show Q (vacuumSlot Y v) = _ from bandProjection_vacuumSlot β hs Y hY v]
  by_cases hν : wordInBand (s := s) β ν.val
  · rw [ite_eq_left hν, ite_eq_left hν, Y.allocation ν _ f.property]
    rfl
  · rw [ite_eq_right hν, ite_eq_right hν, zero_mul, inner_zero_left]

variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (x)

private def bodyBandProjection : Op (partnerBodyHilbert x d D) :=
  amplify (PartnerBodyIndex d D) (bandProjection (s := s) x β)

private theorem bodyBandProjection_column (i : PartnerBodyIndex d D) (v : x.H.E) :
    bodyBandProjection (d := d) (D := D) x β (partnerBodyColumn x d D i v) =
      partnerBodyColumn x d D i (bandProjection (s := s) x β v) := by
  ext j
  change bandProjection (s := s) x β
      (lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i v j) =
    lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i
      (bandProjection (s := s) x β v) j
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

variable {x}

include hs in
private theorem bodyBandProjection_slot
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (i : PartnerSlotIndex d D) (v : Y.slot.rem.E) :
    bodyBandProjection (d := d) (D := D) x β (partnerSlotColumn Y i v) =
      if wordInBand (s := s) β i.2.val then partnerSlotColumn Y i (remBandProjection β Y v) else 0 := by
  change bodyBandProjection (d := d) (D := D) x β
      (partnerBodyColumn x d D i.1 (Y.slot.V i.2 v)) = _
  rw [bodyBandProjection_column, bandProjection_slot β hs Y hY]
  split_ifs <;> simp [partnerSlotColumn]

include hs in
private theorem partnerContact_bandProjection
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (M : PartnerContactMatrix d D)
    (hM : ∀ i j : PartnerSlotIndex d D, M.entry (partnerSlotAddress i) (partnerSlotAddress j) ≠ 0 →
      (wordInBand (s := s) β i.2.val ↔ wordInBand (s := s) β j.2.val)) :
    Function.Commute (partnerContactUnitary Y M) (bodyBandProjection x β) := by
  let Q := bodyBandProjection (d := d) (D := D) x β
  let U := partnerContactUnitary Y M
  have h : (unitaryOp U).comp Q = Q.comp (unitaryOp U) := by
    apply onTotal (partnerSlotTotal (D := D) Y)
    rintro ⟨i, v⟩
    change U (Q (partnerSlotColumn Y i v)) = Q (U (partnerSlotColumn Y i v))
    rw [show Q (partnerSlotColumn Y i v) = _ from bodyBandProjection_slot β hs Y hY i v]
    by_cases hi : wordInBand (s := s) β i.2.val
    · rw [ite_eq_left hi]
      apply (partnerContactUnitary_column Y M i (remBandProjection β Y v)).unique
      refine (Q.hasSum (partnerContactUnitary_column Y M i v)).congr_fun ?_
      intro j
      rw [map_smul, show Q (partnerSlotColumn Y j v) = _ from bodyBandProjection_slot β hs Y hY j v]
      by_cases hji : M.entry (partnerSlotAddress j) (partnerSlotAddress i) = 0
      · simp [hji]
      · rw [ite_eq_left ((hM j i hji).mpr hi)]
    · rw [ite_eq_right hi, map_zero]
      have hz : HasSum (fun _ : PartnerSlotIndex d D => (0 : (partnerBodyHilbert x d D).E)) 0 :=
        hasSum_zero
      apply hz.unique
      refine (Q.hasSum (partnerContactUnitary_column Y M i v)).congr_fun ?_
      intro j
      rw [map_smul, show Q (partnerSlotColumn Y j v) = _ from bodyBandProjection_slot β hs Y hY j v]
      by_cases hji : M.entry (partnerSlotAddress j) (partnerSlotAddress i) = 0
      · simp [hji]
      · rw [ite_eq_right (fun hj => hi ((hM j i hji).mp hj)), smul_zero]
  exact DFunLike.congr_fun h

private theorem bodyFree_bandProjection :
    Function.Commute (partnerBodyFree x d D (visitFree d x)) (bodyBandProjection x β) := by
  intro v
  apply lp.ext
  funext i
  exact bandProjection_free (d := d) x β (v i)

include hs in
private theorem bandProjection_exit (M : PartnerContactMatrix d D)
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (hM : ∀ i j : PartnerSlotIndex d D, M.entry (partnerSlotAddress i) (partnerSlotAddress j) ≠ 0 →
      (wordInBand (s := s) β i.2.val ↔ wordInBand (s := s) β j.2.val))
    (W : Unitary (partnerBodyHilbert x d D) x.H)
    (hW : ∀ v, Tendsto (fun n => visitExitAt (partnerExitStep x d D (partnerContactUnitary Y M))
      (visitFree d x) (partnerEmpty x d D) n v) atTop (𝓝 (W v)))
    (v : (partnerBodyHilbert x d D).E) :
    W (bodyBandProjection (d := d) (D := D) x β v) = bandProjection (s := s) x β (W v) := by
  let Q := bandProjection (s := s) x β
  have hfree := bodyFree_bandProjection (d := d) (D := D) (x := x) β
  have hstep := partnerContact_bandProjection β hs Y hY M hM
  have hs' : Function.Commute (visitFree d x).symm Q := by
    intro u
    apply (visitFree d x).injective
    rw [(bandProjection_free (d := d) x β) ((visitFree d x).symm u)]
    simp only [Q, LinearIsometryEquiv.apply_symm_apply]
  refine visitExit_intertwines _ _ _ W hW (bodyBandProjection x β) Q
    (hfree.comp_left hstep) hs' (fun u => ?_) v
  change (partnerEmpty x d D).toContinuousLinearMap.adjoint (bodyBandProjection x β u) =
    Q ((partnerEmpty x d D).toContinuousLinearMap.adjoint u)
  rw [partnerEmpty_recovers, partnerEmpty_recovers]
  rfl

private theorem bandProjection_support {v : x.H.E}
    (hv : bandProjection (s := s) x β v = v) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → ∀ j, inBand (c := c) (s := s) β (k j) := by
  filter_upwards [bandProjection_wave (s := s) x β v n] with k hk hne
  rw [hv] at hk
  by_contra h
  exact hne (hk.trans (ite_eq_right h))

namespace StationaryExterior

open private matrix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private theorem vacuum_bandProjection (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    bodyBandProjection (d := d) (D := D) x β v = v := by
  let Q := bodyBandProjection (d := d) (D := D) x β
  have hVac : bandProjection (s := s) x β x.o = x.o := by
    rw [show x.o = x.F.expVec 0 from x.Q.vacuum, bandProjection_exp x β zero_amplitude]
    congr 1
    funext k
    simp [bandAmplitude]
  change v ∈ Submodule.span ℂ (range fun p : Fin (dimension d m) × D.Index =>
    partnerBody x d D m p.1 (some p.2) x.o) at hv
  change Q v = v
  induction hv using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨⟨j,i⟩,rfl⟩
      change Q (partnerBody x d D m j (some i) x.o) = partnerBody x d D m j (some i) x.o
      by_cases hi : PartnerWalk.legal s m (some i)
      · rw [partnerBody, dite_eq_left hi]
        exact (bodyBandProjection_column x β ⟨m,j,⟨some i,hi⟩⟩ x.o).trans
          (congrArg _ hVac)
      · rw [partnerBody_invalid x d D m j (some i) hi, zero_apply, map_zero]
  | zero => exact map_zero Q
  | add u w _ _ hu hw => rw [map_add, hu, hw]
  | smul a u _ hu => rw [map_smul, hu]

/-- Every occupied leg in both original outgoing images lies in a
positive rounded bin. The bound holds on the full initial coherent span. -/
theorem exits_positiveRoundedBands (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n w k ≠ 0 → ∀ j, spacing s ≤ IdleLaw.center s (frequency c (k j)) := by
  let W := data G A K E hmargin decay
  let Y := walk (x := x) (H := H) G A E decay
  change ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), _
  have hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_vacuum x H d G.spacing_pos
  have hword (ν : PartnerWalk.Occupation) : wordInBand (s := s) (spacing s) ν.val := by
    intro i hi
    change spacing s ≤ (i.2 : ℝ) * spacing s
    have h : (1 : ℝ) ≤ i.2 := by exact_mod_cast ν.property i hi
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h G.spacing_pos.le
  have hM (M : PartnerContactMatrix d D) :
      ∀ i j : PartnerSlotIndex d D, M.entry (partnerSlotAddress i) (partnerSlotAddress j) ≠ 0 →
        (wordInBand (s := s) (spacing s) i.2.val ↔ wordInBand (s := s) (spacing s) j.2.val) :=
    fun i j _ => ⟨fun _ => hword j.2, fun _ => hword i.2⟩
  have hv' := vacuum_bandProjection (spacing s) G A K E hmargin decay m hv
  let M := matrix G A K E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  let Mphys := matrix G A K E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P)
  have ho := bandProjection_exit (spacing s) G.spacing_pos Y M hY (hM M) W.out
    (fun z => (W.exitWave z).congr (fun n => (visitExitAt_apply _ _ _ n z).symm)) v
  have hp := bandProjection_exit (spacing s) G.spacing_pos Y Mphys hY (hM Mphys) W.outPhys
    (fun z => (W.exitWavePhys z).congr (fun n => (visitExitAt_apply _ _ _ n z).symm)) v
  rw [hv'] at ho hp
  intro w hw n
  have he : w = W.out v ∨ w = W.outPhys v := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hw
  rcases he with rfl | rfl
  · exact bandProjection_support (spacing s) ho.symm n
  · exact bandProjection_support (spacing s) hp.symm n

end StationaryExterior

end QG.Scalar.Microscopic
