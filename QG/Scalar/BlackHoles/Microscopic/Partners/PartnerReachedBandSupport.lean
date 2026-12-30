import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitActiveBands

/-! Reachable vacuum columns suffice for the physical outgoing band cut
because every shifted visit presents an empty current slot. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical Topology ENNReal Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private bandProjection vacuumSlot remBandProjection bandProjection_vacuumSlot bandProjection_slot
  bandProjection_free wordInBand
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private vacIndex from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation
open private partnerEmpty_recovers partnerExitStep_support from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open private visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {H : Harmonics} {F : Barrier} {g : Gates F d}

private abbrev Augmented := partnerBodyHilbert x d D

variable (β : ℝ) (T : Set ℕ)

private def reachedBand : Submodule ℂ (Augmented (x := x) (d := d) (D := D)).E where
  carrier := {v | ∀ i : PartnerBodyIndex d D,
    bandProjection (s := s) x β (v i) = v i ∧ (i.1 ∉ T → v i = 0)}
  zero_mem' := fun i => ⟨map_zero _, fun _ => rfl⟩
  add_mem' := by
    intro v w hv hw i
    exact ⟨by change bandProjection (s := s) x β (v i + w i) = v i + w i
              rw [map_add, (hv i).1, (hw i).1],
      fun hi => by change v i + w i = 0; rw [(hv i).2 hi, (hw i).2 hi, add_zero]⟩
  smul_mem' := by
    intro a v hv i
    exact ⟨by change bandProjection (s := s) x β (a • v i) = a • v i
              rw [map_smul, (hv i).1],
      fun hi => by change a • v i = 0; rw [(hv i).2 hi, smul_zero]⟩

private theorem reachedBand_closed :
    IsClosed (↑(reachedBand (x := x) (d := d) (D := D) β T) :
      Set (Augmented (x := x) (d := d) (D := D)).E) := by
  change IsClosed {v : (Augmented (x := x) (d := d) (D := D)).E | ∀ i : PartnerBodyIndex d D,
    bandProjection (s := s) x β (v i) = v i ∧ (i.1 ∉ T → v i = 0)}
  rw [show {v : (Augmented (x := x) (d := d) (D := D)).E | ∀ i : PartnerBodyIndex d D,
      bandProjection (s := s) x β (v i) = v i ∧ (i.1 ∉ T → v i = 0)} =
      ⋂ i : PartnerBodyIndex d D, {v | bandProjection (s := s) x β (v i) = v i} ∩
        ⋂ _ : i.1 ∉ T, {v | v i = 0} from by ext v; simp]
  apply isClosed_iInter
  intro i
  let L := lp.evalCLM ℂ (fun _ : PartnerBodyIndex d D => x.H.E) 2 i
  exact (isClosed_eq ((bandProjection (s := s) x β).continuous.comp L.continuous) L.continuous).inter
    (isClosed_iInter fun _ => isClosed_eq L.continuous continuous_const)

private theorem reachedBand_hasSum {ι : Type*}
    {w : ι → (Augmented (x := x) (d := d) (D := D)).E} {v : (Augmented (x := x) (d := d) (D := D)).E}
    (hw : HasSum w v) (hm : ∀ i, w i ∈ reachedBand β T) : v ∈ reachedBand β T :=
  (reachedBand_closed β T).mem_of_tendsto hw
    (.of_forall fun _ => Submodule.sum_mem _ (fun i _ => hm i))

private theorem reachedBand_bodyColumn {i : PartnerBodyIndex d D} (hi : i.1 ∈ T)
    {v : x.H.E} (hv : bandProjection (s := s) x β v = v) :
    partnerBodyColumn x d D i v ∈ reachedBand β T := by
  intro j
  let w := lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 i v
  change bandProjection (s := s) x β (w j) = w j ∧ (j.1 ∉ T → w j = 0)
  dsimp only [w]
  by_cases hj : j = i
  · subst j
    rw [lp.single_apply_self]
    exact ⟨hv, fun h => (h hi).elim⟩
  · rw [lp.single_apply_ne _ _ _ hj]
    exact ⟨map_zero _, fun _ => rfl⟩

variable (hs : 0 < spacing s) (Y : Walk x H g)

include hs in
private theorem contact_reachedBand (M : PartnerContactMatrix d D)
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (hM : ∀ j : PartnerBodyIndex d D, j.1 ∈ T → ∀ i : PartnerSlotIndex d D,
      M.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) ≠ 0 →
      i.1.1 ∈ T ∧ wordInBand (s := s) β i.2.val)
    {v : (Augmented (x := x) (d := d) (D := D)).E}
    (hp : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) (hv : v ∈ reachedBand β T) :
    partnerContactUnitary Y M v ∈ reachedBand β T := by
  let C := partnerContactUnitary Y M
  apply reachedBand_hasSum β T ((unitaryOp C).hasSum (lp.hasSum_single ENNReal.ofNat_ne_top v))
  intro j
  by_cases hj : j.1 ∈ T
  · have hslot : v j ∈ range (vacuumSlot Y) := by
      rw [hY]
      exact visitSlotSpace_mono x H d (fun y hy => by omega) (hp j)
    have hb := (hv j).1
    obtain ⟨u, hu⟩ := hslot
    have hQ : remBandProjection β Y u = u := by
      apply (vacuumSlot Y).injective
      rw [← bandProjection_vacuumSlot β hs Y hY u, hu, hb]
    change C (partnerBodyColumn x d D j (v j)) ∈ _
    rw [← hu]
    change C (partnerSlotColumn Y (vacIndex d D j) u) ∈ _
    apply reachedBand_hasSum β T (partnerContactUnitary_column Y M (vacIndex d D j) u)
    intro i
    by_cases he : M.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) = 0
    · rw [he, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨hi, hw⟩ := hM j hj i he
      apply Submodule.smul_mem
      apply reachedBand_bodyColumn β T hi
      change bandProjection (s := s) x β (Y.slot.V i.2 u) = Y.slot.V i.2 u
      rw [bandProjection_slot β hs Y hY i.2 u, ite_eq_left hw, hQ]
  · rw [(hv j).2 hj, lp.single_zero, map_zero]
    exact Submodule.zero_mem _

private theorem free_reachedBand {v : (Augmented (x := x) (d := d) (D := D)).E}
    (hv : v ∈ reachedBand β T) :
    partnerBodyFree x d D (visitFree d x) v ∈ reachedBand β T := by
  intro i
  change bandProjection (s := s) x β (visitFree d x (v i)) = visitFree d x (v i) ∧
    (i.1 ∉ T → visitFree d x (v i) = 0)
  exact ⟨by rw [← (bandProjection_free (d := d) x β) (v i), (hv i).1],
    fun hi => by rw [(hv i).2 hi, map_zero]⟩

include hs in
private theorem reachedBand_exit (M : PartnerContactMatrix d D)
    (A : PartnerExitPropagation x d D H (partnerContactUnitary Y M))
    (hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E))
    (hM : ∀ j : PartnerBodyIndex d D, j.1 ∈ T → ∀ i : PartnerSlotIndex d D,
      M.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) ≠ 0 →
      i.1.1 ∈ T ∧ wordInBand (s := s) β i.2.val)
    {v : (Augmented (x := x) (d := d) (D := D)).E}
    (hp : v ∈ partnerSlotSupport x d D H (1 ≤ ·)) (hv : v ∈ reachedBand β T) {w : x.H.E}
    (hw : Tendsto (fun n => visitExitAt (partnerExitStep x d D (partnerContactUnitary Y M))
      (visitFree d x) (partnerEmpty x d D) n v) atTop (𝓝 w)) :
    bandProjection (s := s) x β w = w := by
  let U := partnerExitStep x d D (partnerContactUnitary Y M)
  let Q := bandProjection (s := s) x β
  have hi (n : ℕ) : U^[n] v ∈ partnerSlotSupport x d D H (1 ≤ ·) ∧
      U^[n] v ∈ reachedBand β T := by
    induction n with
    | zero => exact ⟨hp, hv⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨by simpa using partnerExitStep_support x d D H hs _ A 1 ih.1,
        free_reachedBand β T (contact_reachedBand β T hs Y M hY hM ih.1 ih.2)⟩
  have hf : Function.Commute (visitFree d x).symm Q := by
    intro u
    apply (visitFree d x).injective
    rw [(bandProjection_free (d := d) x β) ((visitFree d x).symm u)]
    simp only [Q, LinearIsometryEquiv.apply_symm_apply]
  apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp hw)
  apply hw.congr
  intro n
  change visitExitAt U (visitFree d x) (partnerEmpty x d D) n v =
    Q (visitExitAt U (visitFree d x) (partnerEmpty x d D) n v)
  rw [visitExitAt_apply, ← (hf.iterate_left n) _]
  congr 1
  change _ = Q ((partnerEmpty x d D).toContinuousLinearMap.adjoint (U^[n] v))
  rw [partnerEmpty_recovers]
  exact ((hi n).2 _).1.symm

end QG.Scalar.Microscopic
