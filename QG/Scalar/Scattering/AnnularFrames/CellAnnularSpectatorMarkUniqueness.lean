import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorMarking

/-! An energy threshold identifies the active slots before sorting either block. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding Canonical.LogMass

open private appendMomentum from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
open private restShape_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserve_restShape_rotate from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private measurable_tripleRestShape from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleMeasure
open private markedResidual_margin markedResidual_future marked_boost_leg
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorMarking

private abbrev fiveActive (p : Shell 5) : Shell 3 := p ∘ Fin.castAdd 2
private abbrev fiveSpectators (p : Shell 5) : Shell 2 := p ∘ Fin.natAdd 3

/-- A chamber in the physical occupation where all five labels are recoverable. -/
def fiveParticleTripleMark : Set (Shell 5) :=
  {p | fiveSpectators p ∈ markedFiveSpectators ∧
    (∀ i, (1/10 : ℝ) < ‖fiveActive p i‖) ∧
    StrictMono (fun i => ‖restShape (fiveActive p) i‖)}

theorem measurableSet_fiveParticleTripleMark : MeasurableSet fiveParticleTripleMark := by
  have hspec : Measurable fiveSpectators := Measurable.of_eval fun i => measurable_pi_apply (Fin.natAdd 3 i)
  have hact : Measurable fiveActive := Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd 2 i)
  have hsort (i : Fin 3) : Measurable (fun p : Shell 5 => ‖restShape (fiveActive p) i‖) :=
    ((measurable_pi_apply i).comp (measurable_tripleRestShape.comp hact)).norm
  rw [show fiveParticleTripleMark = (fiveSpectators ⁻¹' markedFiveSpectators) ∩
      ((⋂ i : Fin 3, {p : Shell 5 | (1/10 : ℝ) < ‖fiveActive p i‖}) ∩
      (⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i < j, {p : Shell 5 |
        ‖restShape (fiveActive p) i‖ < ‖restShape (fiveActive p) j‖})) from by
    ext p
    simp [fiveParticleTripleMark, StrictMono]]
  exact (isOpen_markedFiveSpectators.measurableSet.preimage hspec).inter
    ((MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp hact).norm).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hsort i) (hsort j)))

theorem fiveParticleTripleMark_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Shell 5) :
    R ∘ p ∈ fiveParticleTripleMark ↔ p ∈ fiveParticleTripleMark := by
  change R ∘ fiveSpectators p ∈ markedFiveSpectators ∧
    (∀ i, (1/10 : ℝ) < ‖R (fiveActive p i)‖) ∧
    StrictMono (fun i => ‖restShape (R ∘ fiveActive p) i‖) ↔ _
  simp only [markedFiveSpectators_orthogonal, reserve_restShape_rotate, comp_apply, R.norm_map]
  rfl

private theorem active_iff_mark_energy {p : Shell 5} (hp : p ∈ fiveParticleTripleMark) (i : Fin 5) :
    (1/10 : ℝ) < ‖p i‖ ↔ i.val < 3 := by
  refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
  · exact iff_of_true (hp.2.1 j) j.isLt
  · exact iff_of_false (not_lt.mpr ((hp.1.1 j).2.le.trans (by norm_num))) (by simp)

private theorem strictMono_markedSpectators {p : Shell 5} (hp : p ∈ fiveParticleTripleMark) :
    StrictMono (fun i => ‖fiveSpectators p i‖) := by
  have h := hp.1.2.1
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Two simultaneous relabellings of a physical point cannot both lie in
the chamber unless the relative permutation is the identity. -/
theorem fiveParticleTripleMark_perm_unique {p : Shell 5}
    (hp : p ∈ fiveParticleTripleMark) {σ : Equiv.Perm (Fin 5)}
    (hq : p ∘ σ ∈ fiveParticleTripleMark) : σ = 1 := by
  have hblock (i : Fin 5) : (σ i).val < 3 ↔ i.val < 3 :=
    (active_iff_mark_energy hp (σ i)).symm.trans (active_iff_mark_energy hq i)
  let ρ (i : Fin 3) : Fin 3 := ⟨(σ (Fin.castAdd 2 i)).val,
    (hblock (Fin.castAdd 2 i)).mpr i.isLt⟩
  have hρ (i : Fin 3) : Fin.castAdd 2 (ρ i) = σ (Fin.castAdd 2 i) := rfl
  have hρinj : Injective ρ := by
    intro i j h
    apply Fin.castAdd_injective 3 2
    apply σ.injective
    rw [← hρ i, ← hρ j, h]
  let σa := Equiv.ofBijective ρ ⟨hρinj, Finite.surjective_of_injective hρinj⟩
  have hact : fiveActive (p ∘ σ) = fiveActive p ∘ σa := by
    funext i
    exact congrArg p (hρ i).symm
  have hs : StrictMono (fun i => ‖restShape (fiveActive p) (ρ i)‖) := by
    have h := hq.2.2
    rw [hact, restShape_perm] at h
    exact h
  have hρmono : StrictMono ρ := fun _ _ hij => hp.2.2.lt_iff_lt.mp (hs hij)
  have hρid := hρmono.eq_id
  have hlow (i : Fin 2) : 3 ≤ (σ (Fin.natAdd 3 i)).val := by
    have hi : ¬ (Fin.natAdd 3 i).val < 3 := by simp
    exact Nat.le_of_not_lt (fun h => hi ((hblock _).mp h))
  let τ (i : Fin 2) : Fin 2 := ⟨(σ (Fin.natAdd 3 i)).val - 3, by
    have h := (σ (Fin.natAdd 3 i)).isLt
    omega⟩
  have hτ (i : Fin 2) : Fin.natAdd 3 (τ i) = σ (Fin.natAdd 3 i) := by
    apply Fin.ext
    have h := hlow i
    change 3 + ((σ (Fin.natAdd 3 i)).val - 3) = _
    omega
  have hspec : fiveSpectators (p ∘ σ) = fiveSpectators p ∘ τ := by
    funext i
    exact congrArg p (hτ i).symm
  have hsort := strictMono_markedSpectators hq
  rw [hspec] at hsort
  have hτmono : StrictMono τ := fun _ _ hij =>
    (strictMono_markedSpectators hp).lt_iff_lt.mp (hsort hij)
  have hτid := hτmono.eq_id
  apply Equiv.ext
  intro i
  refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
  · rw [← hρ j, hρid]
    rfl
  · rw [← hτ j, hτid]
    rfl

private theorem fiveActive_occupationSlotEquiv (k : Shell 2) (q : Shell 3) :
    fiveActive (occupationSlotEquiv 1 2 Space3 (k,q)) = q := by
  funext i
  change occupationSlotEquiv 1 2 Space3 (k,q) (Fin.castAdd 2 i) = q i
  rw [occupationSlotEquiv_apply, appendMomentum]
  exact Fin.append_left ..

private theorem fiveSpectators_occupationSlotEquiv (k : Shell 2) (q : Shell 3) :
    fiveSpectators (occupationSlotEquiv 1 2 Space3 (k,q)) = k := by
  funext i
  change occupationSlotEquiv 1 2 Space3 (k,q) (Fin.natAdd 3 i) = k i
  rw [occupationSlotEquiv_apply, appendMomentum]
  exact Fin.append_right ..

/-- The rectangular momentum window reconstructs into the unique-ordering
chamber, for every Haar orientation and either length cut. -/
theorem orderedTripleOccupationMap_mem_fiveParticleTripleMark (b : Bool)
    (k : Shell 2) (hk : k ∈ markedFiveSpectators) (g : VacancySO3)
    (d : sortedTriplePieceLengths b) (hd : d ∈ markedFiveLengths b) :
    orderedTripleOccupationMap b 2 (1,0) (k, ((g,d), Equiv.refl _)) ∈ fiveParticleTripleMark := by
  let z : OrderedTripleCoordinates b := ((g,d), Equiv.refl _)
  let Q : Four := (1,0) - total k
  let q := (sortedTriplePieceChart b).symm (g,d)
  have hq : (orderedTripleChart b z).val = q.val := rfl
  have hlen (i : Fin 3) : ‖q.val i‖ = d.val i := by
    have h := (sortedTriplePieceChart b).apply_symm_apply (g,d)
    rw [show (sortedTriplePieceChart b).symm (g,d) = q from rfl,
      sortedTriplePieceChart_apply] at h
    exact congrArg (fun x : VacancySO3 × sortedTriplePieceLengths b => x.2.val i) h
  change fiveSpectators (occupationSlotEquiv 1 2 Space3 (k, orderedTripleAt b Q z)) ∈
    markedFiveSpectators ∧
    (∀ i, (1/10 : ℝ) < ‖fiveActive (occupationSlotEquiv 1 2 Space3 (k, orderedTripleAt b Q z)) i‖) ∧
      StrictMono (fun i => ‖restShape (fiveActive
        (occupationSlotEquiv 1 2 Space3 (k, orderedTripleAt b Q z))) i‖)
  rw [fiveSpectators_occupationSlotEquiv, fiveActive_occupationSlotEquiv,
    restShape_orderedTripleAt b (markedResidual_future hk), hq]
  refine ⟨hk, fun i => ?_, (sortedTriplePiece_subset b q.property).1.2⟩
  change (1/10 : ℝ) < ‖(boostTo Q (invariantMass Q • nullVec ((orderedTripleChart b z).val i))).2‖
  rw [hq]
  exact marked_boost_leg (markedResidual_future hk) (markedResidual_margin hk) (by rw [hlen]; exact hd i)

end QG.Scalar.Scattering.AnnularFrame
