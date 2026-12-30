import QG.Scalar.Scattering.LowerClock.LowerClockBandSlots
import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalCanonicalEntry

/-! Joint integrability before summing the active and spectator spins.
Use the Cartesian lower-clock forms on an arbitrary energy band for the
ordinary and pair terms, and the hard-energy removals for both marks. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

open private LowerClockSlotAbsoluteBound lowerClock_slotTerm lowerClock_slotMeasure
  lowerClock_slot_coords_quasi lowerClock_slotLeft lowerClock_slotRight
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel lowerClock_pairSlot_bound from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_ordinarySlots from QG.Scalar.Scattering.LowerClock.LowerClockBandSlots

namespace PacketSlots
variable {c : Constants} {x : Realized c} {r s n : ℕ}

private def Joint (p : Packets x) (K : KernelRS r s) (u v : x.H.E)
    (i : Spins r) (j : Spins s) (b : Spins n) : Prop :=
  Integrable (fun z : Shell n × (Shell r × Shell s) =>
    conj (spectator x v z.1 b z.2.2 j) * K z.2.1 z.2.2 i j * spectator x u z.1 b z.2.1 i)
    ((volume : Measure (Shell n)).prod (p.measure r s))

private theorem Joint.add {p : Packets x} {K L : KernelRS r s} {u v : x.H.E}
    {i : Spins r} {j : Spins s} {b : Spins n} (h : Joint p K u v i j b)
    (g : Joint p L u v i j b) : Joint p (K + L) u v i j b := by
  unfold Joint at *
  simp only [Pi.add_apply, mul_add, add_mul]
  exact h.add g

private theorem Joint.adjoint {p : Packets x} {K : KernelRS 2 3} {u v : x.H.E}
    {i : Spins 2} {j : Spins 3} {b : Spins n} (h : Joint p K u v i j b) :
    Joint p (fun q t a d => conj (K t q d a)) v u j i b := by
  have h₂ := p.coarea 2 3 (by decide) (by decide)
  have h₃ := p.coarea 3 2 (by decide) (by decide)
  let := conservation_sigmaFinite h₂
  let := conservation_sigmaFinite h₃
  have he := (MeasurePreserving.id (volume : Measure (Shell n))).prod
    (conservation_swap_preserving h₂ h₃)
  unfold Joint at h ⊢
  let f (z : Shell n × (Shell 2 × Shell 3)) :=
    conj (spectator x v z.1 b z.2.2 j) * K z.2.1 z.2.2 i j * spectator x u z.1 b z.2.1 i
  have hc : Integrable (fun z => conj (f z)) ((volume : Measure (Shell n)).prod (p.measure 2 3)) := by
    refine ⟨h.aestronglyMeasurable.star, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Complex.norm_conj] using (hasFiniteIntegral_iff_norm _).mp h.hasFiniteIntegral
  refine (he.integrable_comp_of_integrable hc).congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, f, Prod.map_fst, Prod.map_snd, id_eq, Prod.fst_swap, Prod.snd_swap,
    map_mul, starRingEnd_self_apply]
  ring

private theorem of_cut {a d : ℕ} (p : Packets x) (K : KernelRS (2+a) (2+d))
    (u v : x.H.E) {E C : ℝ} (hu : boundedEnergy x E u)
    (i : Spins (2+a)) (j : Spins (2+d)) (b : Spins n)
    (h : LowerClockSlotAbsoluteBound p (lowerClock_cutKernel E K) n i j C) :
    Joint p K u v i j b := by
  have hμ := p.coarea (2+a) (2+d) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have hL := (ae_shell_projections hμ (local_marginals hμ)).1
  have hzero := (QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hL).ae
      (wave_append_activeEnergy_support u (Fin.append i b) hu)
  obtain ⟨hl,hr⟩ := lowerClock_slot_coords_quasi p a d n
  have hU := wave_append_cartesian_memLp u (Fin.append i b)
  have hV := wave_append_cartesian_memLp v (Fin.append j b)
  refine (h (hU.toLp _) (hV.toLp _)).1.congr ?_
  filter_upwards [hl.ae hU.coeFn_toLp, hr.ae hV.coeFn_toLp, hzero] with z h₁ h₂ hz
  unfold lowerClock_slotTerm
  erw [h₁,h₂]
  by_cases he : (total z.2.1).1 ≤ E
  · rw [lowerClock_cutKernel, ite_eq_left he]
    rfl
  · rw [lowerClock_cutKernel, ite_eq_right he, mul_zero, zero_mul]
    change 0 = _ * (_ * x.F.wave _ u _ (Fin.append i b))
    simp only [Prod.map_snd, Prod.map_fst, id_eq] at hz
    rw [hz (lt_of_not_ge he), mul_zero, mul_zero]

private theorem markedJoint (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hS : A.Rs ≤ 1/2) (u v : x.H.E) {E : ℝ} (hE : 0 ≤ E)
    (hu : boundedEnergy x E u) (hv : boundedEnergy x E v)
    (i : Spins 2) (j : Spins 3) (b : Spins n) :
    Joint p (marked A c true) u v i j b := by
  let ρ := p.measure 2 3
  let ν := (volume : Measure (Shell n))
  let β := (Measure.count : Measure (Spins n))
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  let e : (Spins n × (Shell n × (Shell 2 × Shell 3))) ≃ᵐ (Modes n × (Shell 2 × Shell 3)) :=
    (MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _))
  have he : MeasurePreserving e (β.prod (ν.prod ρ)) ((dm n).prod ρ) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc β ν ρ).symm
  have hf : Integrable (originalMarkPacketEntry A (n := n) u v i j) ((dm n).prod ρ) := by
    have hp : ρ = conservingMeasure 2 3 := conservation_unique
      (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3)
    rw [hp]
    obtain hz | ⟨a,I,J,ha⟩ := marked_false_eq_zero_or_originalMark A c i j
    · have he : originalMarkPacketEntry A (n := n) u v i j = 0 := by
        funext z
        simp [originalMarkPacketEntry, hz]
      rw [he]
      exact integrable_zero _ _ _
    obtain ⟨_,hC,hL⟩ := exists_energyNormalized_originalMark_all_slot_cartesian_left_bound A c hA
    obtain ⟨_,_,_,hD,hR⟩ := exists_originalMark_all_slot_cartesian_marginal_bounds A c hA
    exact (energyNormalized_entry_bound A u v hE hu hv i j a I J ha hC hD (hL a I J) (hR a).2).1
  obtain ⟨_,_,h⟩ := exists_addedMark_fixed_spectator_bound p A hS
  have hg := (h _ (addedMarkBlock_two_three A c) n u v E hE hu hv).1 i j
  have f : Joint p (marked A c false) u v i j b :=
    Measure.ae_count_iff.mp (he.integrable_comp_of_integrable hf).prod_right_ae b
  have g : Joint p (addedMarkKernel A c) u v i j b :=
    Measure.ae_count_iff.mp (he.integrable_comp_of_integrable hg).prod_right_ae b
  have hh : marked A c false + addedMarkKernel A c = marked A c true := by
    funext q t l k
    simp only [Pi.add_apply,addedMarkKernel]
    ring
  rw [← hh]
  exact f.add g

private theorem prescribed (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (u v : x.H.E) {E : ℝ} (hE : 0 ≤ E) (hu : boundedEnergy x E u) (hv : boundedEnergy x E v)
    (a d : ℕ) (i : Spins (2+a)) (j : Spins (2+d)) (b : Spins n) :
    Joint p (prescribedBlock A c true (2+a) (2+d)) u v i j b := by
  by_cases h₂₂ : (a,d) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₂₂
    have hm := measurable_pairKernel A c true
    have hs := pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c true E)
    obtain ⟨_,_,h⟩ := pairWeightedMarginals_of_fibreSchur p _ hm hs i j
    exact of_cut (a := 0) (d := 0) p (pairKernel A c true) u v hu i j b
      (lowerClock_pairSlot_bound p _ hm E n i j h)
  have hd : 5 ≤ 2+a+(2+d) := by
    by_contra h
    exact h₂₂ (Prod.ext (by omega) (by omega))
  obtain ⟨_,_,ho⟩ := lowerClock_ordinarySlots p A hrows E hE a d n
  have hOrd : Joint p (ordinaryBlock A c) u v i j b := by
    have he : Canonical.ActiveBands.ordinary A c (2+a) (2+d) = ordinaryBlock A c := by
      funext q t l k
      simp only [Canonical.ActiveBands.ordinary, hd, ite_true]
    rw [← he]
    exact of_cut p _ u v hu i j b (ho i j)
  by_cases h₂₃ : (a,d) = (0,1)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₂₃
    exact (markedJoint p A hA hS u v hE hu hv i j b).add hOrd
  by_cases h₃₂ : (a,d) = (1,0)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₃₂
    exact (markedJoint p A hA hS v u hE hv hu j i b).adjoint.add hOrd
  have he (r s : ℕ) (h₁ : (r,s) ≠ (2,2)) (h₂ : (r,s) ≠ (2,3)) (h₃ : (r,s) ≠ (3,2)) :
      prescribedBlock A c true r s = ordinaryBlock A c := by
    unfold prescribedBlock
    split <;> simp_all
  have hn {i j : ℕ} (hh : (a,d) ≠ (i,j)) : (2+a,2+d) ≠ (2+i,2+j) := by
    intro heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    exact hh (Prod.ext (Nat.add_left_cancel h₁) (Nat.add_left_cancel h₂))
  rw [he (2+a) (2+d) (hn h₂₂) (hn h₂₃) (hn h₃₂)]
  exact hOrd

end PacketSlots

/-- The fixed-total disintegration applies on every finite-energy band,
before imposing a count cutoff, for the full prescribed lift. -/
theorem integrable_cartesianSpectatorEntry_prescribed {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (u v : x.H.E) {E : ℝ} (hE : 0 ≤ E) (hu : boundedEnergy x E u) (hv : boundedEnergy x E v)
    (a d n : ℕ) (i : Spins (2+a)) (j : Spins (2+d)) (b : Spins n) :
    Integrable (cartesianSpectatorEntry x (prescribedBlock A c true) a d n u v i j b)
      ((p.measure (2+a) (2+d)).prod volume) := by
  let := conservation_sigmaFinite (p.coarea (2+a) (2+d) (by omega) (by omega))
  have h := PacketSlots.prescribed p A hA hS hrows u v hE hu hv a d i j b
  unfold PacketSlots.Joint at h
  exact Measure.measurePreserving_swap.integrable_comp_of_integrable h

end QG.Scalar.Scattering
