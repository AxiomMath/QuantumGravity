import QG.Scalar.Scattering.Collision.Occupation.AddedMarkFixedBound
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

/-! The added marked transition and its adjoint on the canonical collision core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c}

/-- The added marked entry in both orientations, excluding the ordinary blocks
and the original marked entry. -/
def addedMarkBlock (A : CollisionData) (c : Constants) : BlockLaw := fun r s =>
  if h : (r, s) = (2, 3) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm) (addedMarkKernel A c)
  else if h : (r, s) = (3, 2) then
    cast (congrArg (fun d : ℕ × ℕ => KernelRS d.1 d.2) h.symm)
      (fun (q : Shell 3) (p : Shell 2) j i => conj (addedMarkKernel A c p q i j))
  else 0

@[simp] theorem addedMarkBlock_two_three (A : CollisionData) (c : Constants) :
    addedMarkBlock A c 2 3 = addedMarkKernel A c := by simp [addedMarkBlock]

@[simp] theorem addedMarkBlock_three_two (A : CollisionData) (c : Constants) :
    addedMarkBlock A c 3 2 = fun q p j i => conj (addedMarkKernel A c p q i j) := by
  simp [addedMarkBlock]

theorem addedMarkBlock_eq_zero (A : CollisionData) (c : Constants) (r s : ℕ)
    (h₂₃ : (r, s) ≠ (2, 3)) (h₃₂ : (r, s) ≠ (3, 2)) : addedMarkBlock A c r s = 0 := by
  simp [addedMarkBlock, h₂₃, h₃₂]

theorem prescribedBlock_two_three_addedMark (A : CollisionData) (c : Constants) :
    prescribedBlock A c true 2 3 - prescribedBlock A c false 2 3 - ordinaryBlock A c =
      addedMarkBlock A c 2 3 := by
  funext p q i j
  simp only [prescribedBlock, ↓reduceIte, Bool.false_eq_true,
    add_zero, addedMarkBlock_two_three, addedMarkKernel, Pi.sub_apply, Pi.add_apply]
  abel

theorem prescribedBlock_three_two_addedMark (A : CollisionData) (c : Constants) :
    prescribedBlock A c true 3 2 - prescribedBlock A c false 3 2 - ordinaryBlock A c =
      addedMarkBlock A c 3 2 := by
  funext q p j i
  simp only [prescribedBlock, ↓reduceIte, Bool.false_eq_true,
    add_zero, addedMarkBlock_three_two, addedMarkKernel, Pi.sub_apply, map_sub]
  abel

theorem symmetric_addedMarkBlock (A : CollisionData) (c : Constants) :
    SymmetricBlocks (addedMarkBlock A c) := by
  intro r s p q i j _
  by_cases h : (r, s) = (2, 3)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp
  by_cases h' : (r, s) = (3, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h'
    simp
  have hs : (s, r) ≠ (2, 3) := fun h₁ => h' (congrArg Prod.swap h₁)
  have hs' : (s, r) ≠ (3, 2) := fun h₁ => h (congrArg Prod.swap h₁)
  simp [addedMarkBlock, h, h', hs, hs']

/-- The product of the spectator and conserving measures integrates the actual
added marked forward contraction, for any fixed spectator spin. -/
theorem integrable_addedMark_spectator (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    {n : ℕ} (u v : x.H.E) {D : ℝ} (hD : 0 ≤ D)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (b : Spins n) :
    Integrable (fun z : Shell n × (Shell 2 × Shell 3) =>
      contraction (addedMarkKernel A c) (spectator x u z.1 b) (spectator x v z.1 b) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 2 3)) := by
  obtain ⟨_, _, h⟩ := exists_addedMark_fixed_spectator_bound p A hA
  let ρ := p.measure 2 3
  let ν := (volume : Measure (Shell n))
  let β := (Measure.count : Measure (Spins n))
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  let f (z : Modes n × (Shell 2 × Shell 3)) :=
    ∑ i : Spins 2, ∑ j : Spins 3, addedMarkPacketEntry A (n := n) u v i j z
  have hf : Integrable f ((dm n).prod ρ) := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      (h _ (addedMarkBlock_two_three A c) n u v D hD hu hv).1 i j
  let e : (Spins n × (Shell n × (Shell 2 × Shell 3))) ≃ᵐ (Modes n × (Shell 2 × Shell 3)) :=
    (MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _))
  have he : MeasurePreserving e (β.prod (ν.prod ρ)) ((dm n).prod ρ) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc β ν ρ).symm
  have hb := Measure.ae_count_iff.mp (he.integrable_comp_of_integrable hf).prod_right_ae b
  exact hb

/-- Swapping the conserving measure transfers absolute integrability to the
conjugate-transpose added marked entry. -/
theorem integrable_addedMark_adjoint_spectator (p : Packets x) (A : CollisionData)
    (hA : A.Rs ≤ 1/2) {n : ℕ} (u v : x.H.E) {D : ℝ} (hD : 0 ≤ D)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (b : Spins n) :
    Integrable (fun z : Shell n × (Shell 3 × Shell 2) =>
      contraction (addedMarkBlock A c 3 2) (spectator x u z.1 b) (spectator x v z.1 b) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 3 2)) := by
  let ν := (volume : Measure (Shell n))
  let e : Shell n × (Shell 3 × Shell 2) → Shell n × (Shell 2 × Shell 3) :=
    Prod.map id Prod.swap
  have : SigmaFinite (p.measure 3 2) :=
    conservation_sigmaFinite (p.coarea 3 2 (by decide) (by decide))
  have : SigmaFinite (p.measure 2 3) :=
    conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  have he : MeasurePreserving e (ν.prod (p.measure 3 2)) (ν.prod (p.measure 2 3)) :=
    (MeasurePreserving.id ν).prod (conservation_swap_preserving
      (p.coarea 2 3 (by decide) (by decide)) (p.coarea 3 2 (by decide) (by decide)))
  let f (z : Shell n × (Shell 2 × Shell 3)) :=
    contraction (addedMarkKernel A c) (spectator x v z.1 b) (spectator x u z.1 b) z.2
  have hf : Integrable f (ν.prod (p.measure 2 3)) :=
    integrable_addedMark_spectator p A hA v u hD hv hu b
  have hg : Integrable (fun z => conj (f z)) (ν.prod (p.measure 2 3)) := by
    refine ⟨hf.aestronglyMeasurable.star, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Complex.norm_conj] using (hasFiniteIntegral_iff_norm _).mp hf.hasFiniteIntegral
  refine (he.integrable_comp_of_integrable hg).congr (Eventually.of_forall fun z => ?_)
  rw [addedMarkBlock_three_two]
  exact (contraction_adjoint (M := addedMarkKernel A c)
    (N := fun q p j i => conj (addedMarkKernel A c p q i j)) (fun _ _ _ _ => rfl)
    (spectator x v z.1 b) (spectator x u z.1 b) z.2.swap).symm

theorem addedMarkBlock_lift_integrable (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2) :
    CollisionLiftIntegrable p (addedMarkBlock A c) := by
  intro r s n hr hs u v b
  obtain ⟨_, D, hu, _⟩ := u.property
  obtain ⟨_, E, hv, _⟩ := v.property
  let F := max (max D E) 0
  have hF : 0 ≤ F := le_max_right _ _
  have hu' : boundedEnergy x F u := (boundedEnergy_iff _ _).mpr fun n =>
    ((boundedEnergy_iff D _).mp hu n).mono fun _ hk h =>
      hk (((le_max_left D E).trans (le_max_left _ 0)).trans_lt h)
  have hv' : boundedEnergy x F v := (boundedEnergy_iff _ _).mpr fun n =>
    ((boundedEnergy_iff E _).mp hv n).mono fun _ hk h =>
      hk (((le_max_right D E).trans (le_max_left _ 0)).trans_lt h)
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hi : Integrable (fun z : Shell n × (Shell r × Shell s) =>
      contraction (addedMarkBlock A c r s) (spectator x u z.1 b) (spectator x v z.1 b) z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
    by_cases h₂₃ : (r, s) = (2, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₃
      rw [addedMarkBlock_two_three]
      exact integrable_addedMark_spectator p A hA u v hF hu' hv' b
    by_cases h₃₂ : (r, s) = (3, 2)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₃₂
      exact integrable_addedMark_adjoint_spectator p A hA u v hF hu' hv' b
    simp [addedMarkBlock_eq_zero A c r s h₂₃ h₃₂, contraction]
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

/-- A single coefficient bounds the added marked lift and its adjoint at
every finite lab-energy cut. The test column can have any finite occupation. -/
theorem addedMarkBlock_count_bound_quadratic (p : Packets x) (A : CollisionData)
    (hA : A.Rs ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D, CollisionLiftBoundAt p (addedMarkBlock A c) D (K * (max D 0)^2) := by
  obtain ⟨K, hK, hfixed⟩ := exists_addedMark_fixed_spectator_bound p A hA
  refine ⟨2 * K, by positivity, fun D => ?_⟩
  have h := markedAdjoint_count_bound_at p (addedMarkBlock A c) (symmetric_addedMarkBlock A c)
    (addedMarkBlock_eq_zero A c) (D := D) (B := K * (max D 0)^2) (by positivity)
    fun n u v hu hv => (hfixed _ (addedMarkBlock_two_three A c) n u v _
      (le_max_right _ _) hu hv).2
  simpa only [mul_assoc] using h

theorem addedMarkBlock_count_bound (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2) :
    CollisionLiftCountBound p (addedMarkBlock A c) := by
  obtain ⟨K, hK, h⟩ := addedMarkBlock_count_bound_quadratic p A hA
  exact fun D => ⟨K * (max D 0)^2, by positivity, h D⟩

end QG.Scalar.Scattering
