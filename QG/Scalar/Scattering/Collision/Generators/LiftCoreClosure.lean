import QG.Scalar.Scattering.LowerClock.LiftCoreForm

/-! The exact lift defines a symmetric partial map before a generator law is assumed. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} (p : Packets x) (M : BlockLaw)

private theorem dense_core_coe :
    DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
  (dense_collisionCore x).denseRange_val

private def chargeCutCore (U : Set Four) (hU : MeasurableSet U)
    (v : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨x.F.charge.P U v, by
    obtain ⟨N, D, hE, hN⟩ := v.property
    exact ⟨N, D, charge_cut_energy hU hE, charge_cut_count hU hN⟩⟩

private theorem collisionCoreElement_chargeCut (U : Set Four) (hU : MeasurableSet U)
    (u v : collisionCoreSubmodule x) :
    collisionCoreElement p M (chargeCutCore U hU u) v =
      collisionCoreElement p M u (chargeCutCore U hU v) := by
  obtain ⟨N, _, _, hu⟩ := u.property
  obtain ⟨K, _, _, hv⟩ := v.property
  let L := max N K
  have huL : finiteCount x L u := (finiteCount_iff L _).mpr fun n hn =>
    (finiteCount_iff N _).mp hu n ((le_max_left N K).trans_lt hn)
  have hvL : finiteCount x L v := (finiteCount_iff L _).mpr fun n hn =>
    (finiteCount_iff K _).mp hv n ((le_max_right N K).trans_lt hn)
  rw [collisionCoreElement_eq p M _ _ (charge_cut_count hU huL) hvL,
    collisionCoreElement_eq p M _ _ huL (charge_cut_count hU hvL)]
  exact liftElement_event p M L hU u v

def energyCutCore (D : ℝ) (v : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  chargeCutCore (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) v

theorem energyCutCore_coe (D : ℝ) (v : collisionCoreSubmodule x) :
    (energyCutCore D v : x.H.E) = x.F.energy.P (Iic D) v := by
  rw [x.F.totalEnergy _ measurableSet_Iic]
  rfl

theorem energyCutCore_mem (D : ℝ) (v : collisionCoreSubmodule x) :
    boundedEnergy x D (energyCutCore D v) := by
  unfold boundedEnergy
  rw [energyCutCore_coe]
  simpa only [inter_self, mul_apply_eq_comp] using
    (DFunLike.congr_fun (x.F.energy.inter (Iic D) (Iic D)
      measurableSet_Iic measurableSet_Iic) (v : x.H.E)).symm

theorem collisionCoreElement_energyCut (D : ℝ) (u v : collisionCoreSubmodule x) :
    collisionCoreElement p M (energyCutCore D u) v =
      collisionCoreElement p M u (energyCutCore D v) :=
  collisionCoreElement_chargeCut p M _ _ u v

/-- A quantitative core pairing bound at a named lab-energy cut.
The test column has unrestricted finite occupation at this energy. -/
def CollisionLiftBoundAt (D C : ℝ) : Prop :=
  ∀ N (u v : collisionCoreSubmodule x),
    boundedEnergy x D u → boundedEnergy x D v → finiteCount x N u →
    ‖collisionCoreElement p M u v‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖

/-- At each fixed energy, a constant bounds the canonical columns on
upper-count pieces after division by `N + 1`. -/
def CollisionLiftCountBound : Prop :=
  ∀ D : ℝ, ∃ C : ℝ, 0 ≤ C ∧ CollisionLiftBoundAt p M D C

variable {p M}

private theorem collisionCoreElement_bound (D : ℝ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ n (u v : collisionCoreSubmodule x),
      boundedEnergy x D u → boundedEnergy x D v → finiteCount x n u →
      ‖collisionCoreElement p M u v‖ ≤ C * ((n : ℝ) + 1) * ‖u‖ * ‖v‖)
    (u v : collisionCoreSubmodule x) (huD : boundedEnergy x D u) (huN : finiteCount x N u) :
    ‖collisionCoreElement p M u v‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  have hu : energyCutCore D u = u := Subtype.ext ((energyCutCore_coe D u).trans huD)
  rw [← hu, collisionCoreElement_energyCut, hu]
  have hv : ‖energyCutCore D v‖ ≤ ‖v‖ := by
    change ‖(energyCutCore D v : x.H.E)‖ ≤ ‖(v : x.H.E)‖
    rw [energyCutCore_coe]
    exact (Recognition.fromSpectral x.F.energy).toEvents.contract measurableSet_Iic v
  exact (hlocal N u _ huD (energyCutCore_mem D v) huN).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))

private theorem bounded_collisionCoreForm (hs : SymmetricBlocks M) (hi : CollisionLiftIntegrable p M)
    (hb : CollisionLiftCountBound p M) (u : collisionCoreSubmodule x) :
    ∃ C : ℝ, ∀ v, ‖collisionCoreForm p M hs hi u v‖ ≤ C * ‖v‖ := by
  obtain ⟨N, D, huD, huN⟩ := u.property
  obtain ⟨C, hC, hlocal⟩ := hb D
  exact ⟨C * ((N : ℝ) + 1) * ‖u‖, fun v =>
    collisionCoreElement_bound D N hC hlocal u v huD huN⟩

/-- Riesz representation of the canonical lift on the collision core. -/
def collisionLiftCoreOperator (hs : SymmetricBlocks M) (hi : CollisionLiftIntegrable p M)
    (hb : CollisionLiftCountBound p M) : x.H.E →ₗ.[ℂ] x.H.E :=
  rieszCoreOperator dense_core_coe (collisionCoreForm p M hs hi) (bounded_collisionCoreForm hs hi hb)

@[simp] theorem collisionLiftCoreOperator_domain (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) :
    (collisionLiftCoreOperator hs hi hb).domain = collisionCoreSubmodule x := rfl

theorem collisionLiftCoreOperator_inner (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), collisionLiftCoreOperator hs hi hb u⟫_ℂ = collisionCoreElement p M u v :=
  rieszCoreOperator_inner dense_core_coe _ _ u v

theorem collisionLiftCoreOperator_symmetric (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) :
    (collisionLiftCoreOperator hs hi hb).IsFormalAdjoint (collisionLiftCoreOperator hs hi hb) :=
  rieszCoreOperator_symmetric dense_core_coe _ _ (collisionCoreElement_adjoint p hs)

theorem collisionLiftCoreOperator_norm_le_at (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    {D C : ℝ} (hC : 0 ≤ C) (hlocal : CollisionLiftBoundAt p M D C)
    (N : ℕ) (u : collisionCoreSubmodule x) (huD : boundedEnergy x D u) (huN : finiteCount x N u) :
    ‖collisionLiftCoreOperator hs hi hb u‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ :=
  rieszCoreOperator_norm_le dense_core_coe _ _ u _ (by positivity) fun v =>
    collisionCoreElement_bound D N hC hlocal u v huD huN

theorem collisionLiftCoreOperator_norm_le (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (u : collisionCoreSubmodule x),
      boundedEnergy x D u → finiteCount x N u →
      ‖collisionLiftCoreOperator hs hi hb u‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ := by
  obtain ⟨C, hC, hlocal⟩ := hb D
  exact ⟨C, hC, fun N u huD huN =>
    collisionLiftCoreOperator_norm_le_at hs hi hb hC hlocal N u huD huN⟩

theorem collisionLiftCoreOperator_energy (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    (D : ℝ) (u : collisionCoreSubmodule x) (hu : boundedEnergy x D u) :
    boundedEnergy x D (collisionLiftCoreOperator hs hi hb u) := by
  let T := collisionLiftCoreOperator hs hi hb
  let P := x.F.energy.P (Iic D)
  have he : energyCutCore D u = u := Subtype.ext ((energyCutCore_coe D u).trans hu)
  change P (T u) = T u
  apply (dense_core_coe (x := x)).eq_of_inner_right ℂ
  intro v
  change ⟪(v : x.H.E), P (T u)⟫_ℂ = ⟪(v : x.H.E), T u⟫_ℂ
  calc
    _ = ⟪(energyCutCore D v : x.H.E), T u⟫_ℂ := by
      rw [energyCutCore_coe, ← ContinuousLinearMap.adjoint_inner_right,
        (x.F.energy.symm _ measurableSet_Iic).adjoint_eq]
    _ = collisionCoreElement p M u (energyCutCore D v) :=
      collisionLiftCoreOperator_inner hs hi hb _ _
    _ = collisionCoreElement p M u v := by rw [← collisionCoreElement_energyCut, he]
    _ = _ := (collisionLiftCoreOperator_inner hs hi hb _ _).symm

theorem numberCutCore_mem (b : ℝ) (w : collisionCoreSubmodule x) :
    x.F.number.P (Ioi b) w ∈ collisionCoreSubmodule x := by
  obtain ⟨N, D, hwD, hwN⟩ := w.property
  refine ⟨N, D, (boundedEnergy_iff D _).mpr ?_, (finiteCount_iff N _).mpr ?_⟩
  · intro n
    filter_upwards [x.F.count (Ioi b) measurableSet_Ioi n w, (boundedEnergy_iff D _).mp hwD n]
      with k hk hD hhigh
    rw [hk, hD hhigh, ite_self]
  · intro n hn
    filter_upwards [x.F.count (Ioi b) measurableSet_Ioi n w, (finiteCount_iff N _).mp hwN n hn]
      with k hk hN
    simpa only [hN, Pi.zero_apply, ite_self] using hk

theorem collisionLiftCoreOperator_count_of_upper_step (hs : SymmetricBlocks M)
    (hstep : ∀ r s, r + 1 < s → M r s = 0)
    (hi : CollisionLiftIntegrable p M)
    (hb : CollisionLiftCountBound p M) {N : ℕ}
    (u : collisionCoreSubmodule x) (hu : finiteCount x N u) :
    finiteCount x (N + 1) (collisionLiftCoreOperator hs hi hb u) := by
  let T := collisionLiftCoreOperator hs hi hb
  let y := T u
  let b : ℝ := ((N + 1 : ℕ) : ℝ)
  let Q := x.F.number.P (Ioi b)
  have hzero : Q y = 0 := by
    apply (dense_core_coe (x := x)).eq_zero_of_inner_right ℂ
    intro v
    let w : collisionCoreSubmodule x := ⟨Q v, numberCutCore_mem b v⟩
    obtain ⟨K, _, _, hw⟩ := w.property
    let L := max N K
    have huL : finiteCount x L u := (finiteCount_iff L _).mpr fun n hn =>
      (finiteCount_iff N _).mp hu n ((le_max_left N K).trans_lt hn)
    have hwL : finiteCount x L w := (finiteCount_iff L _).mpr fun n hn =>
      (finiteCount_iff K _).mp hw n ((le_max_right N K).trans_lt hn)
    have hwlow (n : ℕ) (hn : n ≤ N + 1) : x.F.wave n w =ᵐ[volume] 0 := by
      have hn' : ¬ (n : ℝ) ∈ Ioi b := by simpa only [b, Set.mem_Ioi, not_lt, Nat.cast_le] using hn
      change ∀ᵐ k ∂volume, x.F.wave n (Q v) k = (0 : Spins n → ℂ)
      simpa only [Q, hn', ite_false] using x.F.count (Ioi b) measurableSet_Ioi n v
    change ⟪(v : x.H.E), Q y⟫_ℂ = 0
    calc
      _ = ⟪(w : x.H.E), y⟫_ℂ := by
        change ⟪(v : x.H.E), Q y⟫_ℂ = ⟪Q v, y⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, (x.F.number.symm _ measurableSet_Ioi).adjoint_eq]
      _ = collisionCoreElement p M u w :=
        collisionLiftCoreOperator_inner _ hi hb _ _
      _ = liftElement p M L u w :=
        collisionCoreElement_eq p _ _ _ huL hwL
      _ = 0 := liftElement_upper_count_zero p M hstep N L hu hwlow
  apply (finiteCount_iff (N + 1) y).mpr
  intro n hn
  have hn' : (n : ℝ) ∈ Ioi b := by
    change (((N + 1 : ℕ) : ℝ)) < (n : ℝ)
    exact_mod_cast hn
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hz : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa using S.wave_smul n 0 (0 : x.H.E)
  have hQ : x.F.wave n (Q y) =ᵐ[volume] x.F.wave n y := by
    change ∀ᵐ k ∂volume, x.F.wave n (Q y) k = x.F.wave n y k
    simpa only [Q, hn', ite_true] using x.F.count (Ioi b) measurableSet_Ioi n y
  rw [hzero] at hQ
  exact hQ.symm.trans hz

/-- The signed pair-and-mark prescription increases upper occupation by
at most one on the pre-closure collision core. -/
theorem signedCollisionLiftCoreOperator_count (A : CollisionData)
    (hi : CollisionLiftIntegrable p (prescribedBlock A c false))
    (hb : CollisionLiftCountBound p (prescribedBlock A c false)) {N : ℕ}
    (u : collisionCoreSubmodule x) (hu : finiteCount x N u) :
    finiteCount x (N + 1) (collisionLiftCoreOperator (symmetric_prescription A c false) hi hb u) :=
  collisionLiftCoreOperator_count_of_upper_step (symmetric_prescription A c false)
    (prescribed_false_upper_count c A) hi hb u hu

private def collisionEnergySpace (x : Realized c) (D : ℝ) : Submodule ℂ x.H.E :=
  (x.F.energy.P (Iic D) - 1).ker

private theorem mem_collisionEnergySpace (D : ℝ) (v : x.H.E) :
    v ∈ collisionEnergySpace x D ↔ boundedEnergy x D v := by
  change x.F.energy.P (Iic D) v - v = 0 ↔ x.F.energy.P (Iic D) v = v
  exact sub_eq_zero

private theorem isClosed_collisionEnergySpace (D : ℝ) :
    IsClosed (collisionEnergySpace x D : Set x.H.E) := by
  change IsClosed {v | x.F.energy.P (Iic D) v - v = 0}
  exact isClosed_eq ((x.F.energy.P (Iic D)).continuous.sub continuous_id) continuous_const

private def collisionEnergyCore (x : Realized c) (D : ℝ) :
    Submodule ℂ (collisionEnergySpace x D) :=
  (collisionCoreSubmodule x).comap (collisionEnergySpace x D).subtype

private theorem dense_collisionEnergySpace :
    Dense (⋃ D : ℝ, (collisionEnergySpace x D : Set x.H.E)) := by
  apply (dense_collisionCore x).mono
  rintro v ⟨_, D, hD, _⟩
  exact mem_iUnion.mpr ⟨D, (mem_collisionEnergySpace D v).mpr hD⟩

private theorem dense_collisionEnergyCore (D : ℝ) :
    Dense (collisionEnergyCore x D : Set (collisionEnergySpace x D)) := by
  let P := x.F.energy.P (Iic D)
  have hP (v : x.H.E) : P v ∈ collisionEnergySpace x D := by
    apply (mem_collisionEnergySpace D (P v)).mpr
    change P (P v) = P v
    simpa only [P, inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (x.F.energy.inter (Iic D) (Iic D)
        measurableSet_Iic measurableSet_Iic) v).symm
  let project (v : x.H.E) : collisionEnergySpace x D := ⟨P v, hP v⟩
  have hp : Continuous project := P.continuous.subtype_mk hP
  have hmaps : collisionCore x ⊆ project ⁻¹' closure (collisionEnergyCore x D : Set _) := by
    intro v hv
    apply subset_closure
    change P v ∈ collisionCoreSubmodule x
    rw [show P v = (energyCutCore D ⟨v, hv⟩ : x.H.E) from (energyCutCore_coe D ⟨v, hv⟩).symm]
    exact (energyCutCore D ⟨v, hv⟩).property
  intro v
  have hv := closure_minimal hmaps (isClosed_closure.preimage hp) (dense_collisionCore x (v : x.H.E))
  change project (v : x.H.E) ∈ closure (collisionEnergyCore x D : Set _) at hv
  have he : project (v : x.H.E) = v := by
    apply Subtype.ext
    change boundedEnergy x D v
    exact (mem_collisionEnergySpace D (v : x.H.E)).mp v.property
  exact he ▸ hv

theorem collisionLiftCoreOperator_selfAdjoint_of_upper_step (hs : SymmetricBlocks M)
    (hstep : ∀ r s, r + 1 < s → M r s = 0)
    (hi : CollisionLiftIntegrable p M)
    (hb : CollisionLiftCountBound p M) :
    IsSelfAdjoint (collisionLiftCoreOperator hs hi hb).closure := by
  let T := collisionLiftCoreOperator hs hi hb
  let space := collisionEnergySpace x
  let core := collisionEnergyCore x
  let incl (D : ℝ) : core D →ₗ[ℂ] T.domain :=
    LinearMap.codRestrict T.domain ((space D).subtype.comp (core D).subtype) fun v => v.property
  have hvD (D : ℝ) (v : core D) : boundedEnergy x D (incl D v) :=
    (mem_collisionEnergySpace D _).mp (v : space D).property
  have hvN (D : ℝ) (v : core D) : ∃ n, finiteCount x n (incl D v) := by
    obtain ⟨n, _, _, hn⟩ := (incl D v).property
    exact ⟨n, hn⟩
  let localOut (D : ℝ) : core D →ₗ[ℂ] space D :=
    LinearMap.codRestrict (space D) (T.toFun.comp (incl D)) fun v =>
      (mem_collisionEnergySpace D _).mpr (collisionLiftCoreOperator_energy hs hi hb D _ (hvD D v))
  let action (D : ℝ) : core D →ₗ[ℂ] core D :=
    LinearMap.codRestrict (core D) (localOut D) fun v => by
      obtain ⟨n, hn⟩ := hvN D v
      exact ⟨n + 1, D, (mem_collisionEnergySpace D _).mp (localOut D v).property,
        collisionLiftCoreOperator_count_of_upper_step hs hstep hi hb (incl D v) hn⟩
  choose C hC hnorm using collisionLiftCoreOperator_norm_le hs hi hb
  refine isSelfAdjoint_closure_of_local_count_bounds T (dense_collisionCore x)
    (collisionLiftCoreOperator_symmetric hs hi hb) space isClosed_collisionEnergySpace
    dense_collisionEnergySpace core action dense_collisionEnergyCore
    (fun D v => T.mem_graph (incl D v)) (fun D n v => finiteCount x n (incl D v)) hvN C hC ?_
  intro D n v hn
  exact ⟨collisionLiftCoreOperator_count_of_upper_step hs hstep hi hb (incl D v) hn,
    hnorm D n (incl D v) (hvD D v) hn⟩

/-- The canonical signed lift has a self-adjoint closure given absolute
integrability of its nested spectator integrals and the fixed-energy
upper-count matrix-element estimate. -/
theorem signedCollisionLiftCoreOperator_selfAdjoint (A : CollisionData)
    (hi : CollisionLiftIntegrable p (prescribedBlock A c false))
    (hb : CollisionLiftCountBound p (prescribedBlock A c false)) :
    IsSelfAdjoint (collisionLiftCoreOperator (symmetric_prescription A c false) hi hb).closure :=
  collisionLiftCoreOperator_selfAdjoint_of_upper_step (symmetric_prescription A c false)
    (prescribed_false_upper_count c A) hi hb

end QG.Scalar.Scattering
