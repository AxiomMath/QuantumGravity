import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator
import QG.Boson.Coordinates

/-! Linearity of the canonical spectator lift on the collision core. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private def liftSectors (x : Realized c) : Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem spectator_congr_wave (f : ℂ → ℂ → ℂ) (hf : ∀ a b j : ℂ, j * f a b = f (j * a) (j * b))
    {r n : ℕ} (u v w : x.H.E)
    (h : x.F.wave (r + n) u =ᵐ[volume] fun k a => f (x.F.wave (r + n) v k a) (x.F.wave (r + n) w k a))
    (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell r ∂volume,
      spectator (r := r) x u k i p = fun a => f (spectator x v k i p a) (spectator x w k i p a) := by
  let wave (v : x.H.E) := x.F.wave (r + n) v
  have hp : ∀ᵐ z : Shell r × Shell n ∂(volume : Measure (Shell r)).prod volume,
      wave u (Fin.append z.1 z.2) =
        fun a => f (wave v (Fin.append z.1 z.2) a) (wave w (Fin.append z.1 z.2) a) :=
    (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae h
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hp)] with k hk
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk] with p hp
  funext a
  change (jac c p : ℂ) * wave u (Fin.append (c.hbar⁻¹ • p) k) (Fin.append a i) =
    f ((jac c p : ℂ) * wave v (Fin.append (c.hbar⁻¹ • p) k) (Fin.append a i))
      ((jac c p : ℂ) * wave w (Fin.append (c.hbar⁻¹ • p) k) (Fin.append a i))
  exact (congrArg (fun g : Spins (r + n) → ℂ => (jac c p : ℂ) * g (Fin.append a i)) hp).trans
    (hf _ _ _)

private theorem spectator_add {r n : ℕ} (u v : x.H.E) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x (u + v) k i =ᵐ[volume]
      spectator x u k i + spectator x v k i :=
  spectator_congr_wave (· + ·) (fun _ _ _ => mul_add _ _ _) _ u v ((liftSectors x).wave_add (r + n) u v) i

private theorem spectator_smul {r n : ℕ} (a : ℂ) (u : x.H.E) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x (a • u) k i =ᵐ[volume]
      a • spectator x u k i :=
  spectator_congr_wave (fun v _ => a * v) (fun _ _ _ => by ring) _ u u
    ((liftSectors x).wave_smul (r + n) a u) i

def spectatorColumn (M : BlockLaw) (r s n : ℕ)
    (u v : x.H.E) (i : Spins n) (k : Shell n) (z : Shell r × Shell s) : ℂ :=
  contraction (M r s) (spectator x u k i) (spectator x v k i) z

/-- The two absolute-integrability premises for exchanging addition with the
nested spectator integrals on the collision core. -/
def CollisionLiftIntegrable (p : Packets x) (M : BlockLaw) : Prop :=
  ∀ r s n, 2 ≤ r → 2 ≤ s → ∀ (u v : collisionCoreSubmodule x) (i : Spins n),
    (∀ᵐ k : Shell n ∂volume, Integrable (spectatorColumn (x := x) M r s n u v i k) (p.measure r s)) ∧
    Integrable (fun k => ∫ z, spectatorColumn (x := x) M r s n u v i k z ∂p.measure r s)

private theorem lifted_add_left (p : Packets x) (M : BlockLaw) (hi : CollisionLiftIntegrable p M)
    (r s n : ℕ) (u v w : collisionCoreSubmodule x) :
    lifted p M r s n (u + v : collisionCoreSubmodule x) w =
      lifted p M r s n u w + lifted p M r s n v w := by
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · obtain ⟨hL, _⟩ := ae_shell_projections (p.coarea r s hrs.1 hrs.2)
      (local_marginals (p.coarea r s hrs.1 hrs.2))
    simp only [lifted, ite_eq_left hrs, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let f (u : collisionCoreSubmodule x) := spectatorColumn (x := x) M r s n u w i
    change (∫ k, ∫ z, f (u + v) k z ∂p.measure r s) =
      (∫ k, ∫ z, f u k z ∂p.measure r s) + (∫ k, ∫ z, f v k z ∂p.measure r s)
    rw [← integral_add (hi r s n hrs.1 hrs.2 u w i).2 (hi r s n hrs.1 hrs.2 v w i).2]
    apply integral_congr_ae
    filter_upwards [spectator_add (r := r) (u : x.H.E) v i,
      (hi r s n hrs.1 hrs.2 u w i).1, (hi r s n hrs.1 hrs.2 v w i).1] with k hk hu hv
    change (∫ z, f (u + v) k z ∂p.measure r s) =
      (∫ z, f u k z ∂p.measure r s) + (∫ z, f v k z ∂p.measure r s)
    rw [← integral_add hu hv]
    apply integral_congr_ae
    filter_upwards [hL.ae hk] with z hz
    simp only [f, spectatorColumn, contraction, Submodule.coe_add, hz, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  · simp [lifted, hrs]

private theorem lifted_smul_left (p : Packets x) (M : BlockLaw)
    (r s n : ℕ) (a : ℂ) (u v : collisionCoreSubmodule x) :
    lifted p M r s n (a • u : collisionCoreSubmodule x) v =
      a * lifted p M r s n u v := by
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · obtain ⟨hL, _⟩ := ae_shell_projections (p.coarea r s hrs.1 hrs.2)
      (local_marginals (p.coarea r s hrs.1 hrs.2))
    simp only [lifted, ite_eq_left hrs]
    rw [mul_left_comm a, Finset.mul_sum _ _ a]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let f (u : collisionCoreSubmodule x) := spectatorColumn (x := x) M r s n u v i
    change (∫ k, ∫ z, f (a • u) k z ∂p.measure r s) = a * (∫ k, ∫ z, f u k z ∂p.measure r s)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [spectator_smul (r := r) a (u : x.H.E) i] with k hk
    change (∫ z, f (a • u) k z ∂p.measure r s) = a * (∫ z, f u k z ∂p.measure r s)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hL.ae hk] with z hz
    simp only [f, spectatorColumn, contraction, Submodule.coe_smul, hz, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [lifted, hrs]

private theorem core_le_cutoffs (u v w : collisionCoreSubmodule x) :
    ∃ N : ℕ, finiteCount x N u ∧ finiteCount x N v ∧ finiteCount x N w := by
  obtain ⟨Nu, _, _, hu⟩ := u.property
  obtain ⟨Nv, _, _, hv⟩ := v.property
  obtain ⟨Nw, _, _, hw⟩ := w.property
  refine ⟨max (max Nu Nv) Nw, ?_, ?_, ?_⟩
  all_goals
    apply (finiteCount_iff _ _).mpr
    intro n hn
    first
    | exact (finiteCount_iff _ _).mp hu n (by omega)
    | exact (finiteCount_iff _ _).mp hv n (by omega)
    | exact (finiteCount_iff _ _).mp hw n (by omega)

private theorem collisionCoreElement_add_left (p : Packets x) (M : BlockLaw)
    (hi : CollisionLiftIntegrable p M) (u v w : collisionCoreSubmodule x) :
    collisionCoreElement p M (u + v) w =
      collisionCoreElement p M u w + collisionCoreElement p M v w := by
  obtain ⟨N, hu, hv, hw⟩ := core_le_cutoffs u v w
  have huv : finiteCount x N (u + v : collisionCoreSubmodule x) := by
    change x.F.number.P _ ((u : x.H.E) + (v : x.H.E)) = (u : x.H.E) + (v : x.H.E)
    rw [map_add, hu, hv]
  simp only [collisionCoreElement_eq p M _ _ huv hw, collisionCoreElement_eq p M _ _ hu hw,
    collisionCoreElement_eq p M _ _ hv hw]
  simp only [liftElement, lifted_add_left p M hi, Finset.sum_add_distrib]

private theorem collisionCoreElement_smul_left (p : Packets x) (M : BlockLaw)
    (a : ℂ) (u v : collisionCoreSubmodule x) :
    collisionCoreElement p M (a • u) v = a * collisionCoreElement p M u v := by
  obtain ⟨N, hu, hv, _⟩ := core_le_cutoffs u v v
  have hau : finiteCount x N (a • u : collisionCoreSubmodule x) := by
    change x.F.number.P _ (a • (u : x.H.E)) = a • (u : x.H.E)
    rw [map_smul, hu]
  simp only [collisionCoreElement_eq p M _ _ hau hv, collisionCoreElement_eq p M _ _ hu hv]
  simp only [liftElement, lifted_smul_left, Finset.mul_sum]

/-- The stable finite lift is sesquilinear when its spectator integrals are
absolutely integrable. Symmetry comes from the prescribed block adjoints. -/
def collisionCoreForm (p : Packets x) (M : BlockLaw) (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u := {
    toFun := collisionCoreElement p M u
    map_add' v w := by
      rw [collisionCoreElement_adjoint p hs (v + w) u,
        collisionCoreElement_add_left p M hi, map_add,
        collisionCoreElement_adjoint p hs v u, collisionCoreElement_adjoint p hs w u]
    map_smul' a v := by
      rw [collisionCoreElement_adjoint p hs (a • v) u, collisionCoreElement_smul_left,
        map_mul, collisionCoreElement_adjoint p hs v u]
      rfl }
  map_add' u v := LinearMap.ext fun w => collisionCoreElement_add_left p M hi u v w
  map_smul' a u := LinearMap.ext fun v => collisionCoreElement_smul_left p M a u v

theorem collisionCoreForm_apply (p : Packets x) (M : BlockLaw) (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (u v : collisionCoreSubmodule x) :
    collisionCoreForm p M hs hi u v = collisionCoreElement p M u v := rfl

end QG.Scalar.Scattering
