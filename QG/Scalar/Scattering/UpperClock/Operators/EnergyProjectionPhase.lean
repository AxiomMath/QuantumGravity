import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator
import QG.Spectral.Continuous
import QG.Spectral.Calculus
import QG.Spectral.Perturbation

/-! The collision phase on a physical energy projection and its graph core. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical QG.Spectral

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem energyProjection_idempotent (x : Realized c) (E : Set ℝ)
    (hE : MeasurableSet E) : x.F.energy.P E * x.F.energy.P E = x.F.energy.P E := by
  rw [← x.F.energy.inter E E hE hE, inter_self]

theorem energyProjection_graph {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) {u w : x.H.E} (hw : Graph x.K.operator u w) :
    Graph x.K.operator (x.F.energy.P E u) (x.F.energy.P E w) := by
  rw [x.F.totalEnergy _ hE]
  exact generator_charge g (measurable_fst hE) hw

theorem energyProjectionPhase_commute {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (t : ℝ) (v : x.H.E) :
    x.F.energy.P E (collisionUnitary x t v) = collisionUnitary x t (x.F.energy.P E v) :=
  (collision_energy g t E hE v).symm

def energyProjectionPhaseOp (x : Realized c) (E : Set ℝ) (t : ℝ) : Op x.H :=
  1 - x.F.energy.P E + unitaryOp (collisionUnitary x t) * x.F.energy.P E

theorem energyProjectionPhaseOp_apply (E : Set ℝ) (t : ℝ) (v : x.H.E) :
    energyProjectionPhaseOp x E t v = v - x.F.energy.P E v + collisionUnitary x t (x.F.energy.P E v) := rfl

theorem energyProjectionPhaseOp_low {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (t : ℝ) (v : x.H.E) : x.F.energy.P E (energyProjectionPhaseOp x E t v) =
      collisionUnitary x t (x.F.energy.P E v) := by
  have hp (z : x.H.E) : x.F.energy.P E (x.F.energy.P E z) = x.F.energy.P E z :=
    DFunLike.congr_fun (energyProjection_idempotent x E hE) z
  rw [energyProjectionPhaseOp_apply, map_add, map_sub, hp, sub_self, zero_add,
    energyProjectionPhase_commute g E hE, hp]

theorem energyProjectionPhaseOp_group {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (t s : ℝ) (v : x.H.E) : energyProjectionPhaseOp x E t (energyProjectionPhaseOp x E s v) =
      energyProjectionPhaseOp x E (t+s) v := by
  rw [energyProjectionPhaseOp_apply, energyProjectionPhaseOp_low g E hE,
    energyProjectionPhaseOp_apply E s, add_sub_cancel_right, energyProjectionPhaseOp_apply,
    collisionUnitary_apply, collisionUnitary_apply, collisionUnitary_apply, collision_add]

theorem energyProjectionPhaseOp_zero (E : Set ℝ) (u : x.H.E) :
    energyProjectionPhaseOp x E 0 u = u := by
  rw [energyProjectionPhaseOp_apply]
  change u - x.F.energy.P E u + x.K.bounded (wave 0) (x.F.energy.P E u) = u
  rw [waveZero, boundedOne, sub_add_cancel]

/-- Restrict a unitary to a reducing orthogonal projection, with the
identity on the orthogonal complement. -/
def projectedUnitary {H : Hilbert} (P : Op H) (hP : P * P = P)
    (hPa : P.adjoint = P) (U : Unitary H H)
    (hU : ∀ v, P (U v) = U (P v)) : Unitary H H := by
  let Q : Op H := 1 - P
  let L : Op H := Q + unitaryOp U * P
  have hp (z : H.E) : P (P z) = P z := DFunLike.congr_fun hP z
  have hzero (z : H.E) : P (Q z) = 0 := by
    change P (z - P z) = 0
    rw [map_sub, hp, sub_self]
  have hpU (z : H.E) : P (U (P z)) = U (P z) := by rw [hU, hp]
  have cross₁ (u : H.E) {v : H.E} (hv : P v = v) : ⟪Q u, v⟫_ℂ = 0 := by
    calc
      ⟪Q u, v⟫_ℂ = ⟪Q u, P v⟫_ℂ := by rw [hv]
      _ = 0 := by rw [← P.adjoint_inner_left, hPa, hzero, inner_zero_left]
  have cross₂ {u : H.E} (hu : P u = u) (v : H.E) : ⟪u, Q v⟫_ℂ = 0 := by
    calc
      ⟪u, Q v⟫_ℂ = ⟪P u, Q v⟫_ℂ := by rw [hu]
      _ = 0 := by rw [← P.adjoint_inner_right, hPa, hzero, inner_zero_right]
  let I := L.toLinearMap.isometryOfInner (fun u v => by
    change ⟪Q u + U (P u), Q v + U (P v)⟫_ℂ = _
    rw [inner_add_left, inner_add_right, inner_add_right, cross₁ u (hpU v),
      cross₂ (hpU u) v, add_zero, zero_add, U.inner_map_map]
    have he (z : H.E) : Q z + P z = z := sub_add_cancel z _
    conv_rhs => rw [← he u, ← he v]
    rw [inner_add_left, inner_add_right, inner_add_right, cross₁ u (hp v),
      cross₂ (hp u) v, add_zero, zero_add])
  refine LinearIsometryEquiv.ofSurjective I fun u => ⟨Q u + U.symm (P u), ?_⟩
  have hinv : P (U.symm (P u)) = U.symm (P u) := by
    apply U.injective
    rw [← hU, U.apply_symm_apply, hp]
  change (Q u + U.symm (P u)) - P (Q u + U.symm (P u)) +
    U (P (Q u + U.symm (P u))) = u
  rw [map_add, hzero, hinv, zero_add, add_sub_cancel_right, U.apply_symm_apply]
  exact sub_add_cancel _ _

theorem projectedUnitary_apply {H : Hilbert} (P : Op H) (hp : P * P = P)
    (ha : P.adjoint = P) (U : Unitary H H) (hU : ∀ v, P (U v) = U (P v))
    (v : H.E) : projectedUnitary P hp ha U hU v = v - P v + U (P v) := rfl

def energyProjectionPhase {full : Bool} (g : GeneratorLaw p A full) (E : Set ℝ)
    (hE : MeasurableSet E) (t : ℝ) : Unitary x.H x.H :=
  projectedUnitary _ (energyProjection_idempotent x E hE) (x.F.energy.symm E hE)
    (collisionUnitary x t) (energyProjectionPhase_commute g E hE t)

theorem energyProjectionPhase_apply {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (t : ℝ) (v : x.H.E) : energyProjectionPhase g E hE t v = energyProjectionPhaseOp x E t v := rfl

theorem energyProjectionPhase_continuous {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (v : x.H.E) : Continuous fun t : ℝ => energyProjectionPhase g E hE t v := by
  simp only [energyProjectionPhase_apply, energyProjectionPhaseOp_apply]
  apply continuous_const.add
  exact continuousBoundedOrbit x.K (x.F.energy.P E v) (f := wave)
    (by unfold Function.uncurry wave; fun_prop) zero_le_one fun t e => (waveNorm t e).le

theorem energyProjectionPhase_graph {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (q : ℝ) (hq : q ≠ 0) {S : Spectrum x.H}
    (hS : Stone S (fun s => energyProjectionPhase g E hE (q*s))) {u y : x.H.E} :
    Graph S.operator u y ↔ ∃ z, Graph x.K.operator (x.F.energy.P E u) z ∧ y = q • z := by
  let P := x.F.energy.P E
  have hc : Stone x.K (collisionUnitary x) := stoneOfGroup x.K (fun _ _ => rfl)
  constructor
  · intro hy
    have hd := (hS.2 _ _).mpr hy
    have hs := hd.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_mul q⁻¹) (mul_zero _).symm
    have he (t : ℝ) : q * (q⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    simp only [energyProjectionPhase_apply, energyProjectionPhaseOp_apply, mul_one] at hs
    have hR := hs.sub (hasDerivAt_const 0 (u - P u))
    have hR' : HasDerivAt (fun t => collisionUnitary x t (P u))
        (Complex.I • (q⁻¹ • y)) 0 := by
      simpa only [Function.comp_def, Pi.sub_def, P, he, add_sub_cancel_left, sub_zero,
        smul_comm q⁻¹ Complex.I] using hR
    refine ⟨q⁻¹ • y, (hc.2 _ _).mp hR', ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
  · rintro ⟨z, hz, rfl⟩
    apply (hS.2 _ _).mp
    have hd := (hc.2 _ _).mpr hz
    have hs := hd.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_mul q) (mul_zero _).symm
    have hR := (hasDerivAt_const 0 (u - P u)).add hs
    simpa only [Function.comp_def, Pi.add_def, P, energyProjectionPhase_apply,
      energyProjectionPhaseOp_apply, mul_one, zero_add,
      smul_comm q Complex.I] using hR

theorem energyProjectionPhase_graphCore {full : Bool} (g : GeneratorLaw p A full)
    (E : Set ℝ) (hE : MeasurableSet E) (q : ℝ) (hq : q ≠ 0) {S : Spectrum x.H}
    (hS : Stone S (fun s => energyProjectionPhase g E hE (q*s))) :
    IsGraphCore S.operator (collisionCore x) := by
  let P := x.F.energy.P E
  have hp (v : x.H.E) : P (P v) = P v := DFunLike.congr_fun (energyProjection_idempotent x E hE) v
  have hPcore (v : x.H.E) (hv : v ∈ collisionCore x) : P v ∈ collisionCore x := by
    obtain ⟨n, b, hb, hn⟩ := hv
    have hcomm : Commute (x.F.energy.P (Iic b)) P := by
      change Commute (x.F.energy.P (Iic b)) (x.F.energy.P E)
      rw [Commute, SemiconjBy, ← x.F.energy.inter _ _ measurableSet_Iic hE,
        ← x.F.energy.inter _ _ hE measurableSet_Iic, inter_comm]
    refine ⟨n,b, ?_, ?_⟩
    · change x.F.energy.P (Iic b) (P v) = P v
      exact (DFunLike.congr_fun hcomm.eq v).trans (congrArg P hb)
    · change finiteCount x n (x.F.energy.P E v)
      rw [x.F.totalEnergy _ hE]
      exact charge_cut_count (measurable_fst hE) hn
  intro u y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (energyProjectionPhase_graph g E hE q hq hS).mp hy
    obtain ⟨ab, hab, hl⟩ := mem_closure_iff_seq_limit.mp ((g.2.2.1 _ _).mp hz)
    let a (n : ℕ) := (ab n).1
    let b (n : ℕ) := (ab n).2
    have ha : Tendsto a atTop (𝓝 (P u)) := hl.fst_nhds
    have hb : Tendsto b atTop (𝓝 z) := hl.snd_nhds
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_collisionCore x u)
    let u' (n : ℕ) := P (a n) + (v n - P (v n))
    let y' (n : ℕ) := q • P (b n)
    have hP (t : x.H.E) : P (t - P t) = 0 := by rw [map_sub, hp, sub_self]
    have hg' (n : ℕ) : Graph S.operator (u' n) (y' n) := by
      apply (energyProjectionPhase_graph g E hE q hq hS).mpr
      have he : P (u' n) = P (a n) := by
        change P (P (a n) + (v n - P (v n))) = P (a n)
        rw [map_add, hp, hP, add_zero]
      exact ⟨P (b n), he.symm ▸ energyProjection_graph g E hE (hab n).2, rfl⟩
    have hPu := (P.continuous.tendsto _).comp ha
    change Tendsto (fun n => P (a n)) atTop (𝓝 (P (P u))) at hPu
    rw [hp] at hPu
    have hu' := hPu.add (hlim.sub ((P.continuous.tendsto _).comp hlim))
    change Tendsto u' atTop (𝓝 (P u + (u - P u))) at hu'
    rw [add_comm, sub_add_cancel] at hu'
    have hPz : P z = z := QG.Spectral.graphUnique (by
      have hz' := energyProjection_graph g E hE hz
      change Graph x.K.operator (P (P u)) (P z) at hz'
      rwa [hp] at hz') hz
    have hy' := ((P.continuous.tendsto _).comp hb).const_smul q
    change Tendsto y' atTop (𝓝 (q • P z)) at hy'
    rw [hPz] at hy'
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => (u' n, y' n), fun n => ⟨?_, hg' n⟩,
      hu'.prodMk_nhds hy'⟩
    exact (collisionCoreSubmodule x).add_mem (hPcore _ (hab n).1)
      ((collisionCoreSubmodule x).sub_mem (hv n) (hPcore _ (hv n)))
  · intro hc
    exact graphMem.mpr (closure_minimal (fun z hz => graphMem.mp hz.2)
      (S.real id measurable_id).isClosed hc)

end QG.Scalar.Scattering
