import QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
import QG.Spectral.Continuous

/-! Strong free limits of the lower insertion from its physical core derivative. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass RadialGroup QG.Spectral
open Canonical.LowerClock (low gate gateCore gate_free_commute totalAction)
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

private theorem lowerClock_groups_tendsto {H : Hilbert} {ι : Type*} {l : Filter ι}
    (U : ι → ℝ → Unitary H H) (W : ℝ → Unitary H H)
    (S : ι → Spectrum H) (R : Spectrum H) (hS : ∀ i, Stone (S i) (U i))
    (hR : Stone R W) {D : Set H.E} (hD : IsGraphCore R.operator D)
    (ht : ∀ u ∈ D, ∀ y, Graph R.operator u y → ∃ z : ι → H.E,
      (∀ i, HasDerivAt (fun s => U i s u) (Complex.I • z i) 0) ∧
      Tendsto z l (𝓝 y)) (s : ℝ) (v : H.E) :
    Tendsto (fun i => U i s v) l (𝓝 (W s v)) := by
  have hres := (InverseAt.strong_iff_core (inverseAtI R) (fun i => inverseAtI (S i))
    (fun i => inverseAtI_norm (S i)) hD).mpr (by
      intro u hu y hy
      obtain ⟨z, hz, ht⟩ := ht u hu y hy
      exact ⟨fun _ => u, z, Eventually.of_forall fun i => ((hS i).2 _ _).mp (hz i),
        tendsto_const_nhds, ht⟩)
  have hw : Continuous (wave s) := by unfold wave; fun_prop
  rw [hR.1 s v]
  exact (boundedContinuousLimits hres hw (waveBB s) v).congr fun i => ((hS i).1 s v).symm

private theorem lowerClock_halfPhase_commute {full : Bool} (g : GeneratorLaw p A full)
    (B t : ℝ) (v : x.H.E) :
    low x B (collisionUnitary x t v) = collisionUnitary x t (low x B v) :=
  (collision_energy g t (Ioo 0 B) measurableSet_Ioo v).symm

private def lowerClock_halfPhaseOp (x : Realized c) (B t : ℝ) : Op x.H :=
  1 - low x B + unitaryOp (collisionUnitary x t) * low x B

private theorem lowerClock_halfPhaseOp_apply (B t : ℝ) (v : x.H.E) :
    lowerClock_halfPhaseOp x B t v = v - low x B v + collisionUnitary x t (low x B v) := rfl

private theorem lowerClock_halfPhaseOp_low {full : Bool} (g : GeneratorLaw p A full)
    (B t : ℝ) (v : x.H.E) : low x B (lowerClock_halfPhaseOp x B t v) =
      collisionUnitary x t (low x B v) := by
  have hp (z : x.H.E) : low x B (low x B z) = low x B z :=
    DFunLike.congr_fun (LowerClock.low_idempotent (x := x) B) z
  rw [lowerClock_halfPhaseOp_apply, map_add, map_sub, hp, sub_self, zero_add,
    lowerClock_halfPhase_commute g, hp]

private theorem lowerClock_halfPhaseOp_group {full : Bool} (g : GeneratorLaw p A full)
    (B t s : ℝ) (v : x.H.E) : lowerClock_halfPhaseOp x B t (lowerClock_halfPhaseOp x B s v) =
      lowerClock_halfPhaseOp x B (t+s) v := by
  rw [lowerClock_halfPhaseOp_apply, lowerClock_halfPhaseOp_low g,
    lowerClock_halfPhaseOp_apply B s, add_sub_cancel_right, lowerClock_halfPhaseOp_apply,
    collisionUnitary_apply, collisionUnitary_apply, collisionUnitary_apply, collision_add]

private theorem lowerClock_halfPhaseOp_zero (B : ℝ) (u : x.H.E) :
    lowerClock_halfPhaseOp x B 0 u = u := by
  rw [lowerClock_halfPhaseOp_apply]
  change u - low x B u + x.K.bounded (wave 0) (low x B u) = u
  rw [waveZero, boundedOne, sub_add_cancel]

private def lowerClock_halfPhase {full : Bool} (g : GeneratorLaw p A full) (B t : ℝ) :
    Unitary x.H x.H := by
  let P := low x B
  let Q : Op x.H := 1 - P
  let L := lowerClock_halfPhaseOp x B t
  have hp (z : x.H.E) : P (P z) = P z :=
    DFunLike.congr_fun (LowerClock.low_idempotent (x := x) B) z
  have hp' : P.adjoint = P := (LowerClock.low_isSelfAdjoint (x := x) B).adjoint_eq
  have hP QZ : P (Q QZ) = 0 := by change P (QZ - P QZ) = 0; rw [map_sub, hp, sub_self]
  have hpU (z : x.H.E) : P (collisionUnitary x t (P z)) = collisionUnitary x t (P z) := by
    rw [show P (collisionUnitary x t (P z)) = collisionUnitary x t (P (P z)) from
      lowerClock_halfPhase_commute g B t _, hp]
  have horth₁ (u v : x.H.E) : ⟪Q u, collisionUnitary x t (P v)⟫_ℂ = 0 := by
    rw [← hpU v, ← P.adjoint_inner_left, hp', hP, inner_zero_left]
  have horth₂ (u v : x.H.E) : ⟪collisionUnitary x t (P u), Q v⟫_ℂ = 0 := by
    rw [← hpU u, ← P.adjoint_inner_right, hp', hP, inner_zero_right]
  let I := L.toLinearMap.isometryOfInner (fun u v => by
    change ⟪Q u + collisionUnitary x t (P u), Q v + collisionUnitary x t (P v)⟫_ℂ = _
    rw [inner_add_left, inner_add_right, inner_add_right, horth₁, horth₂, add_zero, zero_add,
      (collisionUnitary x t).inner_map_map]
    have hzero₁ : ⟪Q u, P v⟫_ℂ = 0 := by
      rw [← P.adjoint_inner_left, hp', hP, inner_zero_left]
    have hzero₂ : ⟪P u, Q v⟫_ℂ = 0 := by
      rw [← P.adjoint_inner_right, hp', hP, inner_zero_right]
    have he (z : x.H.E) : Q z + P z = z := sub_add_cancel z _
    conv_rhs => rw [← he u, ← he v]
    rw [inner_add_left, inner_add_right, inner_add_right, hzero₁, hzero₂, add_zero, zero_add])
  refine LinearIsometryEquiv.ofSurjective I fun u => ⟨lowerClock_halfPhaseOp x B (-t) u, ?_⟩
  change lowerClock_halfPhaseOp x B t (lowerClock_halfPhaseOp x B (-t) u) = u
  rw [lowerClock_halfPhaseOp_group g, add_neg_cancel, lowerClock_halfPhaseOp_zero]

private theorem lowerClock_halfPhase_apply {full : Bool} (g : GeneratorLaw p A full)
    (B t : ℝ) (v : x.H.E) : lowerClock_halfPhase g B t v = lowerClock_halfPhaseOp x B t v := rfl

private theorem lowerClock_halfPhase_continuous {full : Bool} (g : GeneratorLaw p A full)
    (B : ℝ) (v : x.H.E) : Continuous fun t : ℝ => lowerClock_halfPhase g B t v := by
  simp only [lowerClock_halfPhase_apply, lowerClock_halfPhaseOp_apply]
  apply continuous_const.add
  exact continuousBoundedOrbit x.K (low x B v) (f := wave)
    (by unfold Function.uncurry wave; fun_prop) zero_le_one fun t e => (waveNorm t e).le

private theorem lowerClock_halfPhase_graph {full : Bool} (g : GeneratorLaw p A full)
    (B q : ℝ) (hq : q ≠ 0) {S : Spectrum x.H}
    (hS : Stone S (fun s => lowerClock_halfPhase g B (q*s))) {u y : x.H.E} :
    Graph S.operator u y ↔ ∃ z, Graph x.K.operator (low x B u) z ∧ y = q • z := by
  let P := low x B
  have hc : Stone x.K (collisionUnitary x) := stoneOfGroup x.K (fun _ _ => rfl)
  constructor
  · intro hy
    have hd := (hS.2 _ _).mpr hy
    have hs := hd.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_mul q⁻¹) (mul_zero _).symm
    have he (t : ℝ) : q * (q⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    simp only [lowerClock_halfPhase_apply, lowerClock_halfPhaseOp_apply, mul_one] at hs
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
    simpa only [Function.comp_def, Pi.add_def, P, lowerClock_halfPhase_apply,
      lowerClock_halfPhaseOp_apply, mul_one, zero_add,
      smul_comm q Complex.I] using hR

private theorem lowerClock_halfPhase_graphCore {full : Bool} (g : GeneratorLaw p A full)
    (B q : ℝ) (hq : q ≠ 0) {S : Spectrum x.H}
    (hS : Stone S (fun s => lowerClock_halfPhase g B (q*s))) :
    IsGraphCore S.operator (collisionCore x) := by
  let P := low x B
  have hp (v : x.H.E) : P (P v) = P v := DFunLike.congr_fun (LowerClock.low_idempotent B) v
  have hPcore (v : x.H.E) (hv : v ∈ collisionCore x) : P v ∈ collisionCore x := by
    obtain ⟨n, _, _, hn⟩ := hv
    exact ⟨n, B, LowerClock.low_boundedEnergy B v, LowerClock.low_finiteCount B hn⟩
  intro u y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (lowerClock_halfPhase_graph g B q hq hS).mp hy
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
      apply (lowerClock_halfPhase_graph g B q hq hS).mpr
      have he : P (u' n) = P (a n) := by
        change P (P (a n) + (v n - P (v n))) = P (a n)
        rw [map_add, hp, hP, add_zero]
      exact ⟨P (b n), he.symm ▸ LowerClock.low_graph g B (hab n).2, rfl⟩
    have hPu := (P.continuous.tendsto _).comp ha
    change Tendsto (fun n => P (a n)) atTop (𝓝 (P (P u))) at hPu
    rw [hp] at hPu
    have hu' := hPu.add (hlim.sub ((P.continuous.tendsto _).comp hlim))
    change Tendsto u' atTop (𝓝 (P u + (u - P u))) at hu'
    rw [add_comm, sub_add_cancel] at hu'
    have hPz : P z = z := QG.Spectral.graphUnique (by
      have hz' := LowerClock.low_graph g B hz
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

private def lowerClock_freeUnitary (x : Realized c) (t : ℝ) : Unitary x.H x.H :=
  QG.Spectral.unitaryPhase x.F.energy (forwardBB c.hbar t) (by
    rw [forwardWave, ← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem lowerClock_freeUnitary_symm (t : ℝ) (v : x.H.E) :
    (lowerClock_freeUnitary x t).symm v = x.F.free (-t) v := by
  apply (lowerClock_freeUnitary x t).injective
  exact ((lowerClock_freeUnitary x t).apply_symm_apply v).trans (delay_free_cancel x t v).symm

/-- Under free conjugation the bounded subtraction inside the gate has
the half-collision limit compressed by the physical energy-count gate. -/
theorem lowerClock_insideTotal_free_tendsto {full : Bool} (g : GeneratorLaw p A full)
    (T : Carrier x ϑ w) {B δ C : ℝ} (hB : B ∈ Ioc (0 : ℝ) δ)
    (hsmall : LowerClockSmallGraph x δ C) (I : Op x.H)
    (hI : ∀ u : collisionCoreSubmodule x, I u = lowerClock_insideTotal g T B u)
    (out : Bool) (u : collisionCoreSubmodule x) :
    Tendsto (fun t => delayFreeConjugate x I t u) (times out)
      (𝓝 ((if out then -Complex.I/2 else Complex.I/2) •
        gate x B (low x B (lowerClock_coreK g (gateCore B u))))) := by
  have ht := ((gate x B).continuous.tendsto _).comp
    (lowerClock_totalAction_free_tendsto g T hB hsmall out (gateCore B u))
  change Tendsto _ _ (𝓝 (gate x B (_ • _))) at ht
  rw [map_smul] at ht
  apply ht.congr
  intro t
  change gate x B (x.F.free (-t) (totalAction g T B (lowerClock_freeCore t (gateCore B u)))) = _
  rw [gate_free_commute]
  have hu : lowerClock_freeCore t (gateCore B u) = gateCore B (lowerClock_freeCore t u) := by
    apply Subtype.ext
    exact (gate_free_commute x B t u).symm
  rw [hu]
  change x.F.free (-t) (lowerClock_insideTotal g T B (lowerClock_freeCore t u)) =
    x.F.free (-t) (I (lowerClock_freeCore t u))
  rw [hI]

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- Strong convergence of the bounded correction to zero on the physical
core suffices for both signed time limits of the actual lower insertion. -/
theorem lowerClockInsertion_free_tendsto_of_correction
    (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op)
    {B δ C : ℝ} (hB : B ∈ Ioc (0 : ℝ) δ)
    (hsmall : LowerClockSmallGraph h.fullSignedRealization δ C)
    (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V) (out : Bool)
    (hcorrection : ∀ u : collisionCoreSubmodule h.fullSignedRealization,
      Tendsto (fun t => delayFreeConjugate h.fullSignedRealization V t u) (times out) (𝓝 0))
    (s : ℝ) (v : h.fullSignedRealization.H.E) :
    let x := h.fullSignedRealization
    let q : ℝ := if out then -1/2 else 1/2
    let P := low x B
    Tendsto (fun t => x.F.free (-t) ((h.lowerClockInsertion T hT B V hV).run s (x.F.free t v)))
      (times out) (𝓝 (v - P v + collision x (q*s) (P v))) := by
  let x := h.fullSignedRealization
  let g := h.fullSignedRealization_generator
  let q : ℝ := if out then -1/2 else 1/2
  let F := h.lowerClockInsertion T hT B V hV
  let U (t s : ℝ) := Recognition.conjugate (lowerClock_freeUnitary x t).symm (F.run s)
  have hU (t s : ℝ) (u : x.H.E) : U t s u = x.F.free (-t) (F.run s (x.F.free t u)) := by
    change (lowerClock_freeUnitary x t).symm (F.run s ((lowerClock_freeUnitary x t) u)) = _
    rw [lowerClock_freeUnitary_symm]
    rfl
  have hUc t u : Continuous fun s => U t s u := by
    simp only [hU]
    exact (x.F.free (-t)).continuous.comp (F.continuous _)
  have hUa t s r u : U t s (U t r u) = U t (s+r) u := by
    rw [hU, hU, delay_free_cancel, ← F.group, hU]
  choose S hS using fun t => Boson.stone_exists (U t) (hUa t) (hUc t)
  have hqa (s r : ℝ) : q * s + q * r = q * (s+r) := by ring
  obtain ⟨R, hR⟩ := Boson.stone_exists (fun s => lowerClock_halfPhase g B (q*s))
    (fun s r u => by
      simp only [lowerClock_halfPhase_apply, lowerClock_halfPhaseOp_group g, hqa])
    (fun u => (lowerClock_halfPhase_continuous g B u).comp (continuous_const.mul continuous_id))
  have hq : q ≠ 0 := by cases out <;> norm_num [q]
  have hr := lowerClock_groups_tendsto U _ S R hS hR (lowerClock_halfPhase_graphCore g B q hq hR)
    (l := times out) (by
    intro u hu y hy
    let u' : collisionCoreSubmodule x := ⟨u, hu⟩
    obtain ⟨z, hz, rfl⟩ := (lowerClock_halfPhase_graph g B q hq hR).mp hy
    have hK := lowerClock_coreK_graph g u'
    have hz' := QG.Spectral.graphUnique (LowerClock.low_graph g B hK) hz
    let a (t : ℝ) := x.F.free (-t) (totalAction g T B (lowerClock_freeCore t u'))
    let b (t : ℝ) := delayFreeConjugate x V t u'
    have ha : Tendsto a (times out) (𝓝 (Complex.I • (q • z))) := by
      have hl := lowerClock_totalAction_free_tendsto g T hB hsmall out u'
      rw [hz'] at hl
      change Tendsto a (times out) (𝓝 _) at hl
      have hphase : (if out then -Complex.I/2 else Complex.I/2) • z = Complex.I • (q • z) := by
        rw [← Complex.coe_smul, smul_smul]
        congr 1
        cases out <;> norm_num [q, div_eq_mul_inv, mul_comm]
      rwa [hphase] at hl
    refine ⟨fun t => -Complex.I • (a t + b t), ?_, ?_⟩
    · intro t
      have hd := h.lowerClockSpliceGroup_derivative T hT B V hV (lowerClock_freeCore t u')
      have he := ((x.F.free (-t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
      simp only [hU, a, b, delayFreeConjugate_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
        one_smul, map_add] at he ⊢
      exact he
    · have he := ((ha.add (hcorrection u')).const_smul (-Complex.I))
      simpa only [add_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using he) s v
  simpa only [hU, lowerClock_halfPhase_apply, lowerClock_halfPhaseOp_apply, collisionUnitary_apply] using hr

/-- The lower interval bounds transfer the Hilbert-strong insertion limit
to each canonical energy graph, for either signed flow time. -/
theorem lowerClockInsertion_translates_of_correction
    (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op)
    {B δ C : ℝ} (hB : B ∈ Ioc (0 : ℝ) δ)
    (hsmall : LowerClockSmallGraph h.fullSignedRealization δ C)
    (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V)
    (hgate : gate h.fullSignedRealization B * V * gate h.fullSignedRealization B = V)
    (out : Bool) (hcorrection : ∀ u : collisionCoreSubmodule h.fullSignedRealization,
      Tendsto (fun t => delayFreeConjugate h.fullSignedRealization V t u) (times out) (𝓝 0)) (s : ℝ) :
    let x := h.fullSignedRealization
    translates x ((h.lowerClockInsertion T hT B V hV).run s) out
      (lowerClock_halfPhaseOp x B ((if out then -1/2 else 1/2) * s)) := by
  let x := h.fullSignedRealization
  let q : ℝ := if out then -1/2 else 1/2
  let P := low x B
  let F := h.lowerClockInsertion T hT B V hV
  let W := lowerClock_halfPhaseOp x B (q*s)
  have H (v : x.H.E) :
      Tendsto (fun t => x.F.free (-t) (F.run s (x.F.free t v))) (times out) (𝓝 (W v)) :=
    h.lowerClockInsertion_free_tendsto_of_correction T hT hB hsmall V hV out hcorrection s v
  refine ⟨H, ?_⟩
  intro a _ v ε hε
  let f (t : ℝ) := x.F.free (-t) (F.run s (x.F.free t v)) - W v
  have hl : Tendsto f (times out) (𝓝 0) := by
    simpa only [f, sub_self] using (H v).sub_const (W v)
  have hs (t : ℝ) : P (f t) = f t := by
    have hcomm (r : ℝ) (z : x.H.E) : P (x.F.free r z) = x.F.free r (P z) :=
      delayFreeCommutation_of_energyProjection x measurableSet_Ioo r z
    have hlimit : P (W v - v) = W v - v := by
      have hl' := lowerClock_halfPhaseOp_low h.fullSignedRealization_generator B (q*s) (v : x.H.E)
      change P (W v) = collisionUnitary x (q*s) (P v) at hl'
      rw [map_sub, hl', lowerClock_halfPhaseOp_apply]
      abel
    have hprop := h.lowerClockInsertion_difference_in_low T hT B V hV hgate s (x.F.free t v)
    have hprop' : P (x.F.free (-t) (F.run s (x.F.free t v)) - v) =
        x.F.free (-t) (F.run s (x.F.free t v)) - v := by
      have he := congrArg (x.F.free (-t)) hprop
      change x.F.free (-t) (P (F.run s (x.F.free t v) - x.F.free t v)) = _ at he
      have hcancel : x.F.free (-t) (x.F.free t (v : x.H.E)) = v := by
        simpa only [neg_neg] using delay_free_cancel x (-t) (v : x.H.E)
      rw [← hcomm, map_sub, hcancel] at he
      exact he
    have hf : f t = (x.F.free (-t) (F.run s (x.F.free t v)) - v) - (W v - v) := by
      dsimp only [f]; abel
    rw [hf, map_sub, hprop', hlimit]
  obtain ⟨z, hz, hlim⟩ := delay_graph_tendsto x.F.energy (S := Ioo 0 B)
    measurableSet_Ioo hB.1.le (fun _ he => ⟨he.1.le, he.2.le⟩) hl hs
  filter_upwards [hlim.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))] with t ht
  exact ⟨z t, hz t, ht.le⟩

end FullCollisionCoreBounds

/-- The exact angular-series limit on the finite-count collision core.
This statement compares the represented operator with the signed
on-shell generator compressed by the same physical gate. -/
def LowerClockGatedOperator.HasFreeEnds {d : ActiveBands.Data} {B : ℝ}
    (G : LowerClockGatedOperator p A ϑ d B) : Prop :=
  ∀ out (u : collisionCoreSubmodule x) y, Graph x.K.operator (gate x B u) y →
    Tendsto (fun t => delayFreeConjugate x G.op t u) (times out)
      (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • gate x B y))

open private lowerClock_gate_in_low from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private gate_apply_energy from QG.Scalar.Scattering.LowerClock.LowerClockGate

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The signed limits of the actual canonical splice, conditional only on
the strong limit of its represented angular band series. -/
theorem exists_lowerClockInsertion_with_ends {d : ActiveBands.Data} {B δ C : ℝ}
    (G : LowerClockGatedOperator h.fullSignedPackets A ϑ d B)
    (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph h.fullSignedRealization δ C)
    (hB : B ∈ Ioc (0 : ℝ) (min δ 1)) (hG : G.HasFreeEnds) :
    let x := h.fullSignedRealization
    ∃ F : Flow x, F.entries (LowerClock.splice h.fullSignedPackets A ϑ d B T.op) ∧
      (∀ s v, low x B (F.run s v - v) = F.run s v - v) ∧
      ∀ out s, translates x (F.run s) out
        (1 - low x B + collision x ((if out then -1/2 else 1/2) * s) * low x B) := by
  let x := h.fullSignedRealization
  let g := h.fullSignedRealization_generator
  obtain ⟨I, _, hI⟩ := exists_lowerClock_insideTotalOperator g T hT hC hsmall hB
  obtain ⟨V, hV, hgate, hrel⟩ := exists_lowerClock_spliceCorrection g T hT G hC hsmall hB
  let F := h.lowerClockInsertion T hT B V hV
  have hVG (u : collisionCoreSubmodule x) : V u = G.op u - I u := by
    have he := hrel u
    change totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u) = _ at he
    rw [← hI] at he
    exact (add_left_cancel he).symm
  refine ⟨F, ?_, h.lowerClockInsertion_difference_in_low T hT B V hV hgate, fun out s => ?_⟩
  · intro N D u v y hu hv hNu hNv hy
    let u' : collisionCoreSubmodule x := ⟨u, N, D, hu, hNu⟩
    let v' : collisionCoreSubmodule x := ⟨v, N, D, hv, hNv⟩
    have he := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV u')
    apply (lowerClock_splice_iff_action g T G h.ratio_eq h.mark_radius hrows N u' v' hNu hNv _).mpr
    rw [hrel, he]
  · refine h.lowerClockInsertion_translates_of_correction T hT
      ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ hsmall V hV hgate out (fun u => ?_) s
    let y := lowerClock_coreK g (gateCore B u)
    have hy : Graph x.K.operator (gate x B u) y := lowerClock_coreK_graph g (gateCore B u)
    have hGt := hG out u y hy
    have hIt := lowerClock_insideTotal_free_tendsto g T ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
      hsmall I hI out u
    change Tendsto _ _ (𝓝 (_ • gate x B (low x B y))) at hIt
    have hlow : gate x B (low x B y) = gate x B y := by
      change gate x B (x.F.energy.P (Ioo 0 B) y) = _
      exact (gate_apply_energy x B _ measurableSet_Ioo y).trans
        (lowerClock_gate_in_low B y)
    rw [hlow] at hIt
    have ht := hGt.sub hIt
    rw [sub_self] at ht
    apply ht.congr
    intro t
    change x.F.free (-t) (G.op (lowerClock_freeCore t u)) -
      x.F.free (-t) (I (lowerClock_freeCore t u)) = x.F.free (-t) (V (lowerClock_freeCore t u))
    rw [hVG, map_sub]

end FullCollisionCoreBounds

end QG.Scalar.Scattering
