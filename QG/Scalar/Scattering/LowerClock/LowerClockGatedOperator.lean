import QG.Scalar.Scattering.LowerClock.LowerClockBandCore
import Mathlib.Analysis.Normed.Operator.Extend

/-! Riesz representation of the cutoff-consistent physical lower angular form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass Recognition
open Canonical.LowerClock (gate cut gateCore cut_eq_gate_of_finiteCount gate_finiteCount
  gate_isSelfAdjoint gate_mul_self)

variable {c : Constants} {x : Realized c}

open private gateSet gateSet_measurable energyOccupation sectors
  from QG.Scalar.Scattering.LowerClock.LowerClockGate

private theorem lowerClock_gate_contract (B : ℝ) (u : x.H.E) : ‖gate x B u‖ ≤ ‖u‖ :=
  (fromSpectral ((energyOccupation c).spectral (sectors x))).toEvents.contract
    (gateSet_measurable (c := c) B) u

private theorem lowerClock_core_count (u : collisionCoreSubmodule x) :
    finiteCount x u.property.choose u := u.property.choose_spec.choose_spec.2

private def lowerClock_countEntry (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (B : ℝ) (j : ℕ) (u v : collisionCoreSubmodule x) : ℂ :=
  LowerClock.band p A ϑ d j (max u.property.choose v.property.choose) (gate x B u) (gate x B v)

private def lowerClock_coreEntry (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (B : ℝ) (u v : collisionCoreSubmodule x) : ℂ :=
  ∑' j, lowerClock_countEntry p A ϑ d B j u v

private theorem lowerClock_countEntry_eq (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j : ℕ) (u v : collisionCoreSubmodule x) {N : ℕ}
    (hu : finiteCount x N u) (hv : finiteCount x N v) :
    lowerClock_countEntry p A ϑ d B j u v = LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v) := by
  rw [cut_eq_gate_of_finiteCount x B hu, cut_eq_gate_of_finiteCount x B hv]
  unfold lowerClock_countEntry
  rcases le_total (max u.property.choose v.property.choose) N with h | h
  · exact lowerClock_gatedBand_stable p A ϑ d hA hS hrows hB j h
      (finiteCount_mono (le_max_left _ _) (lowerClock_core_count u))
      (finiteCount_mono (le_max_right _ _) (lowerClock_core_count v))
  · exact (lowerClock_gatedBand_stable p A ϑ d hA hS hrows hB j h hu hv).symm

private theorem lowerClock_coreEntry_skew (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (B : ℝ) (u v : collisionCoreSubmodule x) :
    lowerClock_coreEntry p A ϑ d B v u = -conj (lowerClock_coreEntry p A ϑ d B u v) := by
  unfold lowerClock_coreEntry lowerClock_countEntry
  simp_rw [max_comm v.property.choose u.property.choose,
    lowerClock_band_skew p A ϑ d _ _ (gate x B u) (gate x B v)]
  rw [tsum_neg]
  let f j := LowerClock.band p A ϑ d j (max u.property.choose v.property.choose)
    (gate x B u) (gate x B v)
  change -(∑' j, star (f j)) = -star (∑' j, f j)
  rw [tsum_star]

private theorem lowerClock_countEntry_add (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j : ℕ) (u v q : collisionCoreSubmodule x) :
    lowerClock_countEntry p A ϑ d B j (u+v) q =
      lowerClock_countEntry p A ϑ d B j u q + lowerClock_countEntry p A ϑ d B j v q := by
  let N := max (max u.property.choose v.property.choose) q.property.choose
  have hu : finiteCount x N u := finiteCount_mono
    ((le_max_left _ _).trans (le_max_left _ _)) (lowerClock_core_count u)
  have hv : finiteCount x N v := finiteCount_mono
    ((le_max_right _ _).trans (le_max_left _ _)) (lowerClock_core_count v)
  have hq : finiteCount x N q := finiteCount_mono (le_max_right _ _) (lowerClock_core_count q)
  have huv : finiteCount x N (↑(u+v) : x.H.E) := by
    unfold finiteCount at *
    simp only [Submodule.coe_add, map_add, hu, hv]
  rw [lowerClock_countEntry_eq p A ϑ d hA hS hrows hB j (u+v) q huv hq,
    lowerClock_countEntry_eq p A ϑ d hA hS hrows hB j u q hu hq,
    lowerClock_countEntry_eq p A ϑ d hA hS hrows hB j v q hv hq]
  exact lowerClock_cutBand_add_left p A ϑ d hA hS hrows hB j N u v q

private theorem lowerClock_countEntry_smul (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j : ℕ) (a : ℂ) (u q : collisionCoreSubmodule x) :
    lowerClock_countEntry p A ϑ d B j (a • u) q = a * lowerClock_countEntry p A ϑ d B j u q := by
  let N := max u.property.choose q.property.choose
  have hu : finiteCount x N u := finiteCount_mono (le_max_left _ _) (lowerClock_core_count u)
  have hq : finiteCount x N q := finiteCount_mono (le_max_right _ _) (lowerClock_core_count q)
  have hau : finiteCount x N (↑(a • u) : x.H.E) := by
    unfold finiteCount at *
    simp only [Submodule.coe_smul, map_smul, hu]
  rw [lowerClock_countEntry_eq p A ϑ d hA hS hrows hB j (a • u) q hau hq,
    lowerClock_countEntry_eq p A ϑ d hA hS hrows hB j u q hu hq]
  exact lowerClock_cutBand_smul_left p A ϑ d hA hS hrows hB j N a u q

private def lowerClock_coreForm (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (hsum : ∀ u v, Summable (fun j => lowerClock_countEntry p A ϑ d B j u v)) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u :=
    { toFun := lowerClock_coreEntry p A ϑ d B u
      map_add' := fun v q => by
        rw [lowerClock_coreEntry_skew p A ϑ d B (v+q) u,
          lowerClock_coreEntry_skew p A ϑ d B v u, lowerClock_coreEntry_skew p A ϑ d B q u]
        unfold lowerClock_coreEntry
        simp_rw [lowerClock_countEntry_add p A ϑ d hA hS hrows hB]
        rw [(hsum v u).tsum_add (hsum q u), map_add, neg_add]
      map_smul' := fun a v => by
        rw [lowerClock_coreEntry_skew p A ϑ d B (a • v) u, lowerClock_coreEntry_skew p A ϑ d B v u]
        unfold lowerClock_coreEntry
        simp_rw [lowerClock_countEntry_smul p A ϑ d hA hS hrows hB]
        rw [tsum_mul_left, map_mul, smul_eq_mul, mul_neg] }
  map_add' u v := by
    ext q
    change lowerClock_coreEntry p A ϑ d B (u+v) q =
      lowerClock_coreEntry p A ϑ d B u q + lowerClock_coreEntry p A ϑ d B v q
    unfold lowerClock_coreEntry
    simp_rw [lowerClock_countEntry_add p A ϑ d hA hS hrows hB]
    exact (hsum u q).tsum_add (hsum v q)
  map_smul' a u := by
    ext q
    change lowerClock_coreEntry p A ϑ d B (a • u) q = a * lowerClock_coreEntry p A ϑ d B u q
    unfold lowerClock_coreEntry
    simp_rw [lowerClock_countEntry_smul p A ϑ d hA hS hrows hB]
    exact tsum_mul_left

/-- A bounded skew operator representing the actual lower angular series
at every admissible test cutoff. -/
structure LowerClockGatedOperator (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (B : ℝ) where
  op : Op x.H
  skew : op.adjoint = -op
  energy : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹)
  entry : ∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
    HasSum (fun j => LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v))
      ⟪(v : x.H.E), op u⟫_ℂ

theorem exists_lowerClockGatedOperator (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, Nonempty (LowerClockGatedOperator p A ϑ d B) := by
  obtain ⟨E₀, hE₀, hsum⟩ := lowerClock_gatedBand_hasSum_bound p d A hA hS hrows ϑ
  let E := min E₀ (min (c.mass/4) (c.vertex⁻¹/2))
  refine ⟨E, lt_min hE₀ (lt_min (by positivity [planck_pos c]) (by positivity [vertex_pos c])), ?_⟩
  intro B hB
  have hB₀ : B ∈ Ioc 0 E₀ := ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have hB₁ : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹) := by
    refine ⟨hB.1, lt_min ?_ ?_⟩
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith [planck_pos c])
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr (vertex_pos c)])
  obtain ⟨C, hC, hsum⟩ := hsum B hB₀
  have hs (u v : collisionCoreSubmodule x) :
      HasSum (fun j => lowerClock_countEntry p A ϑ d B j u v) (lowerClock_coreEntry p A ϑ d B u v) ∧
      ‖lowerClock_coreEntry p A ϑ d B u v‖ ≤ C * ‖gate x B u‖ * ‖gate x B v‖ := by
    let N := max u.property.choose v.property.choose
    have hu : finiteCount x N u := finiteCount_mono (le_max_left _ _) (lowerClock_core_count u)
    have hv : finiteCount x N v := finiteCount_mono (le_max_right _ _) (lowerClock_core_count v)
    have h := hsum N u v
    dsimp only at h
    rw [cut_eq_gate_of_finiteCount x B hu, cut_eq_gate_of_finiteCount x B hv] at h
    exact h
  let F := lowerClock_coreForm p A ϑ d hA hS hrows hB₁ (fun u v => (hs u v).1.summable)
  have hbound (u v : collisionCoreSubmodule x) : ‖F u v‖ ≤ C * ‖u‖ * ‖v‖ :=
    (hs u v).2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) hC)
      (lowerClock_gate_contract B _) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  have hC' (u : collisionCoreSubmodule x) : ∃ C', ∀ v, ‖F u v‖ ≤ C' * ‖v‖ :=
    ⟨C * ‖u‖, hbound u⟩
  let R : collisionCoreSubmodule x →ₗ[ℂ] x.H.E := (rieszCoreOperator hd F hC').toFun
  have hR (u : collisionCoreSubmodule x) : ‖R u‖ ≤ C * ‖u‖ :=
    rieszCoreOperator_norm_le hd F hC' u _ (mul_nonneg hC (norm_nonneg _)) (hbound u)
  let G := R.extendOfNorm (collisionCoreSubmodule x).subtype
  have hG (u v : collisionCoreSubmodule x) :
      ⟪(v : x.H.E), G u⟫_ℂ = lowerClock_coreEntry p A ϑ d B u v := by
    change ⟪(v : x.H.E), R.extendOfNorm (collisionCoreSubmodule x).subtype
      ((collisionCoreSubmodule x).subtype u)⟫_ℂ = _
    rw [LinearMap.extendOfNorm_eq hd ⟨C, hR⟩ u]
    exact rieszCoreOperator_inner hd F hC' u v
  refine ⟨⟨G, ?_, hB₁, ?_⟩⟩
  · apply DFunLike.coe_injective
    apply Continuous.ext_on (dense_collisionCore x) G.adjoint.continuous (-G).continuous
    intro u hu
    apply hd.eq_of_inner_right ℂ
    intro v
    let u' : collisionCoreSubmodule x := ⟨u, hu⟩
    change ⟪(v : x.H.E), G.adjoint u'⟫_ℂ = ⟪(v : x.H.E), -G u'⟫_ℂ
    rw [G.adjoint_inner_right, ← inner_conj_symm (G v) (u' : x.H.E), inner_neg_right,
      hG u' v, hG v u', lowerClock_coreEntry_skew p A ϑ d B u' v, map_neg, Complex.conj_conj]
  · intro N u v hu hv
    have he : (fun j => lowerClock_countEntry p A ϑ d B j u v) =
        (fun j => LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v)) :=
      funext fun j => lowerClock_countEntry_eq p A ϑ d hA hS hrows hB₁ j u v hu hv
    rw [hG, ← he]
    exact (hs u v).1

end QG.Scalar.Scattering
