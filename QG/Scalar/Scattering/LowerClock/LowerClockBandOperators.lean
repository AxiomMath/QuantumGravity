import QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import Mathlib.Analysis.Normed.Group.Tannery

/-! Operator-norm summability of the actual gated band representations. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass
open Canonical.LowerClock (gate cut cut_eq_gate_of_finiteCount)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

open private lowerClock_countEntry lowerClock_countEntry_eq lowerClock_countEntry_add
  lowerClock_countEntry_smul lowerClock_core_count lowerClock_gate_contract
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private evenOdd from QG.Canonical.ActiveBands

set_option maxHeartbeats 900000

private theorem lowerClock_countEntry_skew (j : ℕ) (u v : collisionCoreSubmodule x) :
    lowerClock_countEntry p A ϑ d B j v u = -conj (lowerClock_countEntry p A ϑ d B j u v) := by
  unfold lowerClock_countEntry
  rw [max_comm v.property.choose u.property.choose, lowerClock_band_skew]

private def lowerClock_bandForm (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (j : ℕ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u :=
    { toFun := lowerClock_countEntry p A ϑ d B j u
      map_add' := fun v q => by
        rw [lowerClock_countEntry_skew (p := p) j (v+q) u,
          lowerClock_countEntry_skew (p := p) j v u, lowerClock_countEntry_skew (p := p) j q u,
          lowerClock_countEntry_add p A ϑ d hA hS hrows G.energy, map_add, neg_add]
      map_smul' := fun a v => by
        rw [lowerClock_countEntry_skew (p := p) j (a • v) u, lowerClock_countEntry_skew (p := p) j v u,
          lowerClock_countEntry_smul p A ϑ d hA hS hrows G.energy, map_mul, smul_eq_mul, mul_neg] }
  map_add' u v := by
    ext q
    exact lowerClock_countEntry_add p A ϑ d hA hS hrows G.energy j u v q
  map_smul' a u := by
    ext q
    exact lowerClock_countEntry_smul p A ϑ d hA hS hrows G.energy j a u q

private theorem lowerClock_exists_bandOperator (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (j : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ N u v,
      ‖LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v)‖ ≤
        D * ‖cut x B N u‖ * ‖cut x B N v‖) :
    ∃ R : Op x.H, ‖R‖ ≤ D ∧ ∀ N (u v : collisionCoreSubmodule x),
      finiteCount x N u → finiteCount x N v →
       ⟪(v : x.H.E), R u⟫_ℂ = LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v) := by
  let F := lowerClock_bandForm G hA hS hrows j
  have hbound (u v : collisionCoreSubmodule x) : ‖F u v‖ ≤ D * ‖u‖ * ‖v‖ := by
    let N := max u.property.choose v.property.choose
    have hu : finiteCount x N u := finiteCount_mono (le_max_left _ _) (lowerClock_core_count u)
    have hv : finiteCount x N v := finiteCount_mono (le_max_right _ _) (lowerClock_core_count v)
    have h := hb N u v
    rw [cut_eq_gate_of_finiteCount x B hu, cut_eq_gate_of_finiteCount x B hv] at h
    have he := lowerClock_countEntry_eq p A ϑ d hA hS hrows G.energy j u v hu hv
    have hcut : ‖LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v)‖ ≤
        D * ‖u‖ * ‖v‖ := by
      rw [cut_eq_gate_of_finiteCount x B hu, cut_eq_gate_of_finiteCount x B hv]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) hD)
        (lowerClock_gate_contract B _) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _)))
    rw [← he] at hcut
    simpa only [F, lowerClock_bandForm, LinearMap.coe_mk, AddHom.coe_mk] using hcut
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  have hF (u : collisionCoreSubmodule x) : ∃ C', ∀ v, ‖F u v‖ ≤ C' * ‖v‖ :=
    ⟨D * ‖u‖, hbound u⟩
  let C : collisionCoreSubmodule x →ₗ[ℂ] x.H.E := (rieszCoreOperator hd F hF).toFun
  have hC (u : collisionCoreSubmodule x) : ‖C u‖ ≤ D * ‖u‖ := by
    exact rieszCoreOperator_norm_le hd F hF u _ (mul_nonneg hD (norm_nonneg _)) (hbound u)
  let R := C.extendOfNorm (collisionCoreSubmodule x).subtype
  have hRC (u : collisionCoreSubmodule x) : R u = C u :=
    LinearMap.extendOfNorm_eq hd ⟨D, hC⟩ u
  refine ⟨R, R.opNorm_le_bound hD fun u => ?_, fun N u v hu hv => ?_⟩
  · apply closure_minimal _ (isClosed_le R.continuous.norm (continuous_const.mul continuous_norm))
      (dense_collisionCore x u)
    intro z hz
    let z' : collisionCoreSubmodule x := ⟨z, hz⟩
    change ‖R z'‖ ≤ _
    rw [hRC]
    exact hC z'
  · rw [hRC]
    exact (rieszCoreOperator_inner hd F hF u v).trans
      (lowerClock_countEntry_eq p A ϑ d hA hS hrows G.energy j u v hu hv)

/-- The single represented gate operator is the operator-norm sum of the
actual separate bands, with a summable majorant independent of the finite
occupation cut used to test their entries. -/
theorem lowerClock_bandOperators (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ G : LowerClockGatedOperator p A ϑ d B,
      ∃ R : ℕ → Op x.H, Summable (fun j => ‖R j‖) ∧ HasSum R G.op ∧
        ∀ j N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
          ⟪(v : x.H.E), R j u⟫_ℂ = LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v) := by
  obtain ⟨E, hE, hpos⟩ := lowerClock_gatedPositiveBand_bound p d A hA hS ϑ
  refine ⟨E, hE, fun B hB G => ?_⟩
  obtain ⟨C₀, hC₀, h0⟩ := lowerClock_gatedOrdinaryBand_bound p d A hrows ϑ hB.1
  obtain ⟨C, hC, h⟩ := hpos B hB
  let k (j : ℕ) : ℝ := C / ((j : ℝ)+1)^2
  let M : ℕ → ℝ := fun j => if j = 0 then C₀ else k ((j-1)/2)
  have hk : Summable k := by
    have hl := ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).mul_left C
    simpa only [k, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using
      (summable_nat_add_iff 1).2 hl
  have hM : Summable M := by
    apply (summable_nat_add_iff 1).mp
    let f (j : ℕ) := M (j+1)
    apply (evenOdd.summable_iff (f := f)).mp
    refine ((hk.hasSum.congr_fun fun j => ?_).sum (hk.hasSum.congr_fun fun j => ?_)).summable
    · change M (2*j+1) = k j
      rw [show M (2*j+1) = k ((2*j+1-1)/2) from ite_eq_right (by omega)]
      congr 1
      omega
    · change M ((2*j+1)+1) = k j
      rw [show M ((2*j+1)+1) = k (((2*j+1)+1-1)/2) from ite_eq_right (by omega)]
      congr 1
      omega
  have hnon (j : ℕ) : 0 ≤ M j := by
    unfold M k
    split_ifs <;> positivity
  have hbound (j N : ℕ) (u v : x.H.E) :
      ‖LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v)‖ ≤
        M j * ‖cut x B N u‖ * ‖cut x B N v‖ := by
    rcases j with _ | j
    · exact h0 N u v
    · let j' := j/2
      have h₁ : j+1 ≠ 0 := by omega
      let J := decide (j % 2 = 0)
      have he : (if J then 2*j'+1 else (2*j'+1)+1) = j+1 := by
        have hdiv := Nat.mod_add_div j 2
        have hmod := Nat.mod_lt j (by decide : 0 < 2)
        by_cases hj : j % 2 = 0
        · simp only [J, hj, decide_true, ↓reduceIte, j']
          omega
        · simp only [J, hj, decide_false, Bool.false_eq_true, ↓reduceIte, j']
          omega
      calc
        _ ≤ C * ‖cut x B N u‖ * ‖cut x B N v‖ / ((j' : ℝ)+1)^2 := by
          have H := h N u v j' J
          dsimp only at H
          rwa [he] at H
        _ = _ := by simp only [M, h₁, ite_false, k, Nat.add_sub_cancel, j', div_eq_mul_inv]; ring
  choose R hR hentry using fun j => lowerClock_exists_bandOperator G hA hS hrows j (hnon j) (hbound j)
  have hs := hM.of_nonneg_of_le (fun _ => norm_nonneg _) hR
  refine ⟨R, hs, ?_, hentry⟩
  suffices he : (∑' j, R j) = G.op from he ▸ hs.of_norm.hasSum
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dense_collisionCore x) (∑' j, R j).continuous G.op.continuous
  intro u hu
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  apply hd.eq_of_inner_right ℂ
  intro v
  let u' : collisionCoreSubmodule x := ⟨u, hu⟩
  let N := max u'.property.choose v.property.choose
  have hu' : finiteCount x N u' := finiteCount_mono (le_max_left _ _) (lowerClock_core_count u')
  have hv : finiteCount x N v := finiteCount_mono (le_max_right _ _) (lowerClock_core_count v)
  let E := ContinuousLinearMap.apply ℂ x.H.E (u' : x.H.E)
  let L := (innerSL ℂ (v : x.H.E)).comp E
  have hh := L.hasSum hs.of_norm.hasSum
  have hL (j : ℕ) : L (R j) = LowerClock.band p A ϑ d j N (cut x B N u') (cut x B N v) :=
    hentry j N u' v hu' hv
  simp_rw [hL] at hh
  exact hh.unique (G.entry N u' v hu' hv)

/-- Operator-norm summability permits removal of the active-band cutoff
after taking the strong free limit of each individual band. -/
theorem lowerClock_bandOperator_sum_free_tendsto (R : ℕ → Op x.H) (G : Op x.H)
    (hR : Summable (fun j => ‖R j‖)) (hG : HasSum R G)
    {l : Filter ℝ} (u : x.H.E) (v : ℕ → x.H.E)
    (hv : ∀ j, Tendsto (fun t => delayFreeConjugate x (R j) t u) l (𝓝 (v j))) :
    Tendsto (fun t => delayFreeConjugate x G t u) l (𝓝 (∑' j, v j)) := by
  have hl (t : ℝ) (j : ℕ) : ‖delayFreeConjugate x (R j) t u‖ ≤ ‖R j‖ * ‖u‖ := by
    rw [delayFreeConjugate_apply, free_norm, ← free_norm t u]
    exact (R j).le_opNorm _
  have hsum := tendsto_tsum_of_dominated_convergence (hR.mul_right ‖u‖) hv
    (Eventually.of_forall hl)
  apply hsum.congr
  intro t
  let E := ContinuousLinearMap.apply ℂ x.H.E (x.F.free t u)
  let L := (x.F.free (-t)).comp E
  exact (L.hasSum hG).tsum_eq

end QG.Scalar.Scattering
