import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightLimit
import QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel

/-! Strong continuity of actual weighted orbits after a strict weight loss. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}

local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP

/-- A uniform bound in the larger occupation weight and physical strong
continuity imply continuity in the smaller weight on the same parameter set. -/
theorem continuousOn_fixedTotalWeightedOrbit_of_higher
    {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (f A B : X → Fibre) (hf : ContinuousOn f S) (C : ℝ)
    (hA : ∀ x ∈ S, fixedTotalWeightDecode a (hb.trans hba.le) (A x) = f x ∧ ‖A x‖ ≤ C)
    (hB : ∀ x ∈ S, fixedTotalWeightDecode b hb (B x) = f x) :
    ContinuousOn B S := by
  intro x hx
  let e := a-b
  have he : 0 < e := sub_pos.mpr hba
  have hea : e ≤ a := sub_le_self _ hb
  have hd (y : X) (hy : y ∈ S) :
      fixedTotalWeightDecode e he.le (A y) = B y := by
    apply fixedTotalWeightDecode_injective b hb
    rw [fixedTotalWeightDecode_add, hB y hy]
    simpa only [show b+e = a by dsimp [e]; ring] using (hA y hy).1
  have hS : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  have ht : Tendsto (fun y => fixedTotalWeightDecode a (he.le.trans hea) (A y)) (𝓝[S] x)
      (𝓝 (fixedTotalWeightDecode a (he.le.trans hea) (A x))) := by
    rw [(hA x hx).1]
    exact (hf x hx).congr' (hS.mono fun y hy => (hA y hy).1.symm)
  change Tendsto B (𝓝[S] x) (𝓝 (B x))
  rw [← hd x hx]
  exact (tendsto_fixedTotalWeightDecode_of_tendsto he hea
    (hS.mono fun y hy => (hA y hy).2) ht).congr' (hS.mono fun y hy => hd y hy)

private theorem tendsto_weighted_apply_of_eventual_bound
    {ι : Type*} {l : Filter ι} {A : ι → Op H} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖A i‖ ≤ C) {u : ι → Fibre} {v w : Fibre}
    (hu : Tendsto u l (𝓝 v)) (hA : Tendsto (fun i => A i v) l (𝓝 w)) :
    Tendsto (fun i => A i (u i)) l (𝓝 w) := by
  have hv := tendsto_zero_iff_norm_tendsto_zero.mp (by
    simpa only [sub_self] using hu.sub_const v :
      Tendsto (fun i => u i - v) l (𝓝 (0 : Fibre)))
  have hs : Tendsto (fun i => A i (u i - v)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hC.mono fun i hi => (A i).le_of_opNorm_le hi _) ?_
    simpa only [mul_zero] using hv.const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using hs.add hA

/-- Time measurability of the product in the signed Duhamel formula
follows from the two strongly continuous weighted links and the uniform
left-link operator bound. -/
theorem aeStronglyMeasurable_fixedTotalWeightedDuhamel_integrand
    (t : ℝ) (u : Fibre) (L R : ℝ → Op H) (B : Op H) (C : ℝ)
    (hL : ∀ v : Fibre, ContinuousOn (fun s => L s v) (uIcc 0 t))
    (hR : ContinuousOn (fun s => R s u) (uIcc 0 t))
    (hC : ∀ s ∈ uIcc 0 t, ‖L s‖ ≤ C) :
    AEStronglyMeasurable (fun s => L (t-s) (B (R s u))) (volume.restrict (uIoc 0 t)) := by
  have hr (s : ℝ) (hs : s ∈ uIcc 0 t) : t-s ∈ uIcc 0 t := by
    rcases le_total (0 : ℝ) t with ht | ht
    · rw [uIcc_of_le ht] at hs ⊢
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [uIcc_of_ge ht] at hs ⊢
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : ContinuousOn (fun s => L (t-s) (B (R s u))) (uIcc 0 t) := by
    intro s hs
    have hS : ∀ᶠ y in 𝓝[uIcc 0 t] s, y ∈ uIcc 0 t := self_mem_nhdsWithin
    have hleft : ∀ᶠ y in 𝓝[uIcc 0 t] s, ‖L (t-y)‖ ≤ C :=
      hS.mono (fun y hy => hC (t-y) (hr y hy))
    have hcomp : Tendsto (fun y : ℝ => t-y) (𝓝[uIcc 0 t] s) (𝓝[uIcc 0 t] (t-s)) :=
      ((continuous_const.sub continuous_id).continuousAt.continuousWithinAt).tendsto_nhdsWithin
        (fun y hy => hr y hy)
    have htLeft : Tendsto (fun y => L y (B (R s u))) (𝓝[uIcc 0 t] (t-s))
        (𝓝 (L (t-s) (B (R s u)))) := hL (B (R s u)) (t-s) (hr s hs)
    exact tendsto_weighted_apply_of_eventual_bound hleft
      ((B.continuous.tendsto _).comp (hR s hs)) (htLeft.comp hcomp)
  exact hcont.aestronglyMeasurable_of_subset_isCompact isCompact_uIcc
    measurableSet_uIoc uIoc_subset_uIcc

end QG.Scalar.Scattering
