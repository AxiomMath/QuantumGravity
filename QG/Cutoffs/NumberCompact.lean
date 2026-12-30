import QG.Cutoffs.MixedPowers
import QG.Spectral.PowerLimits

/-! Compactness from a single number graph. Extract all columns along
a common ultrafilter. No countability of the labels is needed. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {ι Ω : Type} {l : Filter ι} {hbar : ℝ} {n : ℕ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {Y : ι → Ω → H.E}

theorem numberCompact (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (C : ℝ) :
    ∃ K : Set H.E, IsCompact K ∧ ∀ v, (number hh U).graphBound 1 v C → v ∈ K := by
  have he := weight_cofinite (a := powerWeight (n := n) 1) one_pos 0
    (fun m => (one_mul _).le)
  obtain ⟨R,hR,hi,_,_⟩ := compact_resolvent_diagonal_nonneg (occupationBasis hh U)
    (numberOp_graph hh U 1) he (fun m => (powerWeight_pos _ _).le) one_pos
  refine ⟨_,hR.isCompact_closure_image_closedBall (C+C),fun v h => ?_⟩
  obtain ⟨y,hy,hb⟩ := h
  have hg : Graph (numberOp hh U 1) v y := by simpa only [numberOp,Nat.cast_one] using hy
  refine subset_closure ⟨_,?_,(hi _ _).mp hg⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_neg,Complex.norm_real,norm_one,one_mul]
  exact add_le_add hb ((powerExpansive (number_nonnegative hh U) zero_le_one hy).trans hb)

theorem BoundedPowers.compact (h : BoundedPowers l (fun _ => number hh U) Y) :
    ∃ K : Set H.E, IsCompact K ∧ ∀ᶠ i in l, ∀ t, Y i t ∈ K := by
  obtain ⟨C,_,hc⟩ := h 1
  obtain ⟨K,hK,ht⟩ := numberCompact hh U C
  simp only [Nat.cast_one] at hc
  exact ⟨K,hK,hc.mono fun _ hi t => ht _ (hi t)⟩

theorem BoundedPowers.extract {α : Type} (h : BoundedPowers l (fun _ => number hh U) Y)
    (u : Ultrafilter α) {i : α → ι} (hi : Tendsto i u l) (t : α → Ω) :
    ∃ y, Tendsto (fun a => Y (i a) (t a)) u (𝓝 y) := by
  obtain ⟨K,hK,hk⟩ := h.compact
  let v := Ultrafilter.map (fun a => Y (i a) (t a)) u
  have hv : ↑v ≤ 𝓟 K := by
    simp only [le_principal_iff,v,Ultrafilter.coe_map,mem_map]
    exact (hi.eventually hk).mono fun a ha => ha (t a)
  obtain ⟨y,_,hy⟩ := hK.ultrafilter_le_nhds v hv
  simp only [v,Ultrafilter.coe_map] at hy
  exact ⟨y,hy⟩

/-- Convergence of a word in the underlying Hilbert space and the
estimates one order higher give convergence of all number images. -/
theorem BoundedPowers.graphLimit {α : Type} {f : Filter α} [f.NeBot]
    (h : BoundedPowers l (fun _ => number hh U) Y)
    {i : α → ι} (hi : Tendsto i f l) (t : α → Ω) {v : H.E}
    (hv : Tendsto (fun a => Y (i a) (t a)) f (𝓝 v)) (p : ℕ) {w : α → H.E}
    (hw : ∀ᶠ a in f, Graph (numberOp hh U p) (Y (i a) (t a)) (w a)) :
    ∃ y, Graph (numberOp hh U p) v y ∧ Tendsto w f (𝓝 y) := by
  obtain ⟨C,_,hc⟩ := h (p+1)
  have hp : (p : ℝ) < (↑(p+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self p
  exact lowerPowerLimit (A := fun _ => number hh U) (fun _ => tendsto_const_nhds)
    (.of_forall fun _ => number_nonnegative hh U) (number_nonnegative hh U)
    (Nat.cast_nonneg _) hp hv ((hi.eventually hc).mono fun a ha => ha (t a)) hw

end QG.Cutoffs
