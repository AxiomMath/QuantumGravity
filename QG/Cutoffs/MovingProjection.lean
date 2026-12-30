import QG.Cutoffs.UniformRaw
import QG.Cutoffs.NumberCompact
import QG.Cutoffs.Operators

/-! Norm convergence of the minimizing projection on compact parameter
sets. The permanent trials need not be continuous in the parameter. -/

noncomputable section
open Filter InnerProductSpace NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

theorem rankOneGround {D : Dynamics H hbar} (hs : D.simple) {v : H.E}
    (hv : ‖v‖ = 1) (hg : Graph D.energy.operator v 0) :
    groundProjection D = rankOne ℂ v v := by
  obtain ⟨z,rfl⟩ := hs v hg
  rw [norm_smul,vacuumNorm,mul_one] at hv
  ext u
  rw [lineProjection hs,rankOne_apply,inner_smul_left,smul_smul,mul_right_comm,
    Complex.conj_mul',hv]
  simp

theorem simpleProjectionLimit {ι : Type} {l : Filter ι}
    {A : ι → ScalarModel.Oscillator H hbar g s} {B : ScalarModel.Oscillator H hbar g s}
    (hr : ∀ x, Tendsto (fun i => resolvent (A i) x) l (𝓝 (resolvent B x)))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom))
    (hs : ∀ᶠ i in l, (A i).dyn.simple) (ht : B.dyn.simple)
    {K : Set H.E} (hK : IsCompact K) (hc : ∀ᶠ i in l, (A i).dyn.S.vacuum ∈ K) :
    Tendsto (fun i => groundProjection (A i).dyn) l (𝓝 (groundProjection B.dyn)) := by
  rw [tendsto_iff_ultrafilter]
  intro f hf
  let V := fun i => (A i).dyn.S.vacuum
  have hm : ↑(Ultrafilter.map V f) ≤ 𝓟 K := by
    simp only [le_principal_iff,Ultrafilter.coe_map,mem_map]
    exact hc.filter_mono hf
  obtain ⟨v,_,hv⟩ := hK.ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at hv
  change Tendsto V f (𝓝 v) at hv
  have hn : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
    (tendsto_const_nhds.congr fun i => (vacuumNorm (A i).dyn).symm)
  have hg := shiftedGraphLimit (fun x => (hr x).mono_left hf) (hb.mono_left hf)
    (.of_forall fun i => (A i).dyn.zero) hv tendsto_const_nhds
  rw [rankOneGround ht hn hg]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.filter_mono hf,Metric.tendsto_nhds.mp hv _ (half_pos hε)] with i hi hi'
  rw [rankOneGround hi (vacuumNorm _) (A i).dyn.zero]
  refine (rankDistance _ _ _ _ hn).trans_lt ?_
  rw [vacuumNorm,one_mul]
  exact (add_lt_add hi' hi').trans_eq (add_halves _)

variable {Ω : Type} [TopologicalSpace Ω] {a : Site} {b : Series} {q : Approximation.Degrees}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {P : Ω → Expansion (g+s)}
    {A : ℕ × Wall → Ω → ScalarModel.Oscillator H hbar g s}
    {B : Ω → ScalarModel.Oscillator H hbar g s}

theorem RawFamily.projection (h : RawFamily a b q hh U P A B)
    (hs : ∀ᶠ m in degreeTail a b, ∀ θ, (A m θ).dyn.simple) (ht : ∀ θ, (B θ).dyn.simple) :
    MovingLimit (degreeTail a b) (fun m θ => groundProjection (A m θ).dyn)
      (fun θ => groundProjection (B θ).dyn) := by
  intro θ
  let F := degreeTail a b ×ˢ 𝓝 θ
  let C := fun z : (ℕ × Wall) × Ω => A z.1 z.2
  have hb := h.moving.2 θ
  obtain ⟨σ,hσ,hf⟩ := h.floor
  obtain ⟨M,hM⟩ := exists_gt |(B θ).bottom|
  obtain ⟨K,hK,hc⟩ := numberCompact hh U ((Real.sqrt σ)⁻¹ * (M+1))
  refine simpleProjectionLimit (A := C) (l := F) ((h.joint θ).resolvents (h.graph θ)) hb
    ((tendsto_fst.eventually hs).mono fun z hz => hz z.2) (ht θ) hK ?_
  filter_upwards [tendsto_fst.eventually (h.finite.and hf),
    hb.abs.eventually (gt_mem_nhds hM)] with z hz hv
  have he := ((hz.2 z.2).wall b z.1.1 z.1.2).controls hσ (hz.1 z.2).onCore
  obtain ⟨y,hy,hy'⟩ := he _ _ (C z).attained
  refine hc _ ⟨y,?_,hy'.trans ?_⟩
  · simpa only [numberOp,Nat.cast_one] using hy
  rw [norm_smul,Real.norm_eq_abs,vacuumNorm,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hv.le le_rfl) (by positivity)

end QG.Cutoffs
