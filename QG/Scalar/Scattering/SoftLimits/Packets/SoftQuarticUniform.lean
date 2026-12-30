import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticOperator
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketFamily

/-! Uniform strong convergence of a divided angular band on a family
of smooth hard inputs, with arbitrary ordered tests on the other side. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}

/-- Include the physical injection in the compactness estimate. -/
theorem softQuartic_compact (p : Packets x) (h : Hard U V) (hF : SmoothPackets c F U) :
    TotallyBounded (p.inject 2 '' F) := by
  obtain ⟨δ,hδ,hU,_,_⟩ := h.2.2
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨G,hG,hGF,hnet⟩ := smoothPackets_finite_net h.1 hδ
    (fun k hk => (hU k hk).1) hF ε hε
  refine ⟨p.inject 2 '' G,hG.image _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,hnear⟩ := hnet u hu
  refine mem_iUnion₂.mpr ⟨p.inject 2 v,mem_image_of_mem _ hv,Metric.mem_ball.mpr ?_⟩
  have hu' := (hF.1 u hu).2.1
  have hv' := (hF.1 v (hGF hv)).2.1
  have hord : Ordered (cartesian c (u-v)) := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using ordered_packet_linear c hv' hu' (-1)
  have hsub : p.inject 2 (u-v) = p.inject 2 u - p.inject 2 v := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using ordered_inject_linear p hv' hu' (-1)
  rw [dist_eq_norm,← hsub]
  exact (inject_norm_le_normSector p hord).trans_lt hnear

theorem softQuartic_uniform {X : ℕ → Op x.H} {Y : Op x.H} {C : ℝ}
    (hb : ∀ j, ‖X j‖ ≤ C) {t : ℕ → ℝ}
    (hl : ∀ u, Tendsto (fun j => delayFreeConjugate x (X j) (t j) u) atTop (𝓝 (Y u)))
    {G : Set x.H.E} (hG : TotallyBounded G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ G, ∀ v : x.H.E, ‖v‖ ≤ 1 →
      ‖⟪v,delayFreeConjugate x (X j) (t j) u⟫_ℂ - ⟪v,Y u⟫_ℂ‖ < ε := by
  let Z (j : ℕ) := delayFreeConjugate x (X j) (t j) - Y
  have hC := (norm_nonneg _).trans (hb 0)
  let B := C + ‖Y‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hbound (j : ℕ) (u : x.H.E) : ‖Z j u‖ ≤ B * ‖u‖ := by
    rw [show Z j u = delayFreeConjugate x (X j) (t j) u - Y u from rfl]
    refine (norm_sub_le _ _).trans ((add_le_add
      (delayFreeConjugate_bound x (X j) (t j) u) (Y.le_opNorm u)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_left (hb j) _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
  obtain ⟨S,hS,hcover⟩ := Metric.totallyBounded_iff.mp hG _ (div_pos (half_pos hε) hB)
  have hsmall (w) : ∀ᶠ j in atTop, ‖Z j w‖ < ε/2 := by
    simpa only [Z,sub_apply,dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hl w) _ (half_pos hε))
  filter_upwards [(eventually_all_finite hS).mpr (fun w _ => hsmall w)] with j hj u hu v hv
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp (hcover hu)
  have hnear := Metric.mem_ball.mp hd
  rw [dist_eq_norm,div_eq_inv_mul,lt_inv_mul_iff₀ hB] at hnear
  have hmove := (hbound j (u-w)).trans_lt hnear
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans_lt ?_)
  change ‖Z j u‖ < ε
  rw [← sub_add_cancel (Z j u) (Z j w),← map_sub]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hmove (hj w hw)).trans_eq (add_halves ε))

end QG.Scalar.Scattering
