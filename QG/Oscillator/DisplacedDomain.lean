import QG.Oscillator.Shifted
import QG.Spectral.Calculus

/-! Transfer from the Hermite graph to the full domain of a displaced Weyl polynomial. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Oscillator
open ScalarModel

variable {H K : Hilbert} {hbar : ℝ} {g s : ℕ}

/-- Extend a graph estimate from a linear family to every point of its graph closure. -/
theorem graph_transfer_of_core_bound {P : Type*} [AddCommGroup P] [Module ℂ P]
    {T : PartialOp K} (hT : T.IsClosed) (i a : P →ₗ[ℂ] H.E) (b : P →ₗ[ℂ] K.E)
    (D : H.E →L[ℂ] K.E) (C : ℝ) (hgraph : ∀ p, Graph T (D (i p)) (b p))
    (hbound : ∀ p, ‖b p‖ ≤ C * (‖a p‖ + ‖i p‖)) {v w : H.E}
    (hv : (v, w) ∈ closure (Set.range fun p => (i p, a p))) :
    ∃ y, Graph T (D v) y ∧ ‖y‖ ≤ C * (‖w‖ + ‖v‖) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose p hp using fun k => Set.mem_range.mp (hu k)
  have hlim' : Tendsto (fun k => (i (p k), a (p k))) atTop (𝓝 (v, w)) := hlim.congr fun k => (hp k).symm
  have hi : Tendsto (fun k => i (p k)) atTop (𝓝 v) := (continuous_fst.tendsto _).comp hlim'
  have ha : Tendsto (fun k => a (p k)) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hlim'
  have hc : CauchySeq fun k => b (p k) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hdi := cauchySeq_iff_tendsto_dist_atTop_0.mp hi.cauchySeq
    have hda := cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq
    refine squeeze_zero (g := fun j => C * (dist (a (p j.1)) (a (p j.2)) + dist (i (p j.1)) (i (p j.2))))
      (fun _ => dist_nonneg) (fun j => ?_) ?_
    · simpa only [map_sub, dist_eq_norm] using hbound (p j.1 - p j.2)
    · simpa only [add_zero, mul_zero] using (hda.add hdi).const_mul C
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, Recognition.graphMem.mpr ?_, ?_⟩
  · exact IsClosed.mem_of_tendsto hT (((D.continuous.tendsto v).comp hi).prodMk_nhds hy)
      (.of_forall fun k => Recognition.graphMem.mp (hgraph (p k)))
  · exact le_of_tendsto_of_tendsto' hy.norm ((ha.norm.add hi.norm).const_mul C) fun k => hbound (p k)

variable (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))

private theorem displaced_core_rep (z : Label) (p : CorePoly (g + s)) :
    Represents U (disp hh B U z (core hh U p))
      (schwartzDisp hbar (B.project z.1) (B.project z.2) (schwartzRealize hh p)) := by
  have hU : U (disp hh B U z (core hh U p)) =
      weylCoord hbar (B.project z.1) (B.project z.2) ((schwartzRealize hh p).toLp 2 volume) := by
    simp only [disp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, core_coord]
    rfl
  unfold Represents
  rw [hU, ← schwartzDisp_toLp]
  exact (schwartzDisp hbar (B.project z.1) (B.project z.2) (schwartzRealize hh p)).coeFn_toLp 2 volume

/-- The graph action on each displaced Hermite core vector. -/
theorem displaced_core_graph {A : PartialOp H} (q : SymbolPoly (g + s)) (hA : IsSelfAdjoint A)
    (hcore : OnCore A U hbar (fun f w => Represents U w (quantize hbar q f)))
    (z : Label) (p : CorePoly (g + s)) :
    Graph A (disp hh B U z (core hh U p))
      (disp hh B U z (core hh U (shiftQuant hbar (offset (B.project z.1) (B.project z.2)) q p))) := by
  let f := schwartzDisp hbar (B.project z.1) (B.project z.2) (schwartzRealize hh p)
  apply (schwartz_closure hh q hA hcore _ _).mpr
  apply subset_closure
  refine ⟨f, displaced_core_rep hh B U z p, ?_⟩
  have he : (schwartzQuantize hbar q f : Wave (g + s)) = quantize hbar q f :=
    funext (schwartzQuantize_apply hbar q f)
  rw [← he]
  dsimp only [f]
  rw [schwartzQuantize_disp hh]
  exact displaced_core_rep hh B U z _

/-- Graph control by the degree weight implies that every Weyl displacement preserves the domain. -/
theorem displaced_domain {A : PartialOp H} (q : SymbolPoly (g + s)) (hA : IsSelfAdjoint A)
    (hcore : OnCore A U hbar (fun f w => Represents U w (quantize hbar q f)))
    (d : ℕ) (hq : ∀ a ∈ q, a.2.length ≤ d)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ p,
      ‖core hh U (weight hh U (halfWeight d) p)‖ ≤ C * (‖core hh U (polyQuant hbar q p)‖ + ‖core hh U p‖)) :
    ∀ z x, x ∈ A.domain → disp hh B U z x ∈ A.domain := by
  obtain ⟨C, hC, hbound⟩ := hb
  intro z x hx
  let R := max ‖B.project z.1‖ ‖B.project z.2‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  let r := offset (B.project z.1) (B.project z.2)
  have hr : ∀ v, |r v| ≤ R := by
    intro v
    cases v with
    | inl j =>
      change |B.project z.1 j| ≤ _
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (B.project z.1) j).trans (le_max_left _ _)
    | inr j =>
      change |B.project z.2 j| ≤ _
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (B.project z.2) j).trans (le_max_right _ _)
  obtain ⟨C', hC', hshift⟩ := shiftQuant_bound hh U q d hq R hR
  let D := (disp hh B U z).toContinuousLinearEquiv.toContinuousLinearMap
  let i := core hh U
  let a := i.comp (polyQuant hbar q)
  let b := D.toLinearMap.comp (i.comp (shiftQuant hbar r q))
  have hgraph (p : CorePoly (g + s)) : Graph A (D (i p)) (b p) :=
    displaced_core_graph hh B U q hA hcore z p
  have hnorm (p : CorePoly (g + s)) : ‖b p‖ ≤ (C' * C) * (‖a p‖ + ‖i p‖) := by
    change ‖disp hh B U z (core hh U (shiftQuant hbar r q p))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, mul_assoc]
    exact (hshift r hr p).trans (mul_le_mul_of_nonneg_left (hbound p) hC')
  obtain ⟨w, hw⟩ := Spectral.graphExists.mp hx
  have hclose := ((onCore_iff hh U A q).mp hcore x w).mp hw
  obtain ⟨_, hy, _⟩ := graph_transfer_of_core_bound hA.isClosed i a b D (C' * C) hgraph hnorm hclose
  exact hy.choose

end QG.Oscillator
