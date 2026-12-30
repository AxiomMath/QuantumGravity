import QG.Witness.DenseProbes

/-! The only time samples here are rational. Their scalar entries
are bounded by one, even when the finite energy is unbounded. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {hbar : ℝ} {H : Hilbert} {D : Dynamics H hbar} {V : Values H}

def waitPair (D : Dynamics H hbar) (u v : Label) (t : ℝ) : ℂ :=
  ⟪D.displaced u,D.S.act (.wait t) (D.displaced v)⟫_ℂ

theorem waitPairBound (D : Dynamics H hbar) (u v : Label) (t : ℝ) :
    ‖waitPair D u v t‖ ≤ 1 := by
  unfold waitPair
  apply (norm_inner_le_norm _ _).trans
  simp only [Dynamics.displaced,LinearIsometryEquiv.norm_map,vacuumNorm,mul_one,le_refl]

def firstEnergy (X : Values H) (u : Label) : H.E :=
  X 1 [.energy,.disp 0] (waitSample u 0)

theorem firstEnergyGraph (h : Runs D V) (u : Label) :
    Graph D.energy.operator (D.displaced u) (firstEnergy V u) := by
  rw [← probe_eq h]
  exact h.step 1 .energy [.disp 0] (waitSample u 0)

variable {A : Arrays hbar} {C : Continuum hbar} {f : ℕ → Label}
    {J : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)}

def RationalPairs (A : Arrays hbar) (C : Continuum hbar) (f : ℕ → Label) : Prop :=
  ∀ j k (q : ℚ), Tendsto (fun i => waitPair (A.osc i).dyn (f j) (f k) q)
    A.grid.tail (𝓝 (waitPair C.D (f j) (f k) q))

namespace RationalPairs
variable (h : RationalPairs A C f)
include h

theorem gram (j k : ℕ) :
    Tendsto (fun i => ⟪(A.osc i).dyn.displaced (f j),(A.osc i).dyn.displaced (f k)⟫_ℂ)
      A.grid.tail (𝓝 ⟪C.D.displaced (f j),C.D.displaced (f k)⟫_ℂ) := by
  simpa only [waitPair,Rat.cast_zero,waitZero] using h j k 0

variable (hf : DenseRange f) (hv : ProbeLimits A C J f)
include hf hv

theorem atRational (k : ℕ) (q : ℚ) :
    Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait q) ((A.osc i).dyn.displaced (f k))))
      A.grid.tail (𝓝 (C.D.S.act (.wait q) (C.D.displaced (f k)))) := by
  apply tendstoOnMovingTotal (totalOfDense C hf) hv
  · simp only [Dynamics.displaced,LinearIsometryEquiv.norm_map,vacuumNorm]
    exact tendsto_const_nhds
  intro j
  simp only [Function.comp_apply,LinearIsometryEquiv.inner_map_map]
  exact h j k q

variable (hb : WordBounds A.grid.tail X) (hx : ∀ i, Runs (A.osc i).dyn (X i))
include hb hx

theorem atReal (k : ℕ) (t : ℝ) :
    Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait t) ((A.osc i).dyn.displaced (f k))))
      A.grid.tail (𝓝 (C.D.S.act (.wait t) (C.D.displaced (f k)))) := by
  refine denseExtension (X := fun i s => J i
    ((A.osc i).dyn.S.act (.wait s) ((A.osc i).dyn.displaced (f k))))
    Rat.denseRange_cast (waitContinuous C _) (h.atRational hf hv k) ?_ t
  intro s ε hε
  let u := f k
  obtain ⟨M,hM⟩ := hb 1 [.energy,.disp 0] {waitSample u 0} isCompact_singleton
  have he : Tendsto (fun a : ℝ => |a-s| * (M/hbar)) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => |a-s| * (M/hbar)) := by fun_prop
    simpa only [sub_self,abs_zero,zero_mul] using hc.tendsto s
  filter_upwards [hM.prod_mk (he.eventually_lt_const hε)] with p hp
  rw [LinearIsometryEquiv.dist_map]
  have hi : ‖firstEnergy (X p.1) u‖ ≤ M := hp.1 _ (Set.mem_singleton _)
  exact (waitStep (firstEnergyGraph (hx p.1) u) _ _).trans_lt
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi C.D.S.hbar_pos.le)
      (abs_nonneg _)).trans_lt hp.2)

theorem waits : WaitLimits A C J := by
  intro z t
  let V := fun i => conjugate (J i) ((A.osc i).dyn.S.act (.wait t))
  have hs (x) : Tendsto (fun i => V i x) A.grid.tail (𝓝 (C.D.S.act (.wait t) x)) := by
    apply strongOnTotal (totalOfDense C hf) V _ _ x
    intro k
    have ht := h.atReal hf hv hb hx k t
    refine ht.congr_dist ?_
    simp only [Function.comp_apply,← conjugate_apply,V,LinearIsometryEquiv.dist_map]
    exact tendsto_iff_dist_tendsto_zero.mp (hv k)
  refine (hs (C.D.displaced z)).congr_dist ?_
  simp only [V,← conjugate_apply,LinearIsometryEquiv.dist_map,dist_comm (C.D.displaced z)]
  exact tendsto_iff_dist_tendsto_zero.mp (hv.all hf hb hx z)

end RationalPairs

theorem rationalOfWaits (h : WaitLimits A C J) (f : ℕ → Label) :
    RationalPairs A C f := by
  intro j k q
  simpa only [waitPair,LinearIsometryEquiv.inner_map_map] using
    (h.translates (f j)).inner (𝕜 := ℂ) (h (f k) q)

end QG.Witness
