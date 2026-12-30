import QG.Cutoffs.Trial
import QG.Recognition.Resolvent
import QG.Recognition.Stone

/-! Resolvents of the unsubtracted operators at i. Strong convergence is
tested on the image of a core, and then used on both coordinates of moving
graphs. The energy PVM of an oscillator is for its shifted operator. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}

theorem rawResolventBound (A : ScalarModel.Oscillator H hbar g s) : ‖resolvent A‖ ≤ 1 :=
  boundedNorm A.dyn.energy (inverseBB (f := fun e => e + A.bottom)
    (continuous_id.add continuous_const)) zero_le_one (inverseBound _)

theorem rawInverse (A : ScalarModel.Oscillator H hbar g s) (v : H.E) :
    Graph A.raw (resolvent A v) (v + Complex.I • resolvent A v) := by
  let R := inverseShift (fun e => e + A.bottom)
  let z := Complex.I - (A.bottom : ℂ)
  have hR : IsBoundedBorel R := inverseBB (continuous_id.add continuous_const)
  have hm : freq * R = 1 + z • R := by
    funext e
    have he := mul_inv_cancel₀ (shiftNe (e + A.bottom))
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      R, inverseShift, freq, z]
    rw [Complex.ofReal_add] at he ⊢
    linear_combination he
  let B := A.dyn.energy
  let _ := B.finite v
  have hb := bbAdd bbOne (bbSmul z hR)
  have hf := multOnBounded B freqMeas hR (by rw [hm]; exact hb) v
  rw [hm, boundedEval B hb, boundedEval B hR] at hf
  let L : Recognition.Represents (fromSpectral B).action v (B.law v) :=
    (fromSpectral B).repr v
  change Graph _ (L.vec _) (L.vec (1 + z • R)) at hf
  rw [L.add (bbLp _ bbOne) (bbLp _ (bbSmul z hR)), L.smul _ (bbLp _ hR), L.one] at hf
  have hs : Graph A.raw (L.vec R) (v + z • L.vec R + A.bottom • L.vec R) :=
    (A.shifted _ _).mp hf
  change Graph A.raw (B.bounded R v) (v + Complex.I • B.bounded R v)
  rw [boundedEval B hR]
  rw [sub_smul, Complex.coe_smul, ← add_sub_assoc, sub_add_cancel] at hs
  exact hs

theorem rawGraph (A : ScalarModel.Oscillator H hbar g s) (x y : H.E) :
    Graph A.raw x y ↔ resolvent A (y - Complex.I • x) = x := by
  have hs : A.raw.IsFormalAdjoint A.raw := by
    have ht := LinearPMap.adjoint_isFormalAdjoint A.selfAdjoint.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp A.selfAdjoint] at ht
  have hr := rawInverse A (y - Complex.I • x)
  constructor
  · intro h
    exact symmetricShift hs hr h (add_sub_cancel_right _ _)
  · intro h
    rwa [h, sub_add_cancel] at hr

variable {ι : Type} {l : Filter ι} {A : ι → ScalarModel.Oscillator H hbar g s}
  {B : ScalarModel.Oscillator H hbar g s}

/-- Membership of a limiting graph point in the closure suffices. The finite
operators only need to agree asymptotically on each of the core inputs. -/
theorem rawResolventOfCore {core : Set (H.E × H.E)}
    (hd : ∀ x y, Graph B.raw x y → (x,y) ∈ closure core)
    (hc : ∀ p ∈ core, ∃ y : ι → H.E, (∀ᶠ i in l, Graph (A i).raw p.1 (y i)) ∧
      Tendsto y l (𝓝 p.2)) (v : H.E) :
    Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)) := by
  let x := resolvent B v
  let y := v + Complex.I • x
  have hmem : (x,y) ∈ closure core := hd _ _ (rawInverse B v)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨⟨u,w⟩, hw, hnear⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hnear
  obtain ⟨f, hg, hf⟩ := hc _ hw
  filter_upwards [hg, Metric.tendsto_nhds.mp hf (ε / 4) (by positivity)] with i hi hfi
  have hc' : dist (resolvent (A i) v) u ≤ dist v (f i - Complex.I • u) := by
    have hr := (rawGraph (A i) u (f i)).mp hi
    conv_lhs => rhs; rw [← hr]
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact ((resolvent (A i)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (rawResolventBound _))
  have hh : dist v (f i - Complex.I • u) ≤ dist y (f i) + dist x u := by
    have ht := dist_sub_sub_le y (Complex.I • x) (f i) (Complex.I • u)
    rw [show y - Complex.I • x = v by exact add_sub_cancel_right _ _,
      dist_smul₀, Complex.norm_I, one_mul] at ht
    exact ht
  change dist (resolvent (A i) v) x < ε
  change dist x u < _ ∧ dist y w < _ at hnear
  change dist (f i) w < _ at hfi
  rw [dist_comm] at hfi
  apply lt_of_le_of_lt (dist_triangle _ u _)
  rw [dist_comm u x]
  linarith [dist_triangle y w (f i)]

/-- Lifting an arbitrary raw graph pair by the actual resolvents. -/
theorem rawRecovery (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    {x y : H.E} (h : Graph B.raw x y) :
    ∃ f k : ι → H.E, (∀ i, Graph (A i).raw (f i) (k i)) ∧
      Tendsto f l (𝓝 x) ∧ Tendsto k l (𝓝 y) := by
  let v := y - Complex.I • x
  have hx := hr v
  rw [show resolvent B v = x from (rawGraph B _ _).mp h] at hx
  refine ⟨_, _, fun i => rawInverse (A i) v, hx, ?_⟩
  simpa only [v, sub_add_cancel] using (hx.const_smul Complex.I).const_add v

theorem rawGraphLimit [l.NeBot]
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    {x y : ι → H.E} {v w : H.E} (hg : ∀ᶠ i in l, Graph (A i).raw (x i) (y i))
    (hx : Tendsto x l (𝓝 v)) (hy : Tendsto y l (𝓝 w)) : Graph B.raw v w := by
  apply (rawGraph B v w).mpr
  have hm := movingInput (fun i => rawResolventBound (A i)) hr (hy.sub (hx.const_smul Complex.I))
  exact tendsto_nhds_unique (hm.congr' (hg.mono fun i hi => (rawGraph (A i) _ _).mp hi)) hx

theorem shiftedGraphLimit [l.NeBot]
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom))
    {x y : ι → H.E} {v w : H.E}
    (hg : ∀ᶠ i in l, Graph (A i).dyn.energy.operator (x i) (y i))
    (hx : Tendsto x l (𝓝 v)) (hy : Tendsto y l (𝓝 w)) : Graph B.dyn.energy.operator v w :=
  (B.shifted _ _).mpr (rawGraphLimit hr (hg.mono fun i hi => ((A i).shifted _ _).mp hi)
    hx (hy.add (hb.smul hx)))

/-- The reference is a finite Hermite sum and has converging raw images.
The second inequality passes on all of the limiting domain by graph recovery. -/
theorem trialLimit [l.NeBot] {u : H.E} {κ Δ : ℝ}
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (ht : ∀ᶠ i in l, Trial (A i) u κ Δ)
    {y : ι → H.E} {w : H.E} (hg : ∀ᶠ i in l, Graph (A i).raw u (y i))
    (hy : Tendsto y l (𝓝 w)) : Trial B u κ Δ := by
  obtain ⟨_, h⟩ := ht.exists
  refine ⟨h.gap, h.unit, ⟨w, rawGraphLimit hr hg tendsto_const_nhds hy, ?_⟩, ?_⟩
  · apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hy))
    filter_upwards [ht, hg] with i hi hgi
    obtain ⟨z, hz, hc⟩ := hi.trial
    have he := (A i).raw.mem_graph_snd_inj
      (graphMem.mp hgi) (graphMem.mp hz) rfl
    simpa only [Function.comp_apply, he] using hc
  · intro v z hv
    obtain ⟨f,k,hfk,hf,hk⟩ := rawRecovery hr hv
    have hi := ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hf).norm.pow 2
    have hn := hf.norm.pow 2
    exact le_of_tendsto_of_tendsto
      ((hn.const_mul κ).add ((hn.sub hi).const_mul Δ))
      ((Complex.continuous_re.tendsto _).comp (hf.inner (𝕜 := ℂ) hk))
      (ht.mono fun i hi => hi.floor _ _ (hfk i))

end QG.Cutoffs
