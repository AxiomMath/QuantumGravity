import QG.Spectral.Transport

/-! Volume I · The two maps. The input and output orders in the two graph bounds may
differ. Cut spectrally before using the inverse bound. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition

variable {H : Hilbert} {A : Spectrum H} {B : Unitary H H} {u : Label → H.E}

/-- The shear in the graph norms of Volume I. -/
def PowerCore (A : Spectrum H) (u : Label → H.E) : Prop :=
  ∀ p : ℝ, 0 ≤ p → (∀ z, u z ∈ (A.power p).domain) ∧
    ∀ v : (A.power p).domain, ∀ ε > (0 : ℝ),
      ∃ w : (A.power p).domain, (w : H.E) ∈ Submodule.span ℂ (Set.range u) ∧
        ‖A.power p v - A.power p w‖ < ε

theorem identityControl (A : Spectrum H) :
    GraphControl A (LinearIsometryEquiv.refl ℂ H.E) :=
  fun p hp => ⟨p, 1, hp, one_pos, fun v => ⟨_, ⟨v.property, rfl⟩, (one_mul _).ge⟩⟩

private theorem powerMeas (p : ℝ) : Measurable (fun e : ℝ => (((1+e)^p : ℝ) : ℂ)) := by
  fun_prop

private theorem projectGraph {f : ℝ → ℂ} (hf : Measurable f) {s : Set ℝ}
    (hs : MeasurableSet s) {v w : H.E} (h : Graph (A.mult f) v w) :
    Graph (A.mult f) (A.P s v) (A.P s w) := by
  rw [graphCuts A hf] at h ⊢
  refine ((A.P s).continuous.tendsto w |>.comp h).congr fun n => ?_
  rw [Function.comp_apply, ← boundedInd A hs, boundedMul A (indBB hs) (cutBB hf n),
    boundedMul A (cutBB hf n) (indBB hs), mul_comm]

/-- Approximate an order-p vector in order p by a vector of any prescribed
order q. The spectral band used here is that of the q multiplier. -/
private theorem raiseOrder (p q : ℝ) (v : (A.power p).domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : (A.power q).domain, ∃ t : H.E, Graph (A.power p) y t ∧
      ‖A.power p v - t‖ < δ := by
  have hl := (fromSpectral A).bandLimit (powerMeas q) (A.power p v)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hl δ hδ).exists
  let s := band (fun e : ℝ => (((1+e)^q : ℝ) : ℂ)) n
  have hm : A.P s v ∈ (A.power q).domain := by
    rw [Spectrum.power, canonicalMult A (powerMeas q)]
    exact ((fromSpectral A).bandGraph (powerMeas q) v n).choose
  refine ⟨⟨_, hm⟩, A.P s (A.power p v),
    projectGraph (powerMeas p) (bandMeas (powerMeas q) n) ⟨v.property, rfl⟩, ?_⟩
  rwa [← dist_eq_norm, dist_comm]

private theorem spanMap {v : H.E} (hv : v ∈ Submodule.span ℂ (Set.range u))
    (B : Unitary H H) : B v ∈ Submodule.span ℂ (Set.range (B ∘ u)) := by
  let f := B.toLinearEquiv.toLinearMap
  rw [Set.range_comp]
  change f v ∈ Submodule.span ℂ (f '' Set.range u)
  rw [← Submodule.map_span]
  exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩

theorem movePowerCore (core : PowerCore A u) (forward : GraphControl A B)
    (backward : GraphControl A B.symm) : PowerCore A (B ∘ u) := by
  intro p hp
  obtain ⟨q, C, hq, hC, hB⟩ := forward p hp
  have hc := core q hq
  refine ⟨fun z => (hB ⟨_, hc.1 z⟩).choose_spec.1.choose, ?_⟩
  intro v ε hε
  obtain ⟨r, _, _, _, hI⟩ := backward q hq
  obtain ⟨y, t, ht, ey⟩ := raiseOrder p r v (half_pos hε)
  let x : (A.power q).domain := ⟨B.symm y, (hI y).choose_spec.1.choose⟩
  obtain ⟨w, hw, ew⟩ := hc.2 x (ε / 2 / C) (by positivity)
  obtain ⟨d, hd, ed⟩ := hB (x - w)
  have hdiff : B ((x - w : (A.power q).domain) : H.E) = (y : H.E) - B w := by
    rw [Submodule.coe_sub, map_sub]
    exact congrArg (· - B w) (B.apply_symm_apply _)
  rw [hdiff] at hd
  have graph : Graph (A.power p) (B w) (t - d) := by
    have g := (A.power p).graph.sub_mem (graphMem.mp ht) (graphMem.mp hd)
    rw [Prod.mk_sub_mk, sub_sub_cancel] at g
    exact graphMem.mpr g
  obtain ⟨hm, he⟩ := graph
  refine ⟨⟨B w, hm⟩, spanMap hw B, ?_⟩
  rw [he, sub_sub_eq_add_sub, add_sub_right_comm]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [LinearPMap.map_sub, mul_comm] at ed
  have small := ed.trans_lt ((lt_div_iff₀ hC).mp ew)
  linarith

private theorem halfPower (hp : A.nonnegative) :
    A.power (1/2) = A.mult liftForm := by
  apply graphExt
  intro v w
  rw [Spectrum.power, graphCuts A (powerMeas _), graphCuts A liftMeas]
  have eq (n : ℕ) :
      A.bounded (cut (fun e : ℝ => (((1+e)^(1/2 : ℝ) : ℝ) : ℂ)) n) v =
        A.bounded (cut liftForm n) v := by
    apply boundedCongr A (cutBB (powerMeas _) _) (cutBB liftMeas _)
    filter_upwards [positiveAE hp v] with e he
    simp [cut, band, Set.indicator, liftForm, scaleForm, max_eq_right he, Real.sqrt_eq_rpow]
  simp_rw [eq]

/-- The physical form core follows from the two graph estimates on the
relative map and the all-power cut core, with the true energy transport. -/
theorem physicalCore {hbar : ℝ} (D : Dynamics H hbar) (S : Unitary H H)
    (energy : Transported D.energy A S) (positive : A.nonnegative)
    (prep : ∀ z, S (D.displaced z) = B (u z))
    (core : PowerCore A u) (forward : GraphControl A B) (backward : GraphControl A B.symm) :
    FormCore D := by
  have hc := movePowerCore core forward backward (1/2) (by norm_num)
  rw [halfPower positive, show B ∘ u = S ∘ D.displaced from funext fun z => (prep z).symm] at hc
  have mem (v : H.E) : v ∈ D.energy.root.domain ↔ S v ∈ (A.mult liftForm).domain :=
    (rootIffLift D.positive v).trans (Spectral.transportMem energy liftMeas v)
  have image (v : D.energy.root.domain) :
      A.mult liftForm ⟨S v, (mem v).mp v.property⟩ = S (formEmbedding D.positive v) :=
    graphValue ((Spectral.transportGraph energy liftMeas _ _).mp
      (formEmbeddingGraph D.positive v)) _
  refine ⟨fun z => (mem _).mpr (hc.1 z), ?_⟩
  intro v ε hε
  obtain ⟨⟨w, hw⟩, hs, he⟩ := hc.2 ⟨_, (mem _).mp v.property⟩ ε hε
  obtain ⟨w, rfl⟩ := S.surjective w
  let y : D.energy.root.domain := ⟨w, (mem w).mpr hw⟩
  refine ⟨y, ?_, ?_⟩
  · have hspan := spanMap hs S.symm
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hspan
  · change ‖A.mult liftForm _ - A.mult liftForm ⟨S y, (mem y).mp y.property⟩‖ < ε at he
    rw [image v, image y, ← map_sub, S.norm_map] at he
    rw [← formDist D.positive, dist_eq_norm]
    exact pow_lt_pow_left₀ he (norm_nonneg _) (by decide)

end QG.Witness
