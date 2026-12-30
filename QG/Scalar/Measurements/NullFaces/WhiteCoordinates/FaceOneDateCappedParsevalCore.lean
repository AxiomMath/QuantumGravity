import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedScreenParseval
import QG.Spectral.Core

/-! A graph core in the original capped physical Fock. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private cappedJointWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure
open private OneDateLadder.graph_smul from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent

/-- Bounded commuting coherent columns at parameter one span a core
of the original first capped energy graph, for every admissible cap. -/
theorem oneDateCapped_annularCore {H : Hilbert} (S : Sectors H) {h D : ℝ}
    (hh : 0 ≤ h) (hD : 1 ≤ D) :
    S.AnnularCore 1 ((oneDateCappedJointSpectrum S h D).power 1) := by
  let F := faceStepEnergyShell _ (cappedJointWeight_measurable h D)
  let r (n : ℕ) (k : Shell n) := powerSymbol 1 (F.value n k)
  let A := (oneDateCappedJointSpectrum S h D).power 1
  have hMeas (n : ℕ) : Measurable (r n) := (powerMeas 1).comp (F.measurable n)
  have hPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : r n (k ∘ σ) = r n k :=
    congrArg (powerSymbol 1) (F.perm n σ k)
  have hGraph : ∀ v w, Graph A v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = r n k • S.wave n v k :=
    F.spectral_graph S (powerMeas 1)
  have hBound (_R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ j, ‖k j‖ ≤ _R) → ‖r n k‖ ≤ C ^ (n+1) := by
    refine ⟨1+D, by linarith, fun n k _ => ?_⟩
    have hZero : 0 ≤ F.value n k := by
      change 0 ≤ ∑ j : Fin n, min D (1 + h * ‖k j‖)
      exact Finset.sum_nonneg fun j _ => le_min (by linarith) (by positivity)
    have hUpper : F.value n k ≤ (n : ℝ) * D := by
      change ∑ j : Fin n, min D (1 + h * ‖k j‖) ≤ _
      exact (Finset.sum_le_sum fun j _ => min_le_left D (1 + h * ‖k j‖)).trans_eq (by simp)
    have hB := one_add_mul_le_pow (show -2 ≤ D by linarith) n
    change ‖powerSymbol 1 (F.value n k)‖ ≤ _
    rw [powerSymbol, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg zero_le_one hZero)]
    exact (add_le_add_right hUpper 1).trans
      (hB.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ n)))
  refine ⟨Submodule.span_le.mpr ?_, PowerCore.graph_approx S one_pos A r hMeas hPerm hBound hGraph⟩
  rintro _ ⟨z, hz, rfl⟩
  exact PowerCore.expVec_mem_domain S one_pos A r hMeas hPerm hBound hGraph hz

/-- The annular coherent span is a graph core in the closed-graph sense. -/
theorem oneDateCapped_isGraphCore {H : Hilbert} (S : Sectors H) {h D : ℝ}
    (hh : 0 ≤ h) (hD : 1 ≤ D) :
    IsGraphCore ((oneDateCappedJointSpectrum S h D).power 1) (S.annularSpan 1 : Set H.E) := by
  let A := oneDateCappedJointSpectrum S h D
  intro v w
  constructor
  · intro hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hApprox⟩ := (oneDateCapped_annularCore S hh hD).2 ⟨v,hv.choose⟩ ε hε
    rw [hv.choose_spec] at hApprox
    have hSmall {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x^2 + y^2 < ε^2) :
        x < ε ∧ y < ε := by
      constructor <;> apply (sq_lt_sq₀ (by assumption) hε.le).mp <;>
        nlinarith only [hxy, sq_nonneg x, sq_nonneg y]
    obtain ⟨h1,h2⟩ := hSmall (norm_nonneg _) (norm_nonneg _) hApprox
    refine ⟨(u, A.power 1 u), ⟨hu, ⟨u.property, rfl⟩⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    change dist v (u : H.E) < ε ∧ dist w (A.power 1 u) < ε
    rw [dist_eq_norm, dist_eq_norm]
    exact ⟨h1,h2⟩
  · intro hv
    exact graphMem.mpr (closure_minimal (fun _ h => graphMem.mp h.2)
      (powerClosed A 1) hv)

/-- The normalized ladder graphs are equivalent to the original pair of
Stone graphs at the recovered Cartesian outputs. -/
theorem oneDateLadder_graph_iff {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) (v a b : H.E) :
    L.graph v a b ↔
      Graph L.X.operator v (Complex.I • (a-b)) ∧ Graph L.Y.operator v (a+b) := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl,rfl⟩
    have hI : ∀ w : H.E, Complex.I • (Complex.I • w) = -w := by
      intro w
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    constructor
    · convert hx using 1
      simp only [smul_sub, smul_add, smul_comm Complex.I (1/2 : ℂ), hI]
      module
    · convert hy using 1
      module
  · rintro ⟨hx,hy⟩
    refine ⟨_,_,hx,hy,?_,?_⟩ <;> rw [smul_smul, Complex.I_mul_I, neg_one_smul] <;> module

private theorem ladder_graph_unique {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) {v a b a' b' : H.E}
    (h₁ : L.graph v a b) (h₂ : L.graph v a' b') : a = a' ∧ b = b' := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := h₁
  obtain ⟨x',y',hx',hy',rfl,rfl⟩ := h₂
  rw [graphUnique hx hx', graphUnique hy hy']
  exact ⟨rfl,rfl⟩

private theorem ladder_graph_add {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) {v a b w c d : H.E}
    (hv : L.graph v a b) (hw : L.graph w c d) :
    L.graph (v+w) (a+c) (b+d) := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := hv
  obtain ⟨x',y',hx',hy',rfl,rfl⟩ := hw
  refine ⟨x+x',y+y', graphMem.mpr (L.X.operator.graph.add_mem (graphMem.mp hx) (graphMem.mp hx')),
    graphMem.mpr (L.Y.operator.graph.add_mem (graphMem.mp hy) (graphMem.mp hy')), ?_,?_⟩ <;> module

private theorem ladder_iterated_core {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) (L : OneDateLadder S f) {v : H.E} (hv : v ∈ S.annularSpan 1) :
    ∃ a b aa ba ab bb, L.graph v a b ∧ L.graph a aa ba ∧ L.graph b ab bb := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, _, rfl⟩ := hv
    have hg := amplitude_valid one_pos z
    obtain ⟨b, hb, hB⟩ := oneDateLadder_coherent hf hg L
    obtain ⟨bb, hbb, _⟩ := oneDateLadder_on_coherentCreator hf hf hg L hB
    exact ⟨_,_,_,_,_,_,hb, OneDateLadder.graph_smul L _ hb, hbb⟩
  | zero =>
    have hz : L.graph 0 0 0 := (oneDateLadder_graph_iff L 0 0 0).mpr (by
      simpa only [sub_zero, smul_zero, add_zero] using
        And.intro (graphMem.mpr L.X.operator.graph.zero_mem) (graphMem.mpr L.Y.operator.graph.zero_mem))
    exact ⟨0,0,0,0,0,0,hz,hz,hz⟩
  | add v w _ _ hv hw =>
    obtain ⟨a,b,aa,ba,ab,bb,h,hA,hB⟩ := hv
    obtain ⟨c,d,ac,bc,ad,bd,h',hC,hD⟩ := hw
    exact ⟨_,_,_,_,_,_,ladder_graph_add L h h', ladder_graph_add L hA hC, ladder_graph_add L hB hD⟩
  | smul c v _ hv =>
    obtain ⟨a,b,aa,ba,ab,bb,h,hA,hB⟩ := hv
    exact ⟨_,_,_,_,_,_,OneDateLadder.graph_smul L c h,
      OneDateLadder.graph_smul L c hA, OneDateLadder.graph_smul L c hB⟩

end QG.Scalar.Laboratory
