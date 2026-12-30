import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalCore
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Annihilation Parseval on the maximal capped graph test. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

open private ladder_graph_add ladder_graph_unique ladder_iterated_core
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalCore
open private OneDateLadder.graph_smul from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent
open private cappedJointSpectrum_positive from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyPowers

private theorem ladder_graph_sub {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) {v a b w c d : H.E}
    (hv : L.graph v a b) (hw : L.graph w c d) :
    L.graph (v-w) (a-c) (b-d) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    ladder_graph_add L hv (OneDateLadder.graph_smul L (-1) hw)

private theorem norm_sq_le_graph_test {H : Hilbert} {A : Spectrum H}
    (hA : A.nonnegative) {v y : H.E} (hy : Graph (A.power 1) v y) :
    (⟪v, y-v⟫_ℂ).re ≤ 2 * ‖y‖^2 := by
  obtain ⟨z, hz, hz'⟩ := powerMono hA zero_le_one hy
  rw [powerZero] at hz
  rw [← hz] at hz'
  calc
    _ ≤ ‖⟪v,y-v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖y-v‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖y‖+‖y‖) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add_right hz' _)
    _ = _ := by ring

private theorem cap_form_core {H : Hilbert} (S : Sectors H) {ι : Type*}
    (B : HilbertBasis ι ℂ dialScreen) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    (L : ∀ i, OneDateLadder S (oneDateCappedScreenProbe h D (B i)))
    {v : H.E} {a b : ι → H.E} (hv : ∀ i, (L i).graph v (a i) (b i))
    {z : H.E} (hz : z ∈ S.annularSpan 1) :
    ∀ {y : H.E}, Graph ((oneDateCappedJointSpectrum S h D).power 1) z y →
    ∀ {l m : ι → H.E}, (∀ i, (L i).graph z (l i) (m i)) →
      HasSum (fun i => ⟪a i, l i⟫_ℂ) ⟪v, y-z⟫_ℂ := by
  let A := oneDateCappedJointSpectrum S h D
  let V := S.annularSpan 1
  have hA : V ≤ (A.power 1).domain := (oneDateCapped_annularCore S hh hD).1
  have hL (z' : H.E) (hz' : z' ∈ V) :
      ∃ l m : ι → H.E, ∀ i, (L i).graph z' (l i) (m i) := by
    choose l m aa ba ab bb hGraph using fun i =>
      ladder_iterated_core S (oneDateCappedScreenProbe_valid h D (B i)) (L i) hz'
    exact ⟨l,m,fun i => (hGraph i).1⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, _, rfl⟩ := hz
    intro y hy l m hl
    obtain ⟨l',m',d,r,hRows,hSum⟩ :=
      oneDateCappedScreen_coherentRowSum S B hh hD (amplitude_valid one_pos p) hy L
    have he (i : ι) : l i = l' i := (ladder_graph_unique (L i) (hl i) (hRows i).1).1
    have hAdj (i : ι) : ⟪v, r i⟫_ℂ = ⟪a i, l i⟫_ℂ := by
      rw [he i, ← inner_conj_symm (𝕜 := ℂ) v, oneDateLadder_creator_pair (L i) (hRows i).2 (hv i),
        inner_conj_symm]
    exact ((innerSL ℂ v).hasSum hSum).congr_fun fun i => (hAdj i).symm
  | zero =>
    intro y hy l m hl
    have hZ : Graph (A.power 1) (0 : H.E) 0 := graphMem.mpr (A.power 1).graph.zero_mem
    rw [graphUnique hy hZ]
    have hl0 (i : ι) : l i = 0 := by
      obtain ⟨a',b',aa,ba,ab,bb,h',_,_⟩ :=
        ladder_iterated_core S (oneDateCappedScreenProbe_valid h D (B i)) (L i) V.zero_mem
      have h0 : (L i).graph 0 0 0 := by simpa only [zero_smul] using OneDateLadder.graph_smul (L i) 0 h'
      exact (ladder_graph_unique (L i) (hl i) h0).1
    simp only [hl0, inner_zero_right, sub_zero]
    exact hasSum_zero
  | add x z hx hz ihX ihZ =>
    intro y hy l m hl
    obtain ⟨lx,mx,hxL⟩ := hL x hx
    obtain ⟨lz,mz,hzL⟩ := hL z hz
    obtain ⟨yx,hyx⟩ := graphExists.mp (hA hx)
    obtain ⟨yz,hyz⟩ := graphExists.mp (hA hz)
    rw [graphUnique hy (graphMem.mpr ((A.power 1).graph.add_mem (graphMem.mp hyx) (graphMem.mp hyz)))]
    have he (i : ι) : l i = lx i + lz i :=
      (ladder_graph_unique (L i) (hl i) (ladder_graph_add (L i) (hxL i) (hzL i))).1
    simpa only [he, inner_add_right, add_sub_add_comm] using (ihX hyx hxL).add (ihZ hyz hzL)
  | smul c z hz ih =>
    intro y hy l m hl
    obtain ⟨lz,mz,hzL⟩ := hL z hz
    obtain ⟨yz,hyz⟩ := graphExists.mp (hA hz)
    rw [graphUnique hy (graphMem.mpr ((A.power 1).graph.smul_mem c (graphMem.mp hyz)))]
    have he (i : ι) : l i = c • lz i :=
      (ladder_graph_unique (L i) (hl i) (OneDateLadder.graph_smul (L i) c (hzL i))).1
    simpa only [he, ← smul_sub, inner_smul_right] using (ih hyz hzL).mul_left c

private theorem cauchy_of_compare {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : ℕ → E} {y : ℕ → F} {K : ℝ} (hK : 0 ≤ K) (hx : CauchySeq x)
    (hy : ∀ n m, ‖y n - y m‖ ≤ K * ‖x n - x m‖) : CauchySeq y := by
  rw [Metric.cauchySeq_iff'] at hx ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hx (ε / (K+1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply (hy n N).trans_lt
  have h := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (hN n hn)
  rw [dist_eq_norm] at h
  nlinarith only [h, norm_nonneg (x n - x N)]

private theorem lp_hasSum_norm_sq {H : Hilbert} {ι : Type*} (a : lp (fun _ : ι => H.E) 2) :
    HasSum (fun i => ‖a i‖^2) (‖a‖^2) := by
  have h := Complex.hasSum_re (lp.hasSum_inner a a)
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h

set_option maxHeartbeats 950000 in
/-- Capped annihilation Parseval against every test on the original
maximal first graph. The left input only needs its actual square-summable
annihilation columns, with the corresponding maximal ladder graphs. -/
theorem oneDateCappedScreen_graphParseval {H : Hilbert} (S : Sectors H) {ι : Type*}
    (B : HilbertBasis ι ℂ dialScreen) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    (L : ∀ i, OneDateLadder S (oneDateCappedScreenProbe h D (B i)))
    {v : H.E} {a : lp (fun _ : ι => H.E) 2} {b : ι → H.E}
    (hv : ∀ i, (L i).graph v (a i) (b i))
    {z y : H.E} (hy : Graph ((oneDateCappedJointSpectrum S h D).power 1) z y) :
    ∃ l m : ι → H.E, (∀ i, (L i).graph z (l i) (m i)) ∧
      HasSum (fun i => ⟪a i, l i⟫_ℂ) ⟪v, y-z⟫_ℂ := by
  let A := oneDateCappedJointSpectrum S h D
  let V := S.annularSpan 1
  have hA := cappedJointSpectrum_positive S hh hD
  obtain ⟨x,w,hxw,hX,hW⟩ := (oneDateCapped_isGraphCore S hh hD).approximate hy
  let f (i : ι) := oneDateCappedScreenProbe h D (B i)
  have hf (i : ι) : Amplitude (f i) := oneDateCappedScreenProbe_valid h D (B i)
  choose c d cc dc cd dd hGraph using fun n i => ladder_iterated_core S (hf i) (L i) (hxw n).1
  have hDiag {u q : H.E} (hu : u ∈ V) (hq : Graph (A.power 1) u q)
      {c' d' : ι → H.E} (hG : ∀ i, (L i).graph u (c' i) (d' i)) :
      HasSum (fun i => ‖c' i‖^2) (⟪u,q-u⟫_ℂ).re := by
    have h := cap_form_core S B hh hD L hG hu hq hG
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using (Complex.hasSum_re h)
  let C (n : ℕ) : lp (fun _ : ι => H.E) 2 :=
    ⟨c n, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hDiag (hxw n).1 (hxw n).2 (fun i => (hGraph n i).1)).summable)⟩
  have hSub (n m : ℕ) (i : ι) :
      (L i).graph (x n - x m) (c n i - c m i) (d n i - d m i) :=
    ladder_graph_sub (L i) (hGraph n i).1 (hGraph m i).1
  have hCDiff (n m : ℕ) : ‖C n - C m‖ ≤ 2 * ‖w n - w m‖ := by
    have hF := hDiag (V.sub_mem (hxw n).1 (hxw m).1)
      (graphSub (hxw n).2 (hxw m).2) (hSub n m)
    have hSq : ‖C n - C m‖^2 = (⟪x n - x m, w n - w m - (x n - x m)⟫_ℂ).re :=
      (lp_hasSum_norm_sq (C n - C m)).unique hF
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hSq]
    have hPrice := norm_sq_le_graph_test hA (graphSub (hxw n).2 (hxw m).2)
    nlinarith only [hPrice, sq_nonneg (‖w n - w m‖)]
  obtain ⟨l,hL⟩ := cauchySeq_tendsto_of_complete (cauchy_of_compare (by norm_num) hW.cauchySeq hCDiff)
  let W (n : ℕ) := (x n,w n)
  have hW' : Tendsto W atTop (𝓝 (z,y)) := hX.prodMk_nhds hW
  have hDDiff (i : ι) (n m : ℕ) :
      ‖d n i - d m i‖ ≤ (2 + normAmp (f i)) * ‖W n - W m‖ := by
    have hc := oneDateLadder_creation_norm_sq (hf i) (L i) (hSub n m i)
      (ladder_graph_sub (L i) (hGraph n i).2.1 (hGraph m i).2.1)
      (ladder_graph_sub (L i) (hGraph n i).2.2 (hGraph m i).2.2)
    have hi : 0 ≤ normAmp (f i) := (ampLp_norm (hf i)) ▸ norm_nonneg _
    have hXd : ‖x n - x m‖ ≤ ‖W n - W m‖ := le_max_left _ _
    have hWd : ‖w n - w m‖ ≤ ‖W n - W m‖ := le_max_right _ _
    have hCd : ‖c n i - c m i‖ ≤ 2 * ‖W n - W m‖ :=
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (C n - C m) i).trans
        ((hCDiff n m).trans (mul_le_mul_of_nonneg_left hWd (by norm_num)))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hc]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hCd 2
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXd 2) (sq_nonneg (normAmp (f i)))
    have hPos : 0 ≤ normAmp (f i) * ‖W n - W m‖^2 := by positivity
    nlinarith only [h1,h2,hPos]
  choose m hm using fun i =>
    cauchySeq_tendsto_of_complete
      (cauchy_of_compare (show 0 ≤ 2 + normAmp (f i) from by
        rw [← ampLp_norm (hf i)]; positivity) hW'.cauchySeq (hDDiff i))
  have hLC (i : ι) : Tendsto (fun n => c n i) atTop (𝓝 (l i)) :=
    ((lp.evalCLM (𝕜 := ℂ) (E := fun _ : ι => H.E) (p := 2) i).continuous.tendsto _).comp hL
  refine ⟨l,m,fun i => ?_, ?_⟩
  · apply (oneDateLadder_graph_iff (L i) _ _ _).mpr
    have hG (n : ℕ) := (oneDateLadder_graph_iff (L i) _ _ _).mp (hGraph n i).1
    exact ⟨graphLimit (multClosed (L i).X freqMeas) hX (((hLC i).sub (hm i)).const_smul _)
        (Eventually.of_forall fun n => (hG n).1),
      graphLimit (multClosed (L i).Y freqMeas) hX ((hLC i).add (hm i))
        (Eventually.of_forall fun n => (hG n).2)⟩
  · have hWeak (n : ℕ) : ⟪a,C n⟫_ℂ = ⟪v,w n-x n⟫_ℂ :=
      (lp.hasSum_inner a (C n)).unique
        (cap_form_core S B hh hD L hv (hxw n).1 (hxw n).2 (fun i => (hGraph n i).1))
    have hEq : ⟪a,l⟫_ℂ = ⟪v,y-z⟫_ℂ := by
      exact tendsto_nhds_unique
        (((tendsto_const_nhds (x := a)).inner (𝕜 := ℂ) hL).congr fun n => hWeak n)
        ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (hW.sub hX))
    exact hEq ▸ lp.hasSum_inner a l

/-- The strong transformed row sum already controls the square sum of
the transported annihilation columns. The maximal test form therefore
requires no graph hypothesis on the transported vector. -/
theorem oneDateCappedScreen_firstGraph_of_rows {H : Hilbert} {S : Sectors H} {ι : Type*}
    (B : HilbertBasis ι ℂ dialScreen) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    (L : ∀ i, OneDateLadder S (oneDateCappedScreenProbe h D (B i))) (U : Unitary H H)
    (r q d a b c : ι → H.E) (j : ℕ) {v y e w : H.E} {K : ℝ}
    (hBase : HasSum r (y-v)) (hErr : HasSum (fun i => q i-r i) e) (hPow : HasSum d w)
    (hTerm : ∀ i, Graph ((oneDateCappedJointSpectrum S h D).power j) (q i-r i) (d i))
    (hPrice : ‖w‖ ≤ K)
    (hFirst : ∀ i, (L i).graph (U v) (a i) (b i))
    (hRow : ∀ i, (L i).graph (a i) (c i) (U (q i))) :
    Graph ((oneDateCappedJointSpectrum S h D).power 1) (U v) (U (y+e)) ∧
      (oneDateCappedJointSpectrum S h D).graphBound j e K := by
  have hQ : HasSum q (y-v+e) := (hBase.add hErr).congr_fun fun i => by
    change q i = r i + (q i-r i)
    abel
  let F := (innerSL ℂ (U v)).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have hSq (i : ι) : (F (q i)).re = ‖a i‖^2 := by
    change (⟪U v, U (q i)⟫_ℂ).re = _
    rw [← inner_conj_symm (𝕜 := ℂ) (U v), oneDateLadder_creator_pair (L i) (hRow i) (hFirst i),
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.conj_ofReal, Complex.ofReal_re]
  let l : lp (fun _ : ι => H.E) 2 :=
    ⟨a, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hSq] using
      (Complex.hasSum_re (F.hasSum hQ)).summable)⟩
  apply oneDateFirstGraph_of_ladderForm L (oneDateCappedJointSpectrum S h D) U r q d a c j
    hBase hErr hPow hTerm hPrice hRow
  intro z u hu
  exact oneDateCappedScreen_graphParseval S B hh hD L (a := l) hFirst hu

end QG.Scalar.Laboratory
