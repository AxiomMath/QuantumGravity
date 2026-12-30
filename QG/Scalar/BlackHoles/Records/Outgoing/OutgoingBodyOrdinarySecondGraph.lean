import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyRejectedGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.GlobalTableSpectrum
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The forward polynomial graph control of the assigned map on the
literal difference of original and retained ordinary columns. -/

noncomputable section

open Set MeasureTheory QG.Spectral QG.ScalarModel QG.Recognition

namespace QG.Scalar.Records

variable {c : Constants}

private theorem energy_two_graphs_of_power {H : Hilbert} (S : Spectrum H) (hS : S.nonnegative)
    {v z : H.E} (h : Graph (S.power 2) v z) :
    ∃ w y, Graph S.operator v w ∧ Graph S.operator w y ∧ ‖y‖ ≤ ‖z‖ := by
  have hDom : ∀ᵐ e ∂S.law v, ‖(freq ^ 2) e‖ ≤ 1 * ‖powerSymbol 2 e‖ := by
    filter_upwards [positiveAE hS v] with e he
    have he₁ : 0 ≤ 1 + e := by positivity
    rw [one_mul, Pi.pow_apply, norm_pow, show freq e = (e : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg he, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he₁ _), Real.rpow_two]
    exact pow_le_pow_left₀ he (by linarith) 2
  obtain ⟨y, hy, hn⟩ := graphOfDomination (freqMeas.pow_const 2) (powerMeas 2) h zero_le_one hDom
  obtain ⟨w, hw, y', hy', he⟩ := (iteratedGraph_iff S freqMeas 2 v y).mpr hy
  subst y'
  exact ⟨w, y, hw, hy', by simpa only [one_mul] using hn⟩

private theorem housing_second_graph_of_true_power (x : Realized c)
    {v z : x.H.E} (hz : Graph (x.D.energy.power 2) v z) :
    ∃ w y, Graph (housingMassSpectrum x).operator v w ∧
      Graph (housingMassSpectrum x).operator w y ∧ ‖y‖ ≤ c.mass⁻¹ ^ 2 * ‖z‖ := by
  obtain ⟨w, y, hw, hy, hyb⟩ := energy_two_graphs_of_power x.D.energy x.D.positive hz
  let m := c.mass
  have hm : 0 < m := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hc (u : x.H.E) : m • m⁻¹ • u = u := by
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hys : Graph x.D.energy.operator (m⁻¹ • w) (m⁻¹ • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact graphMem.mpr (x.D.energy.operator.graph.smul_mem _ (graphMem.mp hy))
  refine ⟨m⁻¹ • w, m⁻¹ • m⁻¹ • y, ?_, ?_, ?_⟩
  · apply (housingMassSpectrum_graph x _ _).mpr
    simpa only [m, hc] using hw
  · apply (housingMassSpectrum_graph x _ _).mpr
    simpa only [m, hc] using hys
  · change ‖m⁻¹ • m⁻¹ • y‖ ≤ m⁻¹ ^ 2 * ‖z‖
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), pow_two]
    exact mul_le_mul_of_nonneg_left hyb (by positivity)

/-- The forward graph bound of the actual assignment supplies a mass-normalized
second graph on the rejected difference. Only ordinary energy graphs on the
original and retained vectors are needed, with the same input exponent. -/
theorem assigned_rejected_secondGraph_of_ordinary (x : Realized c) {f : Factors x}
    (hAssigned : Assigned x f) :
    ∃ a ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ {v keep z zk : x.H.E},
      Graph (x.F.energy.power a) v z → Graph (x.F.energy.power a) keep zk →
      ∃ w y, Graph (housingMassSpectrum x).operator (x.J (v - keep)) w ∧
        Graph (housingMassSpectrum x).operator w y ∧ ‖y‖ ≤ K * (‖z‖ + ‖zk‖) := by
  obtain ⟨a, C, ha, hC, hBound⟩ := hAssigned.2.2.2.1 2 (by norm_num)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  refine ⟨a, ha, c.mass⁻¹ ^ 2 * C, by positivity, ?_⟩
  intro v keep z zk hz hzk
  have hu : Graph (x.F.energy.power a) (v - keep) (z - zk) :=
    graphMem.mpr ((x.F.energy.power a).graph.sub_mem (graphMem.mp hz) (graphMem.mp hzk))
  obtain ⟨y, hy, hny⟩ := hBound ⟨_, hu.choose⟩
  have hs : (x.F.energy.power a) ⟨v - keep, hu.choose⟩ = z - zk :=
    graphUnique ⟨_, rfl⟩ hu
  rw [hs] at hny
  have ht := (transportPower (QG.Scalar.Binding.BindingTrueGraph.energyTransport x) 2
    (x.J (v - keep)) (x.energyMap.symm y)).mpr (by
      rw [x.energyMap.apply_symm_apply]
      exact hy)
  obtain ⟨w, w₂, hw, hw₂, hw₂b⟩ := housing_second_graph_of_true_power x ht
  refine ⟨w, w₂, hw, hw₂, hw₂b.trans ?_⟩
  rw [x.energyMap.symm.norm_map, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hny.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC.le)) (sq_nonneg _)


/-- A polynomial outer energy cutoff supplies both successive table graph
outputs and a second-image norm bound. It can be wider than the inner
retained price band. -/
theorem table_secondGraph_of_outer_band {H : Hilbert} (S : Spectrum H)
    {v : H.E} {U : Set ℝ} (hU : MeasurableSet U) (hv : S.P U v = v)
    {K : ℝ} (hUbound : ∀ e ∈ U, |e| ≤ K) :
    ∃ w y, Graph S.operator v w ∧ Graph S.operator w y ∧ ‖y‖ ≤ K ^ 2 * ‖v‖ := by
  let f := freq ^ 2
  have hf : Measurable f := freqMeas.pow_const 2
  have hdom (e : ℝ) : ‖(f * ind U) e‖ ≤ K ^ 2 := by
    by_cases he : e ∈ U
    · have h : ‖freq e‖ ≤ K := by
        simpa only [freq, Complex.norm_real, Real.norm_eq_abs] using hUbound e he
      simpa only [f, Pi.mul_apply, Pi.pow_apply, ind, indicator_of_mem he,
        Pi.one_apply, mul_one, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    · simp only [Pi.mul_apply, ind, indicator_of_notMem he, mul_zero, norm_zero, sq_nonneg]
  have hbb : IsBoundedBorel (f * ind U) := ⟨hf.mul (indBB hU).1, K ^ 2, hdom⟩
  let y := S.bounded (f * ind U) v
  have hy : Graph (S.mult f) v y := by
    simpa only [boundedInd S hU, hv] using multOnBounded S hf (indBB hU) hbb v
  obtain ⟨w, hw, y', hy', he⟩ := (iteratedGraph_iff S freqMeas 2 v y).mpr hy
  subst y'
  exact ⟨w, y, hw, hy', ((S.bounded (f * ind U)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (boundedNorm S hbb (sq_nonneg _) hdom) (norm_nonneg _))⟩


open ScalarModel.BH QG.Scalar.Binding

/-- The global table cut is a shell multiplier, as is the ordinary kinetic
charge. Therefore the table cut commutes with every ordinary energy event,
on the full Fock space. -/
theorem globalTable_cut_commutes_ordinary_energy (x : Realized c) {b : Radius}
    (p : Body.Calibration b) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Commute ((GlobalTableSpectrum.spectrum p x E).P U) (x.F.energy.P V) := by
  classical
  let O := RowTableCarrier.tableObservable p c x E
  let S := RowTableSpectrum.sectors x
  let T := (GlobalTableSpectrum.spectrum p x E).P U
  let A := x.F.energy.P V
  apply ContinuousLinearMap.ext
  intro v
  change T (A v) = A (T v)
  apply S.ext
  intro n
  have ea (u : x.H.E) : ∀ᵐ k ∂volume, x.F.wave n (A u) k =
      if (freeTotal c.hbar k).1 ∈ V then x.F.wave n u k else 0 := by
    dsimp only [A]
    rw [x.F.totalEnergy V hV]
    exact x.F.particles (Prod.fst ⁻¹' V) (measurable_fst hV) n u
  filter_upwards [O.spectral_event S U hU n (A v), O.spectral_event S U hU n v, ea v, ea (T v)]
    with k hT₁ hT₀ hA₀ hA₁
  change x.F.wave n (T (A v)) k =
    (if O.value n k ∈ U then x.F.wave n (A v) k else 0) at hT₁
  change x.F.wave n (T v) k =
    (if O.value n k ∈ U then x.F.wave n v k else 0) at hT₀
  change x.F.wave n (T (A v)) k = x.F.wave n (A (T v)) k
  rw [hT₁, hA₁, hT₀, hA₀]
  by_cases h₁ : O.value n k ∈ U <;> by_cases h₂ : (freeTotal c.hbar k).1 ∈ V <;> simp [h₁, h₂]

/-- The exact global-table rejection preserves all ordinary source powers.
Only the full-column source power is required for this cutoff. -/
theorem globalTable_rejected_ordinary_graph (x : Realized c) {b : Radius}
    (p : Body.Calibration b) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    {U : Set ℝ} (hU : MeasurableSet U) {a : ℝ} {v z : x.H.E}
    (hz : Graph (x.F.energy.power a) v z) :
    let P := (GlobalTableSpectrum.spectrum p x E).P U
    Graph (x.F.energy.power a) (P v) (P z) ∧
      Graph (x.F.energy.power a) (v - P v) (z - P z) := by
  intro P
  have hc (D : Set ℝ) (hD : MeasurableSet D) :=
    globalTable_cut_commutes_ordinary_energy x p E hU hD
  have h (n : ℕ) := QG.Scalar.Fields.bounded_commutes_of_events x.F.energy P hc
    (cutBB (powerMeas a) n)
  have hg : Graph (x.F.energy.power a) (P v) (P z) := by
    apply (graphBandIff x.F.energy (powerMeas a)).mpr
    intro n
    have h₁ := DFunLike.congr_fun (h n).eq.symm v
    have h₂ := DFunLike.congr_fun (hc _ (bandMeas (powerMeas a) n)).eq z
    change x.F.energy.bounded (cut (powerSymbol a) n) (P v) =
      P (x.F.energy.bounded (cut (powerSymbol a) n) v) at h₁
    change P (x.F.energy.P (band (powerSymbol a) n) z) =
      x.F.energy.P (band (powerSymbol a) n) (P z) at h₂
    rw [(graphBandIff x.F.energy (powerMeas a)).mp hz n] at h₁
    exact h₁.trans h₂
  exact ⟨hg, graphMem.mpr ((x.F.energy.power a).graph.sub_mem (graphMem.mp hz) (graphMem.mp hg))⟩


/-- The fixed compression agrees with the original table on all bounded
spectral tests of a copy-false row column in the table graph. -/
theorem outgoingBody_compressedCut_eq_table_of_false_row {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment f p)
    {v y : x.H.E} (hv : M.P false v = v) (hy : Graph M.table.operator v y)
    {U : Set ℝ} (hU : MeasurableSet U) :
    M.compressed.P U v = M.table.P U v := by
  let waveU (S : Spectrum x.H) (s : ℝ) : Unitary x.H x.H :=
    unitaryPhase S (waveBB s) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hStone (S : Spectrum x.H) : Stone S (waveU S) := stoneOfGroup _ fun _ _ => rfl
  have hPhase (t : ℝ) : M.table.bounded (wave t) v = M.compressed.bounded (wave t) v := by
    have hGap (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
        ∃ z, Graph M.compressed.operator (waveU M.table (t * s) v) z ∧
          ‖waveU M.table (t * s) y - z‖ ≤ 0 := by
      have hd := DFunLike.congr_fun
        (QG.Scalar.Fields.bounded_commutes_of_events M.table (M.P false)
          (fun K hK => (M.spectral K hK false).1) (waveBB (t * s))).eq v
      change M.P false (waveU M.table (t * s) v) = waveU M.table (t * s) (M.P false v) at hd
      rw [hv] at hd
      have hg := boundedPreserves freqMeas (waveBB (t * s)) hy
      refine ⟨_, (outgoingBody_compressedGraph_of_false_row hd hg).2, ?_⟩
      change ‖M.table.bounded (wave (t * s)) y - M.table.bounded (wave (t * s)) y‖ ≤ 0
      simp
    have hh := QG.Scalar.Fields.response_stone_wait_comparison (hStone M.compressed)
      (hStone M.table) (LinearIsometryEquiv.refl ℂ x.H.E) hy t hGap
    change ‖M.table.bounded (wave t) v - M.compressed.bounded (wave t) v‖ ≤ |t| * 0 at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  let μ := M.table.law v
  let := M.table.finite v
  let := M.compressed.finite v
  have hlaw : μ = M.compressed.law v := by
    apply waveDetermines
    intro t
    rw [← boundedDiag M.table (waveBB t) v, ← boundedDiag M.compressed (waveBB t) v, hPhase]
  let R₁ : Represents (fromSpectral M.table).action v μ := (fromSpectral M.table).repr v
  let R₂ : Represents (fromSpectral M.compressed).action v μ :=
    hlaw.symm ▸ (fromSpectral M.compressed).repr v
  have hb₁ {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
      M.table.bounded g v = R₁.iso (sqRep μ g) := boundedEval M.table hg v
  have hb₂ {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
      M.compressed.bounded g v = R₂.iso (sqRep μ g) := by
    have hread (ν : Measure ℝ) (he : ν = M.compressed.law v)
        (R : Represents (fromSpectral M.compressed).action v ν) :
        M.compressed.bounded g v = R.iso (sqRep ν g) := by
      subst ν
      exact boundedEval M.compressed hg v
    exact hread μ hlaw R₂
  have hIso : R₁.iso.toContinuousLinearMap = R₂.iso.toContinuousLinearMap := by
    apply onTotal ((characterTests wave waveBB waveZero waveAdd waveNeg waveDetermines).total μ)
    intro t
    change R₁.iso (sqRep μ (wave t)) = R₂.iso (sqRep μ (wave t))
    rw [← hb₁ (waveBB t), ← hb₂ (waveBB t), hPhase]
  rw [← boundedInd M.compressed hU, ← boundedInd M.table hU, hb₂ (indBB hU), hb₁ (indBB hU)]
  exact (DFunLike.congr_fun hIso (sqRep μ (ind U))).symm

/-- For the actual global shell table on the copy-false row, the assignment
needs only one ordinary source graph to pay the true second graph of the
compressed-band rejection. -/
theorem assigned_outgoingBody_price_rejected_secondGraph (x : Realized c) {f : Factors x}
    (hAssigned : Assigned x f) {b : Radius} {p : Body.Calibration b}
    {j : ℕ} (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    (M : Body.Assignment f p) (hTable : M.table = GlobalTableSpectrum.spectrum p x E) :
    ∃ a ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ {v y z : x.H.E} {U : Set ℝ}, MeasurableSet U →
      M.P false v = v → Graph M.table.operator v y → Graph (x.F.energy.power a) v z →
      let P := M.compressed.P U
      ∃ w z₂, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧
        Graph (housingMassSpectrum x).operator w z₂ ∧ ‖z₂‖ ≤ K * ‖z‖ := by
  obtain ⟨a, ha, K, hK, hh⟩ := assigned_rejected_secondGraph_of_ordinary x hAssigned
  refine ⟨a, ha, 2 * K, by positivity, ?_⟩
  intro v y z U hU hv hy hz P
  have he := outgoingBody_compressedCut_eq_table_of_false_row M hv hy hU
  let Q := (GlobalTableSpectrum.spectrum p x E).P U
  have hg : Graph (x.F.energy.power a) (P v) (Q z) := by
    change Graph (x.F.energy.power a) (M.compressed.P U v) (Q z)
    rw [he, hTable]
    exact (globalTable_rejected_ordinary_graph x p E hU hz).1
  obtain ⟨w, z₂, hw, hz₂, hnorm⟩ := hh hz hg
  refine ⟨w, z₂, hw, hz₂, hnorm.trans ?_⟩
  have hQ : ‖Q z‖ ≤ ‖z‖ := ((fromSpectral (GlobalTableSpectrum.spectrum p x E)).toEvents.contract hU z)
  rw [mul_comm (2 : ℝ) K, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hQ _) hK.le

end QG.Scalar.Records
