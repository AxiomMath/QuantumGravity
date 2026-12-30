import QG.Scalar.Geometry.CalibrationNative.CorrectedCoreAction

/-! Extension of the corrected compression action from the actual rounded exhaustion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open private lowWindow_borel from QG.Scalar.Geometry.CalibrationNative.CorrectedCoreAction

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

private theorem rounded_commutes_free_event (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) {D : Set ℝ} (hD : MeasurableSet D) :
    Commute (roundedCoreProjection S c n) (x.F.energy.P D) := by
  rw [hF]
  change Commute (roundedCoreProjection S c n)
    (((ShellObservable.charge c.hbar).spectral S).P (Prod.fst ⁻¹' D))
  exact shell_commute S (roundedObservable c) (ShellObservable.charge c.hbar) measurableSet_Iic
    (measurable_fst hD)

private theorem rounded_preserves_free_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) {f : ℝ → ℂ} (hf : Measurable f) {v w : x.H.E}
    (h : Graph (x.F.energy.mult f) v w) :
    Graph (x.F.energy.mult f) (roundedCoreProjection S c n v) (roundedCoreProjection S c n w) := by
  rw [graphBandIff _ hf] at h ⊢
  intro k
  have hc := bounded_commutes_of_events x.F.energy (roundedCoreProjection S c n)
    (fun _ => rounded_commutes_free_event S hF n) (cutBB hf k)
  have he := DFunLike.congr_fun hc.eq v
  simp only [mul_apply_eq_comp] at he
  rw [← he, h k]
  exact DFunLike.congr_fun (rounded_commutes_free_event S hF n (bandMeas hf k)).eq w

private theorem correctedRows_tendsto {d : Canonical.BH.Compression x J s}
    {Y Z : ℕ → x.H.E} {y z : x.H.E}
    (hy : Graph (x.F.energy.power 2) y z)
    (hY : ∀ n, Graph (x.F.energy.power 2) (Y n) (Z n))
    (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => ∑' j, correctedOperatorRow d.windows j (Y n)) atTop
      (𝓝 (∑' j, correctedOperatorRow d.windows j y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hNorm (n : ℕ) :
      ‖(∑' j, correctedOperatorRow d.windows j (Y n)) - (∑' j, correctedOperatorRow d.windows j y)‖ ≤
        (2 * correctedOperatorSeriesPrice d.windows) * ‖Z n - z‖ := by
    have hs := (correctedOperatorRow_summable d.windows (hY n)).1.of_norm
    have hs' := (correctedOperatorRow_summable d.windows hy).1.of_norm
    rw [← hs.tsum_sub hs']
    simp only [← map_sub]
    have h := correctedOperatorRow_summable d.windows (graphSub (hY n) hy)
    exact (norm_tsum_le_tsum_norm h.1).trans h.2
  apply squeeze_zero (fun _ => norm_nonneg _) hNorm
  simpa only [sub_self, norm_zero, mul_zero] using (hZ.sub (tendsto_const_nhds (x := z))).norm.const_mul
    (2 * correctedOperatorSeriesPrice d.windows)

/-- The installed corrected compression has the stated operator graph on
the original input. Its first projected input needs the free operator
graph and its actual guarded spatial input needs free graph order two.
The low window preserves the free operator graph. -/
theorem correctedCompression_operator_graph
    (d : Canonical.BH.Compression x J s) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hGuard : GuardInput S d.guard d.P d.G) {v p z : x.H.E}
    (hp : Graph x.F.energy.operator (d.P v) p)
    (hz : Graph (x.F.energy.power 2) (correctedGuardedInput d v) z) :
    ∃ y, Graph x.F.energy.operator (correctedGuardedInput d v) y ∧ ‖y‖ ≤ ‖z‖ ∧
      Graph d.C.operator v (correctedCompressionValue d p y (freeWindow x s.lowχ y) v) := by
  let E := x.F.energy
  let Q := roundedCoreProjection S c
  let T := correctedGuardedInput d
  let F := freeWindow x s.lowχ
  let L := F * T
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨y, hy, hyN⟩ := graphOfDomination freqMeas (powerMeas 2) hz zero_le_one (by
    filter_upwards [positiveAE hE (T v)] with e he
    simp only [freq, powerSymbol, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg he,
      Real.norm_of_nonneg (sq_nonneg _), one_mul]
    nlinarith)
  refine ⟨y, hy, (one_mul ‖z‖) ▸ hyN, ?_⟩
  have hl : Graph E.operator (L v) (F y) := boundedPreserves freqMeas (lowWindow_borel c s) hy
  have hP (n : ℕ) : Commute d.P (Q n) := by
    have h := (hGuard.events (Iic (r n)) measurableSet_Iic).1
    rwa [hGuard.rounded] at h
  have hT (n : ℕ) : Commute T (Q n) := by
    have h := (hGuard.events (Iic (r n)) measurableSet_Iic).2
    rwa [hGuard.rounded] at h
  have hL (n : ℕ) : Commute L (Q n) :=
    (bounded_commutes_of_events E (Q n) (fun _ => rounded_commutes_free_event S hF n)
      (lowWindow_borel c s)).symm.mul_left (hT n)
  have hPv (n : ℕ) : d.P (Q n v) = Q n (d.P v) := DFunLike.congr_fun (hP n).eq v
  have hTv (n : ℕ) : T (Q n v) = Q n (T v) := DFunLike.congr_fun (hT n).eq v
  have hLv (n : ℕ) : L (Q n v) = Q n (L v) := DFunLike.congr_fun (hL n).eq v
  have hp' (n : ℕ) : Graph E.operator (d.P (Q n v)) (Q n p) := by
    rw [hPv n]
    exact rounded_preserves_free_graph S hF n freqMeas hp
  have hy' (n : ℕ) : Graph E.operator (T (Q n v)) (Q n y) := by
    rw [hTv n]
    exact rounded_preserves_free_graph S hF n freqMeas hy
  have hl' (n : ℕ) : Graph E.operator (L (Q n v)) (Q n (F y)) := by
    rw [hLv n]
    exact rounded_preserves_free_graph S hF n freqMeas hl
  have hz' (n : ℕ) : Graph (E.power 2) (T (Q n v)) (Q n z) := by
    rw [hTv n]
    exact rounded_preserves_free_graph S hF n (powerMeas 2) hz
  have hGraph (n : ℕ) := correctedCompression_operator_graph_on_core d
    (roundedCoreProjection_mem_core S hF n v) (hp' n) (hy' n) (hl' n) (hz' n)
  have hRows := correctedRows_tendsto (d := d) hz hz' (roundedCoreProjection_strong S z)
  have hpLim := (d.P.adjoint.continuous.tendsto _).comp (roundedCoreProjection_strong S p)
  have hyLim := (T.adjoint.continuous.tendsto _).comp (roundedCoreProjection_strong S y)
  have hlLim := (L.adjoint.continuous.tendsto _).comp (roundedCoreProjection_strong S (F y))
  have hRowsLim := (T.adjoint.continuous.tendsto _).comp hRows
  have hLim := (((hpLim.sub hyLim).add hlLim).const_smul c.mass⁻¹).add hRowsLim
  apply graphLimit (d.C.real id measurable_id).isClosed (roundedCoreProjection_strong S v) _
    (Eventually.of_forall hGraph)
  simpa only [correctedCompressionValue, Function.comp_def, Q, T, L, F] using hLim

/-- The first projection is already part of the installed action. This
version supplies the operator graph on the projected column used at the
entrance to the registered clock. -/
theorem correctedCompression_projected_operator_graph
    (d : Canonical.BH.Compression x J s) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hGuard : GuardInput S d.guard d.P d.G) {v p z : x.H.E}
    (hp : Graph x.F.energy.operator (d.P v) p)
    (hz : Graph (x.F.energy.power 2) (correctedGuardedInput d v) z) :
    ∃ y, Graph x.F.energy.operator (correctedGuardedInput d v) y ∧ ‖y‖ ≤ ‖z‖ ∧
      Graph d.C.operator (d.P v) (correctedCompressionValue d p y (freeWindow x s.lowχ y) v) := by
  have hP : d.P * d.P = d.P := hGuard.first.2.1
  have hP₂ : d.P (d.P v) = d.P v := DFunLike.congr_fun hP v
  have hT : correctedGuardedInput d * d.P = correctedGuardedInput d := by
    unfold correctedGuardedInput
    rw [mul_assoc, hP]
  have hT₂ : correctedGuardedInput d (d.P v) = correctedGuardedInput d v :=
    DFunLike.congr_fun hT v
  obtain ⟨y, hy, hNorm, hGraph⟩ := correctedCompression_operator_graph d S hF hGuard
    (v := d.P v) (by rwa [hP₂]) (by rwa [hT₂])
  rw [hT₂] at hy
  refine ⟨y, hy, hNorm, ?_⟩
  simpa only [correctedCompressionValue, hT₂] using hGraph

end QG.Scalar.Geometry
