import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateProbeCost
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbePaid

/-! The full-gate bank as the radius-slab fraction budget. -/

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units)
open QG.Scalar.Geometry
open private scalar_annular_bound from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private probePower_translation_integral_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbeSchedule

set_option maxHeartbeats 1200000

/-- The fraction installation's bank comparison preserves the literal gate
probes, edge and cutoff, including the probe index cast. -/
theorem regularEnergyGate_probeMatch_of_stageMatches {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {base s : Schedule} {T : Stage base 0} {m j : ℕ}
    (P : RegularHeatScheduledTubeDepthProbeBudget a T m) {S : Stage s j}
    (h : P.stageMatches S) : RegularEnergyGateProbeMatch P.template S := by
  obtain ⟨hCount, hProbe, hEdge, hCutoff⟩ := h
  have hPoint {n n' : ℕ} {p : Fin n → Amp} {p' : Fin n' → Amp}
      (hn : n = n') (hp : HEq p p') (q : Fin n) : p q = p' (Fin.cast hn q) := by
    subst n'
    exact congrFun (eq_of_heq hp) q
  exact ⟨hCount, hPoint hCount hProbe, hEdge, hCutoff⟩

/-- Give an existing gate bank the compact radius-slab fraction prices.
The cutoff premise holds by definition for an expansion built from
`stageWithNativeProbes T T`. -/
theorem exists_regularEnergyGate_fraction_probe_budget {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (m k : ℕ) {H : ℝ} (hH : 4 ≤ H)
    {s : Schedule} (T V : Stage s 0)
    (hCutoff : V.cutoff = fun x => T.cutoff (T.edge / V.edge * x))
    (hPower : ∀ i t, t ∈ regularEnergyActivationDates a (m + k) i → ∀ L ∈ Icc H⁻¹ H,
      4 * V.edge ≤ probePower V.probe (regularEnergyGateReferenceLabel a i t L)) :
    ∃ P : RegularHeatScheduledTubeDepthProbeBudget a T m, RegularEnergyGateProbeMatch V P.template := by
  have hRadiusPower (i : Bool) (t : ℝ) (ht : t ∈ regularHeatScheduledTubeSlab a m i)
      (L : ℝ) (hL : L ∈ Icc (1 / 4 : ℝ) 4) :
      4 * V.edge ≤ probePower V.probe (L • dilate L (toAmp units ((a.ref i).evolution.y t))) := by
    have hDate : t ∈ regularEnergyActivationDates a (m + k) i := by
      refine ⟨ht.1, ht.2.trans ?_⟩
      apply add_le_add_right
      have hDepth : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      exact mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (add_le_add_left hDepth 1)) (by norm_num)
    have hScale : L ∈ Icc H⁻¹ H :=
      ⟨(inv_anti₀ (by norm_num : (0 : ℝ) < 4) hH).trans (by simpa only [one_div] using hL.1),
        hL.2.trans hH⟩
    exact hPower i t hDate L hScale
  have hHit (i : Bool) (t : ℝ) (ht : t ∈ regularHeatScheduledTubeSlab a m i)
      (L : ℝ) (hL : L ∈ Icc (1 / 4 : ℝ) 4) :
      ∃ y : Space3, 0 < weight V.probe V.cutoff
        (L • dilate L (toAmp units ((a.ref i).evolution.y t))) y := by
    refine ⟨0, ?_⟩
    rw [stage_weight_one_at_placed_origin V]
    · exact zero_lt_one
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) V.edgePositive.le).trans
        (hRadiusPower i t ht L hL)
  obtain ⟨d, hd, B, hB, l, hl, K, hK, hMargin⟩ :=
    regularHeatScheduledTube_exists_depth_probe_budget a V m hHit
  choose lo hi hLo hHi hSupp using fun q => (V.probes q).1.2.2
  let outer := ∑ q, hi q
  have hHi₀ (q : Fin V.count) : 0 ≤ hi q := ((hLo q).trans (hHi q)).le
  have hOuter (q : Fin V.count) (ξ : Space3) (hξ : outer < ‖ξ‖) : V.probe q ξ = 0 := by
    apply hSupp q ξ
    intro h
    exact (hξ.trans_le h.2).not_ge (Finset.single_le_sum (fun i _ => hHi₀ i) (Finset.mem_univ q))
  choose N _ hBound using fun q => scalar_annular_bound (V.probes q).1
  let P : RegularHeatScheduledTubeDepthProbeBudget a T m := {
    count := V.count
    probe := V.probe
    probes := fun q => ⟨(V.probes q).1, (V.probes q).2, V.radial q⟩
    edge := V.edge
    edgePositive := V.edgePositive
    outer := outer
    outerNonneg := Finset.sum_nonneg fun q _ => hHi₀ q
    outerSupport := hOuter
    integralPrice := (2 * Real.pi) ^ (3 : ℕ) * ∑ q, (N q) ^ 2
    integralPriceNonneg := by positivity
    integralBound := fun z hz =>
      probePower_translation_integral_le V.probe (fun q => (V.probes q).1) N hBound hz
    d := d
    dPositive := hd
    H := B
    HPositive := hB
    l := l
    lPositive := hl
    K := K
    KNonneg := hK
    power := hRadiusPower
    margin := by rw [← hCutoff]; exact hMargin
  }
  exact ⟨P, ⟨rfl, fun _ => rfl, rfl, hCutoff.symm⟩⟩

/-- Select one fraction budget that retains the initial probes and also
covers the enlarged gate. If the original bank already has the gate
margin, the selected budget preserves its edge and cutoff as well. -/
theorem exists_regularEnergyGate_common_depth_probe_budget {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (m k : ℕ) {H : ℝ} (hH : 4 ≤ H)
    {s : Schedule} (T : Stage s 0) :
    ∃ P : RegularHeatScheduledTubeDepthProbeBudget a T m,
      (∃ emb : Fin T.count ↪ Fin P.template.count, ∀ q, P.template.probe (emb q) = T.probe q) ∧
      ((∀ i t, t ∈ regularEnergyActivationDates a (m + k) i → ∀ L ∈ Icc H⁻¹ H,
        4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L)) →
        RegularEnergyGateProbeMatch T P.template) ∧
      ∀ i t, t ∈ regularEnergyActivationDates a (m + k) i → ∀ L ∈ Icc H⁻¹ H,
        4 * P.template.edge ≤ probePower P.template.probe (regularEnergyGateReferenceLabel a i t L) := by
  let A := ∀ i t, t ∈ regularEnergyActivationDates a (m + k) i → ∀ L ∈ Icc H⁻¹ H,
    4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L)
  classical
  have hCandidate : ∃ V : Stage s 0,
      V.cutoff = (fun x => T.cutoff (T.edge / V.edge * x)) ∧
      (∃ emb : Fin T.count ↪ Fin V.count, ∀ q, V.probe (emb q) = T.probe q) ∧
      (A → V = T) ∧
      ∀ i t, t ∈ regularEnergyActivationDates a (m + k) i → ∀ L ∈ Icc H⁻¹ H,
        4 * V.edge ≤ probePower V.probe (regularEnergyGateReferenceLabel a i t L) := by
    by_cases h : A
    · refine ⟨T, ?_, ⟨Function.Embedding.refl _, fun _ => rfl⟩, fun _ => rfl, h⟩
      simp [div_self T.edgePositive.ne']
    · obtain ⟨n, more, e, he, hp, _, hPower⟩ :=
        regularEnergyGate_extend_probe_bank a (m + k) ((by norm_num : (1 : ℝ) ≤ 4).trans hH) T
      let V := stageWithNativeProbes T T (Fin.addCases T.probe more) he hp
      refine ⟨V, rfl, ⟨Fin.castAddEmb n, fun q => ?_⟩, fun hOld => (h hOld).elim, hPower⟩
      change Fin.addCases T.probe more (Fin.castAdd n q) = T.probe q
      simp
  obtain ⟨V, hCutoff, ⟨emb, hEmb⟩, hOld, hPower⟩ := hCandidate
  obtain ⟨P, hMatch⟩ := exists_regularEnergyGate_fraction_probe_budget a m k hH T V hCutoff hPower
  refine ⟨P, ⟨emb.trans (finCongr hMatch.count.symm).toEmbedding, fun q => ?_⟩, ?_, ?_⟩
  · rw [hMatch.probe]
    simpa using hEmb q
  · intro h
    rwa [hOld h] at hMatch
  · intro i t ht L hL
    rw [hMatch.edge, hMatch.power]
    exact hPower i t ht L hL

end QG.Scalar.Fields
