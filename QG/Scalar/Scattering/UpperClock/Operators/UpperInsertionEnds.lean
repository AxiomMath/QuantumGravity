import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
import QG.Spectral.Cuts
import QG.Spectral.Core
import QG.Scalar.Scattering.PhaseSpace.Timelike
import QG.Scalar.Scattering.Delay.DelayFockTransfer

/-! Assembly of the upper free limits and the zero-energy boundary case. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay RadialGroup QG.Spectral QG.Scalar.Scattering
open QG.Canonical.RadialProduct (collisionOn)

open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private graph_add graph_sub times_neBot free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData} {full : Bool}

private theorem strongLimit_graphBound (U : Unitary x.H x.H) (out : Bool) (T : Op x.H)
    (hs : ∀ v, Tendsto (fun t => freeTranslate x U t v) (times out) (𝓝 (T v)))
    (q : ℝ) (C : ℝ) (hC : ∀ᶠ t in times out, ∀ v w,
      Graph (x.F.energy.power q) v w →
        x.F.energy.graphBound q (freeTranslate x U t v) (C * ‖w‖))
    {v w : x.H.E} (hw : Graph (x.F.energy.power q) v w) :
    x.F.energy.graphBound q (T v) (C * ‖w‖) := by
  let _ := times_neBot out
  apply (sharpCutBound x.F.energy (powerMeas q) _ _).mpr
  intro n
  let Q := x.F.energy.bounded (cut (powerSymbol q) n)
  have h := (Q.continuous.tendsto _).comp (hs v)
  apply le_of_tendsto h.norm
  exact hC.mono fun t ht =>
    (sharpCutBound x.F.energy (powerMeas q) _ _).mp (ht _ _ hw) n

private theorem translates_of_strong_and_graphBounds (U : Unitary x.H x.H) (out : Bool)
    (T : Op x.H) (hs : ∀ v, Tendsto (fun t => freeTranslate x U t v) (times out) (𝓝 (T v)))
    (hU : UniformTranslateGraphBound x U out) : translates x U out T := by
  refine ⟨hs, ?_⟩
  intro q hq v ε hε
  obtain ⟨C, hC, hCU⟩ := hU q hq
  obtain ⟨D, hD, hDU⟩ := hU (2*q) (by positivity)
  let w := x.F.energy.power q v
  let P (n : ℕ) := x.F.energy.P (band (powerSymbol (2*q)) n)
  have hw : Graph (x.F.energy.power q) v w := ⟨v.property, rfl⟩
  have htail : Tendsto (fun n => ‖w - P n w‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := w)).sub (bandLimit x.F.energy (powerMeas (2*q)) w)).norm
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨n, hn⟩ := (htail.eventually (gt_mem_nhds hδ)).exists
  let a := P n v
  let b := P n w
  have ha : Graph (x.F.energy.power q) a b :=
    projectionGraph (bandMeas (powerMeas (2*q)) n) (powerMeas q) hw
  have ha₂ : Graph (x.F.energy.power (2*q)) a
      (x.F.energy.bounded (cut (powerSymbol (2*q)) n) v) :=
    cutGraph x.F.energy (powerMeas (2*q)) v n
  let K := D * ‖x.F.energy.bounded (cut (powerSymbol (2*q)) n) v‖
  have hK : 0 ≤ K := mul_nonneg hD (norm_nonneg _)
  have haT := strongLimit_graphBound U out T hs (2*q) D hDU ha₂
  have hbT := strongLimit_graphBound U out T hs q C hCU (graph_sub hw ha)
  have hlim : Tendsto (fun t => ‖freeTranslate x U t a - T a‖) (times out) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hs a).sub_const (T a)).norm
  have hκ : 0 < (ε / 2)^2 / (2 * K + 1) := by positivity
  filter_upwards [hDU, hCU, hlim.eventually (gt_mem_nhds hκ)] with t ht₂ ht hsmall
  obtain ⟨y, hy, hyn⟩ := ht₂ _ _ ha₂
  obtain ⟨z, hz, hzn⟩ := haT
  have he := graph_sub hy hz
  have hbase : Graph (x.F.energy.power 0) (freeTranslate x U t a - T a)
      (freeTranslate x U t a - T a) := (powerZero _ _ _).mpr rfl
  obtain ⟨m, hm, hmn⟩ := powerMidpoint (fockEnergy_nonnegative x.F) (by positivity) hbase he
  have hqeq : (0 + 2*q) / 2 = q := by ring
  rw [hqeq] at hm
  have hzsum : ‖y - z‖ ≤ 2*K := (norm_sub_le _ _).trans (by dsimp [K] at *; linarith)
  have hmle : ‖m‖ ≤ ε / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mp
    refine hmn.trans ((mul_le_mul_of_nonneg_left hzsum (norm_nonneg _)).trans ?_)
    have hsm := (lt_div_iff₀ (show 0 < 2*K+1 by positivity)).mp hsmall
    nlinarith [norm_nonneg (freeTranslate x U t a - T a)]
  obtain ⟨y', hy', hyn'⟩ := ht _ _ (graph_sub hw ha)
  obtain ⟨z', hz', hzn'⟩ := hbT
  have htailBound : ‖y' - z'‖ ≤ ε / 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hn' : ‖w - b‖ < ε / (4 * (C + 1)) := hn
    have hB := (lt_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp hn'
    linarith [show 0 ≤ ‖w - b‖ from norm_nonneg _]
  have heq : (freeTranslate x U t a - T a) +
      (freeTranslate x U t (v - a) - T (v - a)) = freeTranslate x U t v - T v := by
    rw [map_sub, map_sub]
    abel
  change x.F.energy.graphBound q (freeTranslate x U t v - T v) ε
  refine ⟨m + (y' - z'), ?_, (norm_add_le _ _).trans (by linarith)⟩
  rw [← heq]
  exact graph_add hm (graph_sub hy' hz')

private def upperEnergyEvent (c : Constants) (M : UpperMesh) : ℕ → Set ℝ
  | 0 => Iio (c.mass * M.B)
  | j+1 => cellEvent c M j

private theorem upperEnergy_partition (x : Realized c) (M : UpperMesh) (v : x.H.E) :
    HasSum (fun j : ℕ => x.F.energy.P
      (upperEnergyEvent c M j) v) v := by
  let S := upperEnergyEvent c M
  have hS : ∀ j, MeasurableSet (S j) := by
    intro j
    cases j
    · exact measurableSet_Iio
    · exact cellEvent_measurable c M _
  have hlow (j : ℕ) : Disjoint (S 0) (S (j+1)) := by
    apply disjoint_left.mpr
    intro e he hcell
    have hi : e ∈ Ici (c.mass * M.B) := by
      rw [← iUnion_cellEvent]
      exact mem_iUnion.mpr ⟨j, hcell⟩
    exact (not_lt_of_ge hi) (show e < c.mass * M.B from he)
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rcases i with _ | i <;> rcases j with _ | j
    · exact (hij rfl).elim
    · exact hlow j
    · exact (hlow i).symm
    · exact cellEvent_pairwiseDisjoint c M (fun h => hij (congrArg Nat.succ h))
  have hunion : (⋃ j, S j) = univ := by
    apply eq_univ_of_forall
    intro e
    by_cases h : e < c.mass * M.B
    · exact mem_iUnion.mpr ⟨0, h⟩
    · have h' : e ∈ Ici (c.mass * M.B) := le_of_not_gt h
      rw [← iUnion_cellEvent] at h'
      obtain ⟨j, hj⟩ := mem_iUnion.mp h'
      exact mem_iUnion.mpr ⟨j+1, hj⟩
  simpa only [hunion, x.F.energy.unit, one_apply_eq_self] using x.F.energy.add S hS hdis v

private theorem collision_upper_target_below (g : GeneratorLaw p A full) (M : UpperMesh)
    (q : ℝ) (v : x.H.E) :
    collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)
      (x.F.energy.P (Iio (c.mass * M.B)) v) = x.F.energy.P (Iio (c.mass * M.B)) v := by
  let e₀ := c.mass * M.B
  let P := LowerClock.low x e₀
  let u := x.F.energy.P (Iio e₀) v
  have hcount : finiteCount x 1 (u - P u) := by
    apply (finiteCount_iff 1 _).mpr
    intro n hn
    let S := Ioo (0 : ℝ) e₀
    let L := Iio e₀
    have hp : x.F.energy.bounded (ind S) = P := boundedInd _ measurableSet_Ioo
    have hu : x.F.energy.bounded (ind L) v = u := DFunLike.congr_fun (boundedInd _ measurableSet_Iio) v
    filter_upwards [fock_wave_sub x.F n u (P u), ae_timelike_freeTotal c (by omega : 2 ≤ n),
      fock_energy_bounded_wave x.F (indBB measurableSet_Ioo) n u,
      fock_energy_bounded_wave x.F (indBB measurableSet_Iio) n v] with k hsub htime hP hU
    rw [hp] at hP
    rw [hu] at hU
    have hpos : 0 < (freeTotal c.hbar k).1 := (norm_nonneg _).trans_lt htime
    rw [hsub, Pi.sub_apply, hP]
    by_cases h : (freeTotal c.hbar k).1 < e₀
    · have hs : (freeTotal c.hbar k).1 ∈ Ioo (0 : ℝ) e₀ := ⟨hpos, h⟩
      simp [ind, hs]
    · have hl : (freeTotal c.hbar k).1 ∉ Iio e₀ := h
      simp [ind, hl] at hU
      rw [hU, smul_zero, sub_self, Pi.zero_apply]
  change collisionOn (1 - P) (collision x q) u = u
  rw [collisionOn, sub_sub_cancel, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self]
  rw [collision_low g q hcount]
  abel

private theorem collision_upper_target_cell (M : UpperMesh) (q : ℝ) (j : ℕ) (v : x.H.E) :
    collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)
      (cellProjection x M j v) = collision x q (cellProjection x M j v) := by
  let S := Ioo (0 : ℝ) (c.mass * M.B)
  let P := LowerClock.low x (c.mass * M.B)
  let u := cellProjection x M j v
  have hdis : Disjoint S (cellEvent c M j) := by
    apply disjoint_left.mpr
    intro e he hcell
    have hi : e ∈ Ici (c.mass * M.B) := by
      rw [← iUnion_cellEvent]
      exact mem_iUnion.mpr ⟨j, hcell⟩
    exact (not_lt_of_ge hi) he.2
  have hP : P u = 0 := by
    change (x.F.energy.P S * x.F.energy.P (cellEvent c M j)) v = 0
    have he : S ∩ cellEvent c M j = ∅ := disjoint_iff_inter_eq_empty.mp hdis
    rw [← x.F.energy.inter _ _ measurableSet_Ioo (cellEvent_measurable c M j), he]
    have hzero := x.F.energy.mass v (∅ : Set ℝ) MeasurableSet.empty
    rw [measureReal_empty] at hzero
    exact norm_eq_zero.mp (by nlinarith [hzero])
  change collisionOn (1 - P) (collision x q) u = _
  rw [collisionOn, sub_sub_cancel, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self]
  rw [hP, sub_zero, zero_add]

/-- Strong cell convergence suffices for all positive energy graphs of the upper
insertion. The below-threshold complement includes the zero-energy sector. -/
theorem Data.insert_translates_of_cell_limits (g : GeneratorLaw p A full) (R : Data d V)
    (out : Bool)
    (hc : ∀ (j : ℕ) (v : x.H.E), let q : ℝ := if out then -1/2 else 1/2
      Tendsto (fun t => freeTranslate x (R.insert.run 1) t (cellProjection x M j v)) (times out)
        (𝓝 (collision x q (cellProjection x M j v)))) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) := by
  let q : ℝ := if out then -1/2 else 1/2
  let T := collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)
  apply translates_of_strong_and_graphBounds _ out T _ (R.insert_uniformTranslateGraphBounds out).1
  intro v
  let S := upperEnergyEvent c M
  let u (j : ℕ) := x.F.energy.P (S j) v
  let U := freeTranslate x (R.insert.run 1)
  have hrow (j : ℕ) : Tendsto (fun t => U t (u j)) (times out) (𝓝 (T (u j))) := by
    cases j with
    | zero =>
      have hfix t : U t (u 0) = u 0 := by
        change x.F.free (-t) (R.insert.run 1 (x.F.free t (x.F.energy.P (Iio (c.mass * M.B)) v))) = _
        rw [← delayFreeCommutation_of_energyProjection x measurableSet_Iio,
          (R.below (x.F.free t v)).1]
        rw [delayFreeCommutation_of_energyProjection x measurableSet_Iio]
        have h := free_cancel x (-t) (u 0)
        rw [neg_neg] at h
        exact h
      have hT : T (u 0) = u 0 := collision_upper_target_below g M q v
      rw [hT]
      exact tendsto_const_nhds.congr fun t => (hfix t).symm
    | succ j =>
      have hT : T (u (j+1)) = collision x q (cellProjection x M j v) :=
        collision_upper_target_cell M q j v
      rw [hT]
      exact hc j v
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range n, u j) atTop (𝓝 v) :=
    (upperEnergy_partition x M v).tendsto_sum_nat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * (‖T‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hsum δ hδ)).exists
  let w := ∑ j ∈ Finset.range n, u j
  have hw : Tendsto (fun t => U t w) (times out) (𝓝 (T w)) := by
    simp only [w, map_sum]
    exact tendsto_finsetSum _ fun j _ => hrow j
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with t ht
  change dist (U t v) (T v) < ε
  rw [dist_eq_norm] at hn ht ⊢
  have htw := T.le_opNorm (w - v)
  have hd : ‖U t (v - w)‖ = ‖w - v‖ := by
    rw [freeTranslate_norm, norm_sub_rev]
  calc
    _ = ‖U t (v - w) + (U t w - T w) + T (w - v)‖ := by
      rw [map_sub, map_sub]
      congr 1
      abel
    _ ≤ ‖w - v‖ + ‖U t w - T w‖ + ‖T (w - v)‖ := by
      have h₁ := norm_add_le (U t (v - w)) (U t w - T w)
      rw [hd] at h₁
      exact (norm_add_le _ _).trans (add_le_add_left h₁ _)
    _ < ε := by
      have hn' : ‖w - v‖ < ε / (3 * (‖T‖ + 1)) := hn
      have hB := (lt_div_iff₀ (show 0 < 3*(‖T‖+1) by positivity)).mp hn'
      linarith

end QG.Canonical.UpperClock
