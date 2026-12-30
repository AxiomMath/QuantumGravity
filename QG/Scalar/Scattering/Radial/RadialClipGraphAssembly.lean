import QG.Scalar.Scattering.Radial.RadialClipGraph
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
import QG.Cosmology.Canonical.ParticleLaw

/-! Uniform clipped number bounds on the upper cells give global joint
power graphs with a fixed polynomial loss in the input energy order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral
open Canonical RadialDelay UpperClock
open private upperEnergyEvent upperEnergy_partition from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
open private upperMass_pos upperEdge_pos upperPowerGraphBound upperGraphRatio
  upperGraphRatio_ge_one unitary_commutes_upperBand from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private theorem upperEnergy_measurable (c : Constants) (M : UpperMesh) (j : ℕ) :
    MeasurableSet (upperEnergyEvent c M j) := by
  cases j with
  | zero => exact measurableSet_Iio
  | succ j => exact cellEvent_measurable c M j

private theorem upperEnergy_parseval (x : Realized c) (M : UpperMesh) (v : x.H.E) :
    HasSum (fun j => ‖x.F.energy.P (upperEnergyEvent c M j) v‖ ^ 2) (‖v‖ ^ 2) := by
  let T := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hs := (upperEnergy_partition x M v).mapL T
  have hT (j : ℕ) : T (x.F.energy.P (upperEnergyEvent c M j) v) =
      ‖x.F.energy.P (upperEnergyEvent c M j) v‖ ^ 2 := by
    let S := upperEnergyEvent c M j
    let P := x.F.energy.P S
    have hS := upperEnergy_measurable c M j
    have hP : P (P v) = P v := by
      change (P * P) v = P v
      rw [show P * P = P by rw [← x.F.energy.inter S S hS hS, Set.inter_self]]
    change (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    calc
      ⟪v, P v⟫_ℂ = ⟪v, P (P v)⟫_ℂ := by rw [hP]
      _ = ⟪P v, P v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (x.F.energy.symm S hS).adjoint_eq]
  simpa only [hT, show T v = ‖v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm] using hs

private theorem radialClip_commute_energy (x : Realized c) {S : Set ℝ} (hS : MeasurableSet S)
    (L r : ℕ) : Commute (x.F.energy.P S) (radialClip (radialNumber x) 0 L r) := by
  apply radialClip_commute
  intro B _
  rw [radialNumber_P_eq]
  exact energy_number_commute x hS ((Set.to_countable B).image _).measurableSet

private def edgePrice (c : Constants) : ℝ := 1 + 2 / c.mass

private theorem edgePrice_ge_one (c : Constants) : 1 ≤ edgePrice c := by
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (upperMass_pos c).le)

private theorem edge_le_price {j : ℕ} {e : ℝ} (he : e ∈ cellEvent c M j) :
    1 + M.edge (j+1) ≤ edgePrice c * (1 + e) := by
  rw [cellEvent_eq_Ico] at he
  have hm := upperMass_pos c
  have he₀ : 0 ≤ e := (mul_nonneg hm.le (upperEdge_pos M j).le).trans he.1
  have hscale : M.edge j ≤ e / c.mass := (le_div_iff₀ hm).mpr (by simpa [mul_comm] using he.1)
  have hedge := (M.ratios j).trans (mul_le_mul_of_nonneg_left hscale (by norm_num))
  have hd : 0 ≤ 2 / c.mass := by positivity
  have hedge' : M.edge (j+1) ≤ (2 / c.mass) * e := by
    convert hedge using 1; ring
  unfold edgePrice
  nlinarith

private theorem upperCell_energy_cost {j q : ℕ} {v e : x.H.E}
    (he : Graph (x.F.energy.power (q : ℝ)) v e) :
    (1 + M.edge (j+1)) ^ q * ‖cellProjection x M j v‖ ≤
      edgePrice c ^ q * ‖cellProjection x M j e‖ := by
  let A := x.F.energy
  let S := cellEvent c M j
  let D : ℝ := (1 + M.edge (j+1)) ^ q
  let K := edgePrice c ^ q
  have hD : 0 ≤ D := by dsimp [D]; positivity [upperEdge_pos M (j+1)]
  have hK : 0 ≤ K := pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (edgePrice_ge_one c)) _
  have hS := cellEvent_measurable c M j
  have hi := indBB hS
  have hq := powerMeas (q : ℝ)
  have hf := graphSmul hi.1 (graphBounded A hi v) (D : ℂ)
  have hg := boundedAfterGraph hq hi he
  have hdom (t : ℝ) : ‖((D : ℂ) • ind S) t‖ ≤ K * ‖(ind S * powerSymbol (q : ℝ)) t‖ := by
    by_cases ht : t ∈ S
    · have ht₀ : 0 ≤ t := by
        have ht' := ht
        change t ∈ cellEvent c M j at ht'
        rw [cellEvent_eq_Ico] at ht'
        exact (mul_nonneg (upperMass_pos c).le (upperEdge_pos M j).le).trans ht'.1
      simp only [Pi.smul_apply, Pi.mul_apply, ind, indicator_of_mem ht, Pi.one_apply, smul_eq_mul, mul_one, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hD, powerSymbol, Real.rpow_natCast,
        Real.norm_of_nonneg (show 0 ≤ (1+t)^q by positivity)]
      change (1 + M.edge (j+1)) ^ q ≤ edgePrice c ^ q * (1 + t) ^ q
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity [upperEdge_pos M (j+1)]) (edge_le_price ht) q
    · simp [Pi.smul_apply, Pi.mul_apply, ind, indicator_of_notMem ht]
  obtain ⟨z, hz, hb⟩ := graphOfDomination (hi.1.const_smul (D : ℂ)) (hi.1.mul hq)
    hg hK (ae_of_all _ hdom)
  rw [graphUnique hz hf, norm_smul, Complex.norm_real, Real.norm_of_nonneg hD,
    boundedInd A hS] at hb
  exact hb

private theorem fixes_projected_output (U : Unitary x.H x.H) {S : Set ℝ}
    (hS : MeasurableSet S) (hfix : ∀ v, U (x.F.energy.P S v) = x.F.energy.P S v)
    (v : x.H.E) : x.F.energy.P S (U v) = x.F.energy.P S v := by
  let P := x.F.energy.P S
  have hP : P.adjoint = P := (x.F.energy.symm S hS).adjoint_eq
  apply ext_inner_left ℂ
  intro z
  change ⟪z, P (U v)⟫_ℂ = ⟪z, P v⟫_ℂ
  calc
    _ = ⟪P z, U v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hP]
    _ = ⟪U (P z), U v⟫_ℂ := by rw [hfix]
    _ = ⟪P z, v⟫_ℂ := U.inner_map_map _ _
    _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, hP]

/-- The ordinary clipped count estimate required on each occupied upper energy cell. -/
def UpperCellClipEstimate (M : UpperMesh) (U : Unitary x.H x.H) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (j L : ℕ) (v : x.H.E),
    cellProjection x M j v = v →
    ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤
      C * (‖radialClip (radialNumber x) 0 L r v‖ + (1 + M.edge (j+1)) ^ (66*r) * ‖v‖)

private theorem upperClip_global (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) =
      x.F.energy.P (Iio (c.mass * M.B)) v)
    {C : ℝ} (hC : 1 ≤ C) (r L : ℕ)
    (hclip : ∀ j v, cellProjection x M j v = v →
      ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤
        C * (‖radialClip (radialNumber x) 0 L r v‖ + (1 + M.edge (j+1)) ^ (66*r) * ‖v‖))
    {v e : x.H.E} (he : Graph (x.F.energy.power ((66*r : ℕ) : ℝ)) v e) :
    ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤
      2 * C * (‖radialClip (radialNumber x) 0 L r v‖ + edgePrice c ^ (66*r) * ‖e‖) := by
  let A := x.F.energy
  let P (j : ℕ) := A.P (upperEnergyEvent c M j)
  let W := radialClip (radialNumber x) 0 L r
  let K := edgePrice c ^ (66*r)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hK : 0 ≤ K := pow_nonneg (zero_le_one.trans (edgePrice_ge_one c)) _
  have hW (j : ℕ) (w : x.H.E) : P j (W w) = W (P j w) :=
    DFunLike.congr_fun (radialClip_commute_energy x (upperEnergy_measurable c M j) L r).eq w
  have hrow (j : ℕ) : ‖P j (W (U v))‖ ≤ C * (‖P j (W v)‖ + K * ‖P j e‖) := by
    rw [hW j (U v), hW j v]
    cases j with
    | zero =>
      have hfix : P 0 (U v) = P 0 v := fixes_projected_output U measurableSet_Iio hbelow v
      rw [hfix]
      exact (le_mul_of_one_le_left (norm_nonneg _) hC).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK (norm_nonneg _))) hC₀)
    | succ j =>
      have hU : P (j+1) (U v) = U (P (j+1) v) := DFunLike.congr_fun (hcell j).eq.symm v
      rw [hU]
      have hfix : cellProjection x M j (P (j+1) v) = P (j+1) v :=
        DFunLike.congr_fun (cellProjection_idempotent x M j) v
      exact (hclip j _ hfix).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (upperCell_energy_cost (M := M) (j := j) he) _) hC₀)
  have hi := upperEnergy_parseval x M (W v)
  have hh := (upperEnergy_parseval x M e).mul_left (K^2)
  have hmajor := (hi.add hh).mul_left (2 * C^2)
  have ho := upperEnergy_parseval x M (W (U v))
  have hsq j : ‖P j (W (U v))‖ ^ 2 ≤ 2*C^2 * (‖P j (W v)‖ ^ 2 + K^2 * ‖P j e‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hrow j) 2).trans ?_
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (sq_nonneg (‖P j (W v)‖ - K * ‖P j e‖)) (sq_nonneg C)
    nlinarith
  have hsum := ho.summable.tsum_le_tsum hsq hmajor.summable
  rw [ho.tsum_eq, hmajor.tsum_eq] at hsum
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*C*(‖W v‖ + K * ‖e‖))).mp
  refine hsum.trans ?_
  have h := mul_nonneg (sq_nonneg C) (mul_nonneg (norm_nonneg (W v)) (mul_nonneg hK (norm_nonneg e)))
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg ‖W v‖), mul_nonneg (sq_nonneg C) (sq_nonneg (K * ‖e‖))]

/-- Summing the upper cell estimates gives energy graph control and the joint
number and energy powers on the same physical realization. The number output
order p uses the common input order 66 times the natural ceiling of p. -/
theorem upper_graphs_of_cell_clip (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) =
      x.F.energy.P (Iio (c.mass * M.B)) v) (hclip : UpperCellClipEstimate M U) :
    GraphControl x.F.energy U ∧ DS.jointPowers x.F U := by
  have hE (p : ℝ) (hp : 0 ≤ p) {v w : x.H.E} (hw : Graph (x.F.energy.power p) v w) :=
    upperPowerGraphBound U (unitary_commutes_upperBand U hcell hbelow) p hp hw
  have hK (p : ℝ) : 0 < upperGraphRatio c M ^ p :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (upperGraphRatio_ge_one c M)) _
  refine ⟨fun p hp => ⟨p, upperGraphRatio c M ^ p, hp, hK p, fun v => hE p hp ⟨v.property, rfl⟩⟩, ?_⟩
  intro p hp
  let r := ⌈p⌉₊
  let q := 66*r
  let K := edgePrice c ^ q
  let E := upperGraphRatio c M ^ p
  have hK₁ : 1 ≤ K := one_le_pow₀ (edgePrice_ge_one c)
  have hpR : p ≤ (r : ℝ) := Nat.le_ceil p
  have hrQ : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show r ≤ q by dsimp [q]; omega)
  obtain ⟨B, _, hbound⟩ := hclip r
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hE₀ : 0 ≤ E := (hK p).le
  have hN (j L : ℕ) (v : x.H.E) (hv : cellProjection x M j v = v) :=
    (hbound j L v hv).trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) (by
      positivity [upperEdge_pos M (j+1)]))
  refine ⟨(q : ℝ), 2*C*K + E, Nat.cast_nonneg _, add_pos_of_nonneg_of_pos (by positivity) (hK p), ?_⟩
  intro v n e hn he
  obtain ⟨n', hn', hnn'⟩ := powerMono (radialNumber_nonnegative x) hrQ hn
  obtain ⟨a', ha', han'⟩ := radialClip_graphBound (x := x) (r := r) (C := 2*C*(‖n‖ + K*‖e‖))
    (v := U v) (fun L => (upperClip_global U hcell hbelow hC r L (fun j w hw => hN j L w hw) he).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left ((radialClip_norm_le_of_graph hn' L).trans hnn') _)
        (by positivity)))
  obtain ⟨a, ha, han⟩ := powerMono (radialNumber_nonnegative x) hpR ha'
  obtain ⟨e', he', hee'⟩ := powerMono (fockEnergy_nonnegative x.F) (hpR.trans hrQ) he
  obtain ⟨b, hb, hbe'⟩ := hE p hp he'
  have hbe : ‖b‖ ≤ E * ‖e‖ := hbe'.trans (mul_le_mul_of_nonneg_left hee' hE₀)
  refine ⟨a, b, ha, hb, (add_le_add (han.trans han') hbe).trans ?_⟩
  calc
    2*C*(‖n‖ + K*‖e‖) + E*‖e‖ ≤ 2*C*(K*‖n‖ + K*‖e‖) + E*(‖n‖ + ‖e‖) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (add_le_add_left (le_mul_of_one_le_left (norm_nonneg n) hK₁) _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC₀)
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg n)) hE₀
    _ = _ := by ring

end QG.Scalar.Scattering
