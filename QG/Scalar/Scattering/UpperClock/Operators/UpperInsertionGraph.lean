import QG.Scalar.Scattering.UpperClock.Operators.UpperCellPairEstimate
import QG.Scalar.Scattering.Radial.RadialProductEnds
import QG.Spectral.Powers
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

/-! Same-order energy control of the upper insertion from preservation of the mesh cells. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace QG.Canonical.UpperClock

open ScalarModel Recognition RadialDelay RadialGroup QG.Spectral QG.Scalar.Scattering

open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}

private theorem upperMass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem upperEdge_pos (M : UpperMesh) (j : ℕ) : 0 < M.edge j := by
  exact M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le j))

theorem cellEvent_eq_Ico (c : Constants) (M : UpperMesh) (j : ℕ) :
    cellEvent c M j = Ico (c.mass * M.edge j) (c.mass * M.edge (j+1)) := by
  ext e
  change e / c.mass ∈ Ico (M.edge j) (M.edge (j+1)) ↔ _
  simp only [mem_Ico, le_div_iff₀ (upperMass_pos c), div_lt_iff₀ (upperMass_pos c), mul_comm c.mass]

theorem cellEvent_pairwiseDisjoint (c : Constants) (M : UpperMesh) :
    Pairwise (Function.onFun Disjoint (cellEvent c M)) := by
  intro i j hij
  change Disjoint (cellEvent c M i) (cellEvent c M j)
  rw [cellEvent_eq_Ico, cellEvent_eq_Ico]
  apply disjoint_left.mpr
  intro e hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (M.ordered.monotone (Nat.succ_le_of_lt h)) (upperMass_pos c).le))
      (hj.1.trans_lt hi.2)
  · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (M.ordered.monotone (Nat.succ_le_of_lt h)) (upperMass_pos c).le))
      (hi.1.trans_lt hj.2)

theorem iUnion_cellEvent (c : Constants) (M : UpperMesh) :
    (⋃ j, cellEvent c M j) = Ici (c.mass * M.B) := by
  ext e
  simp only [mem_iUnion, mem_Ici, cellEvent_eq_Ico, mem_Ico]
  constructor
  · rintro ⟨j, h, -⟩
    apply le_trans _ h
    rw [← M.first]
    exact mul_le_mul_of_nonneg_left (M.ordered.monotone (Nat.zero_le j)) (upperMass_pos c).le
  · intro he
    have hex : ∃ n, e < c.mass * M.edge n := by
      obtain ⟨n, hn⟩ := (M.unbounded.eventually (eventually_gt_atTop (e / c.mass))).exists
      exact ⟨n, by simpa only [div_lt_iff₀ (upperMass_pos c), mul_comm c.mass] using hn⟩
    have hpos : Nat.find hex ≠ 0 := by
      intro hz
      exact (not_lt_of_ge he) (by simpa only [hz, M.first] using Nat.find_spec hex)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    refine ⟨j, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
    simpa only [← Nat.succ_eq_add_one, ← hj] using Nat.find_spec hex

private def upperBand (c : Constants) (M : UpperMesh) : Option ℕ → Set ℝ
  | none => Ico 0 (c.mass * M.B)
  | some j => cellEvent c M j

private theorem upperBand_measurable (c : Constants) (M : UpperMesh) (j : Option ℕ) :
    MeasurableSet (upperBand c M j) := by
  cases j
  · exact measurableSet_Ico
  · exact cellEvent_measurable c M _

private theorem upperBand_below_disjoint (c : Constants) (M : UpperMesh) (j : ℕ) :
    Disjoint (upperBand c M none) (upperBand c M (some j)) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  change e ∈ Ico 0 (c.mass * M.B) at h₁
  have h₃ : e ∈ Ici (c.mass * M.B) := by
    rw [← iUnion_cellEvent]
    exact mem_iUnion.mpr ⟨j, h₂⟩
  exact h₁.2.not_ge h₃

private theorem upperBand_disjoint (c : Constants) (M : UpperMesh) :
    Pairwise (Function.onFun Disjoint (upperBand c M)) := by
  intro i j hij
  rcases i with _ | i <;> rcases j with _ | j
  · exact (hij rfl).elim
  · exact upperBand_below_disjoint c M j
  · exact (upperBand_below_disjoint c M i).symm
  · exact cellEvent_pairwiseDisjoint c M (fun h => hij (congrArg some h))

private theorem iUnion_upperBand (c : Constants) (M : UpperMesh) :
    (⋃ j, upperBand c M j) = Ici 0 := by
  ext e
  simp only [mem_iUnion, mem_Ici]
  have hcut : 0 ≤ c.mass * M.B := mul_nonneg (upperMass_pos c).le M.low.le
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | none => exact hj.1
    | some j =>
      have h : e ∈ Ici (c.mass * M.B) := by
        rw [← iUnion_cellEvent]
        exact mem_iUnion.mpr ⟨j, hj⟩
      exact hcut.trans h
  · intro he
    by_cases h : e < c.mass * M.B
    · exact ⟨none, he, h⟩
    · have h' : e ∈ Ici (c.mass * M.B) := le_of_not_gt h
      rw [← iUnion_cellEvent] at h'
      obtain ⟨j, hj⟩ := mem_iUnion.mp h'
      exact ⟨some j, hj⟩

private def bandLow (c : Constants) (M : UpperMesh) : Option ℕ → ℝ
  | none => 0
  | some j => c.mass * M.edge j

private def bandHigh (c : Constants) (M : UpperMesh) : Option ℕ → ℝ
  | none => c.mass * M.B
  | some j => c.mass * M.edge (j+1)

private theorem upperBand_eq (c : Constants) (M : UpperMesh) (i : Option ℕ) :
    upperBand c M i = Ico (bandLow c M i) (bandHigh c M i) := by
  cases i
  · rfl
  · exact cellEvent_eq_Ico c M _

private theorem bandLow_nonneg (c : Constants) (M : UpperMesh) (i : Option ℕ) :
    0 ≤ bandLow c M i := by
  cases i
  · exact le_rfl
  · exact mul_nonneg (upperMass_pos c).le (upperEdge_pos M _).le

private def upperGraphRatio (c : Constants) (M : UpperMesh) : ℝ :=
  max 2 (1 + c.mass * M.B)

private theorem upperGraphRatio_ge_one (c : Constants) (M : UpperMesh) :
    1 ≤ upperGraphRatio c M := le_trans (by norm_num) (le_max_left _ _)

private theorem bandHigh_bound (c : Constants) (M : UpperMesh) (i : Option ℕ) :
    1 + bandHigh c M i ≤ upperGraphRatio c M * (1 + bandLow c M i) := by
  cases i with
  | none => simpa only [bandLow, bandHigh, upperGraphRatio, add_zero, mul_one] using
      le_max_right 2 (1 + c.mass * M.B)
  | some j =>
    have h := mul_le_mul_of_nonneg_left (M.ratios j) (upperMass_pos c).le
    have h' : 1 + c.mass * M.edge (j+1) ≤ 2 * (1 + c.mass * M.edge j) := by linarith
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      positivity [upperMass_pos c, upperEdge_pos M j]))

private theorem law_apply_of_commute (U : Unitary x.H x.H) {S : Set ℝ} (hS : MeasurableSet S)
    (hU : Commute (unitaryOp U) (x.F.energy.P S)) (v : x.H.E) :
    x.F.energy.law (U v) S = x.F.energy.law v S := by
  let := x.F.energy.finite (U v)
  let := x.F.energy.finite v
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.1
  change (x.F.energy.law (U v)).real S = (x.F.energy.law v).real S
  rw [x.F.energy.mass _ _ hS, x.F.energy.mass _ _ hS]
  have he : x.F.energy.P S (U v) = U (x.F.energy.P S v) :=
    DFunLike.congr_fun hU.eq.symm v
  rw [he, U.norm_map]

private theorem upperMoment_le (U : Unitary x.H x.H)
    (hU : ∀ i, Commute (unitaryOp U) (x.F.energy.P (upperBand c M i)))
    (p : ℝ) (hp : 0 ≤ p) (v : x.H.E) :
    (∫⁻ e, ENNReal.ofReal (‖powerSymbol p e‖ ^ 2) ∂x.F.energy.law (U v)) ≤
      ENNReal.ofReal ((upperGraphRatio c M ^ p) ^ 2) *
        ∫⁻ e, ENNReal.ofReal (‖powerSymbol p e‖ ^ 2) ∂x.F.energy.law v := by
  let g := fun e => ENNReal.ofReal (‖powerSymbol p e‖ ^ 2)
  have hg : Measurable g := ((powerMeas p).norm.pow_const 2).ennreal_ofReal
  let C := ENNReal.ofReal ((upperGraphRatio c M ^ p) ^ 2)
  have hrestrict (w : x.H.E) :
      (∫⁻ e in ⋃ j, upperBand c M j, g e ∂x.F.energy.law w) =
        ∫⁻ e, g e ∂x.F.energy.law w := by
    rw [iUnion_upperBand, ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr_ae
    filter_upwards [positiveAE (fockEnergy_nonnegative x.F) w] with e he
    exact indicator_of_mem he _
  change (∫⁻ e, g e ∂x.F.energy.law (U v)) ≤ C * (∫⁻ e, g e ∂x.F.energy.law v)
  rw [← hrestrict (U v), ← hrestrict v, lintegral_iUnion (upperBand_measurable c M)
    (upperBand_disjoint c M), lintegral_iUnion (upperBand_measurable c M) (upperBand_disjoint c M),
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let S := upperBand c M i
  let lo := bandLow c M i
  have hlo : 0 ≤ lo := bandLow_nonneg c M i
  have he₀ {e} (he : e ∈ S) : 0 ≤ e := by
    change e ∈ upperBand c M i at he
    rw [upperBand_eq] at he
    exact hlo.trans he.1
  have hlow {e} (he : e ∈ S) : (1 + lo) ^ p ≤ ‖powerSymbol p e‖ := by
    rw [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity [he₀ he])]
    change e ∈ upperBand c M i at he
    rw [upperBand_eq] at he
    exact Real.rpow_le_rpow (by positivity) (by linarith [he.1]) hp
  have hhigh {e} (he : e ∈ S) : ‖powerSymbol p e‖ ≤ upperGraphRatio c M ^ p * (1 + lo) ^ p := by
    have hn := he₀ he
    rw [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity [hn]),
      ← Real.mul_rpow (le_trans zero_le_one (upperGraphRatio_ge_one c M)) (by positivity)]
    change e ∈ upperBand c M i at he
    rw [upperBand_eq] at he
    apply Real.rpow_le_rpow (by positivity [hn]) _ hp
    exact (add_le_add_right he.2.le 1).trans (bandHigh_bound c M i)
  calc
    _ ≤ ∫⁻ _ in S, C * ENNReal.ofReal (((1 + lo) ^ p) ^ 2) ∂x.F.energy.law (U v) := by
      apply setLIntegral_mono measurable_const
      intro e he
      unfold C g
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hhigh he) 2)
    _ = C * (∫⁻ _ in S, ENNReal.ofReal (((1 + lo) ^ p) ^ 2) ∂x.F.energy.law v) := by
      rw [setLIntegral_const, setLIntegral_const, law_apply_of_commute U (upperBand_measurable c M i) (hU i), mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply setLIntegral_mono hg
      intro e he
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hlow he) 2)

private theorem upperPowerGraphBound (U : Unitary x.H x.H)
    (hU : ∀ i, Commute (unitaryOp U) (x.F.energy.P (upperBand c M i)))
    (p : ℝ) (hp : 0 ≤ p) {v w : x.H.E} (hw : Graph (x.F.energy.power p) v w) :
    x.F.energy.graphBound p (U v) (upperGraphRatio c M ^ p * ‖w‖) := by
  have hq : 0 ≤ upperGraphRatio c M ^ p := Real.rpow_nonneg
    (le_trans zero_le_one (upperGraphRatio_ge_one c M)) _
  have hw' : Graph (x.F.energy.mult (powerSymbol p)) v w := hw
  have hi := (x.F.energy.domain _ (powerMeas p) _).mp hw'.choose
  have hm := upperMoment_le U hU p hp v
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← graphNorm x.F.energy (powerMeas p) hw',
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at hm
  have hInt : Integrable (fun e => ‖powerSymbol p e‖ ^ 2) (x.F.energy.law (U v)) := by
    refine ⟨((powerMeas p).norm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using hm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨y, hy⟩ := graphExists.mp ((x.F.energy.domain _ (powerMeas p) _).mpr hInt)
  refine ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))).mp ?_⟩
  rw [graphNorm x.F.energy (powerMeas p) hy, ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
  exact hm

private theorem unitary_commutes_upperBand (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) =
      x.F.energy.P (Iio (c.mass * M.B)) v) (i : Option ℕ) :
    Commute (unitaryOp U) (x.F.energy.P (upperBand c M i)) := by
  cases i with
  | some j => exact hcell j
  | none =>
    let S := Ico 0 (c.mass * M.B)
    let L := Iio (c.mass * M.B)
    let P := x.F.energy.P S
    have hSP : x.F.energy.P L * P = P := by
      rw [← x.F.energy.inter L S measurableSet_Iio measurableSet_Ico,
        inter_eq_right.mpr (fun _ h => h.2)]
    have hfix (v : x.H.E) : U (P v) = P v := by
      have h := hbelow (P v)
      change U (x.F.energy.P L (P v)) = _ at h
      rw [show x.F.energy.P L (P v) = P v from DFunLike.congr_fun hSP v] at h
      exact h
    have hself : P.adjoint = P := (x.F.energy.symm _ measurableSet_Ico).star_eq
    apply ContinuousLinearMap.ext
    intro v
    change U (P v) = P (U v)
    rw [hfix]
    apply ext_inner_left ℂ
    intro z
    calc
      ⟪z, P v⟫_ℂ = ⟪P z, v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hself]
      _ = ⟪U (P z), U v⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪z, P (U v)⟫_ℂ := by rw [hfix, ← ContinuousLinearMap.adjoint_inner_left, hself]

/-- A unitary acting inside each upper cell and fixing the lower interval
has uniform translated graph bounds in both directions. -/
theorem uniformTranslateGraphBounds_of_cells (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) =
      x.F.energy.P (Iio (c.mass * M.B)) v) (out : Bool) :
    UniformTranslateGraphBound x U out ∧ UniformTranslateGraphBound x U.symm out := by
  have hforward := unitary_commutes_upperBand U hcell hbelow
  have hback (i : Option ℕ) : Commute (unitaryOp U.symm)
      (x.F.energy.P (upperBand c M i)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply U.injective
    change U (U.symm (x.F.energy.P (upperBand c M i) v)) =
      U (x.F.energy.P (upperBand c M i) (U.symm v))
    rw [U.apply_symm_apply, show ∀ w, U (x.F.energy.P (upperBand c M i) w) =
      x.F.energy.P (upperBand c M i) (U w) from DFunLike.congr_fun (hforward i).eq,
      U.apply_symm_apply]
  constructor
  · apply uniformTranslateGraphBound_of_graphBound _ _ out
    intro p hp
    exact ⟨upperGraphRatio c M ^ p, Real.rpow_nonneg (le_trans zero_le_one (upperGraphRatio_ge_one c M)) _,
      fun _ _ h => upperPowerGraphBound U hforward p hp.le h⟩
  · apply uniformTranslateGraphBound_of_graphBound _ _ out
    intro p hp
    exact ⟨upperGraphRatio c M ^ p, Real.rpow_nonneg (le_trans zero_le_one (upperGraphRatio_ge_one c M)) _,
      fun _ _ h => upperPowerGraphBound U.symm hback p hp.le h⟩

/-- The upper insertion preserves the positive energy scale in both directions. -/
theorem Data.insert_uniformTranslateGraphBounds (R : Data d V) (out : Bool) :
    UniformTranslateGraphBound x (R.insert.run 1) out ∧
      UniformTranslateGraphBound x (R.insert.run 1).symm out :=
  uniformTranslateGraphBounds_of_cells _ R.cells (fun v => (R.below v).1) out

end QG.Canonical.UpperClock
