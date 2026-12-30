import QG.Scalar.Fields.Probes.Moments.ResponseActiveReserveUncovered

/-! The admitted part of the active emission column in the original
polygon coordinates, and the cut estimates it supplies before return. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration QG.Scalar.Binding QG.Witness QG.Approximation
open QG.Canonical.BH.IdleLaw (Live Feed)
open RadialEmissionBank (PhysicalSources physicalLevels)
open MovingShiftGraph (HeadBand)
open private energy_fixes_superset r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private sum_admitted_columns from QG.Scalar.Fields.Probes.Moments.ResponseInitialAdmittedSeries
open private response_graph_finset_sum from QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
open private response_carrier_of_wave_multiplier from QG.Scalar.Fields.Probes.Moments.ResponseInitialAdmittedCarrier
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private response_active_sine_second_le from QG.Scalar.Fields.Probes.Moments.ResponseActiveReserveUncovered
open private reached_wait_capped_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {f : Factors x}
  {src : PhysicalSources x} {E : RadialEmissionBank.FactorInputs src}
  (clock : PhysicalClockFactor.Inputs E f)
  {w : Field x} {J : ℝ} {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier}
  {b : Radius} {p : Body.Calibration b}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

local notation "bank" => PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
local notation "copies" => PhysicalPolygonCopyShift.copies A G windows

/-- Both rotated inputs in the literal admitted emission output. -/
def responseActiveSineAdmitted (j : ℕ) (u : x.H.E) : x.H.E :=
  (bank).source.level 0 (j, true) (responseActiveSineSecond clock j u)

/-- The installed physical carrier stays attached to each admitted row. -/
theorem response_active_sine_admitted_supported (j : ℕ) (u : x.H.E) :
    QG.Canonical.BodyPlacement.Supported x (responseActiveSineAdmitted clock A G windows S actions j u)
      (responseAdmittedCarrier A j) := by
  apply response_admitted_space_supported A G windows (d := 0)
  change (PhysicalAdmittedDepths.level copies 0 j (responseActiveSineSecond clock j u)) ∈ _
  exact Submodule.starProjection_apply_mem _ _

private theorem response_active_sine_admitted_le (j : ℕ) (u : x.H.E) :
    ‖responseActiveSineAdmitted clock A G windows S actions j u‖ ≤
      ‖(PhysicalClockFactor.block clock j).activeProjection u‖ := by
  let P := (bank).source.level 0 (j, true)
  have hP := (bank).source.projection 0 (j, true)
  have hn := IsStarProjection.norm_le P ⟨hP.2, hP.1⟩
  have h := P.le_of_opNorm_le hn (responseActiveSineSecond clock j u)
  exact (h.trans_eq (one_mul _)).trans (response_active_sine_second_le clock j u)

/-- Maximal ordinary graph synthesis on the exact admitted output. The
loss comes from the actual admitted energy cap `r^(5/3)`. The graph
images remain orthogonal on the original polygon carriers. -/
theorem response_active_sine_admitted_power
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ pre y : x.H.E, Graph (x.F.energy.power ((5/3) * q)) pre y →
      let u := f.binding.symm (f.placement.symm pre)
      ∃ out, HasSum (fun j => responseActiveSineAdmitted clock A G windows S actions j u) out ∧
        x.F.energy.graphBound q out (K * ‖y‖) := by
  let V := f.binding.trans f.placement
  let π j := (PhysicalClockFactor.block clock j).activeProjection
  have hBand : HeadBand x (fun j v => V (π j v)) r := active_band clock V source fix
  obtain ⟨L, hL, hBudget⟩ := response_initial_placed_projection_square V π
    (fun j => (PhysicalClockFactor.block clock j).activeProjection_project)
    hBand.lower_pos hBand.fixes (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/3) hq)
  obtain ⟨lo, hLo, hi, hHi, hAdmitted⟩ :=
    PhysicalPolygonEnergyProjection.source_admitted_bands A G windows S
  let D := (1 + c.mass * hi) ^ q
  have hM : 0 < c.mass := mass_pos
  have hHi₀ : 0 ≤ hi := by linarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  refine ⟨D * L, mul_nonneg hD hL, ?_⟩
  intro pre y hy u
  let v j := responseActiveSineAdmitted clock A G windows S actions j u
  let g j := D * r j ^ ((5/3) * q) * ‖π j u‖
  have hRows (j : ℕ) : x.F.energy.graphBound q (v j) (g j) := by
    let a := r j ^ (5/3 : ℝ)
    have ha : 1 ≤ a := Real.one_le_rpow (r_one_le j) (by norm_num)
    have hTop : 0 ≤ c.mass * hi * a := mul_nonneg (mul_nonneg hM.le hHi₀) (zero_le_one.trans ha)
    have hCap : boundedEnergy x (c.mass * hi * a) (v j) := by
      apply energy_fixes_superset x measurableSet_Icc measurableSet_Iic (fun _ h => h.2)
      exact hAdmitted 0 j (responseActiveSineSecond clock j u)
    obtain ⟨z, hz, hzn⟩ := reached_wait_capped_power x.F.energy hE hTop hq hCap
    refine ⟨z, hz, hzn.trans ?_⟩
    have hBase : 1 + c.mass * hi * a ≤ (1 + c.mass * hi) * a := by nlinarith only [ha]
    have hp : (1 + c.mass * hi * a)^q ≤ D * r j ^ ((5/3) * q) := by
      rw [Real.rpow_mul (zero_le_one.trans (r_one_le j)),
        ← Real.mul_rpow (by positivity : 0 ≤ 1 + c.mass * hi) (zero_le_one.trans ha)]
      exact Real.rpow_le_rpow (by positivity) hBase hq
    exact mul_le_mul hp (response_active_sine_admitted_le clock A G windows S actions j u)
      (norm_nonneg _) (mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) _))
  choose z hz hzn using hRows
  have hV (j : ℕ) : QG.Canonical.BodyPlacement.Supported x (v j) (responseAdmittedCarrier A j) :=
    response_active_sine_admitted_supported clock A G windows S actions j u
  have hZ (j : ℕ) : QG.Canonical.BodyPlacement.Supported x (z j) (responseAdmittedCarrier A j) := by
    have hGraph := hz j
    rw [hF] at hGraph
    exact response_carrier_of_wave_multiplier rows hF (hV j) (fun _ k => powerSymbol q (freeTotal c.hbar k).1)
      ((rows.energy_graph (powerMeas q) _ _).mp hGraph)
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, (g j)^2 ≤ (D * (L * ‖y‖))^2 := by
    have hInput : ∑ j ∈ I, (r j ^ ((5/3) * q))^2 * ‖π j u‖^2 ≤ (L * ‖y‖)^2 := by
      simpa only [u, V, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
        using hBudget pre y hy I
    calc
      _ = D^2 * ∑ j ∈ I, (r j ^ ((5/3) * q))^2 * ‖π j u‖^2 := by
        simp only [g, mul_pow, Finset.mul_sum, mul_assoc]
      _ ≤ D^2 * (L * ‖y‖)^2 := mul_le_mul_of_nonneg_left hInput (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hs : Summable fun j => (g j)^2 := summable_of_sum_le (fun j => sq_nonneg _) hFinite
  have hNorm (j : ℕ) : ‖v j‖ ≤ g j := (powerExpansive hE hq (hz j)).trans (hzn j)
  obtain ⟨hv, _⟩ := sum_admitted_columns v (fun i j h => response_admitted_carrier_inner A h (hV i) (hV j)) hs
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (hNorm j) 2)
  obtain ⟨hzS, hBound⟩ := sum_admitted_columns z (fun i j h => response_admitted_carrier_inner A h (hZ i) (hZ j)) hs
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (hzn j) 2)
  have hSquare : Real.sqrt (∑' j, (g j)^2) ≤ D * (L * ‖y‖) := by
    have h := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFinite)
    rwa [Real.sqrt_sq (by positivity)] at h
  refine ⟨∑' j, v j, hv.hasSum, ∑' j, z j, ?_, hBound.trans (hSquare.trans_eq (mul_assoc _ _ _).symm)⟩
  exact graphLimit (powerClosed _ q) hv.hasSum hzS.hasSum
    (Filter.Eventually.of_forall fun I => response_graph_finset_sum I fun j _ => hz j)

section CappedSeries

private def cappedKernel (i j : ℕ) : ℝ := (1 / 2) ^ ((i - j) + (j - i))

private theorem cappedKernel_symm (i j : ℕ) : cappedKernel i j = cappedKernel j i := by
  simp only [cappedKernel, Nat.add_comm]

private theorem cappedKernel_sum (I : Finset ℕ) (i : ℕ) : ∑ j ∈ I, cappedKernel i j ≤ 4 := by
  classical
  let lo := I.filter (· ≤ i)
  let hi := I.filter (fun j => ¬ j ≤ i)
  have hGeom (U : Finset ℕ) : ∑ j ∈ U, (1 / 2 : ℝ)^j ≤ 2 := by
    exact ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum U
      (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  have hLo : ∑ j ∈ lo, cappedKernel i j ≤ 2 := by
    refine le_trans ?_ (hGeom (lo.image (i - ·)))
    rw [Finset.sum_image]
    · apply Finset.sum_le_sum
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2
      simp only [cappedKernel, Nat.sub_eq_zero_of_le hji, Nat.add_zero, le_refl]
    · intro j hj k hk h
      have hji := (Finset.mem_filter.mp hj).2
      have hki := (Finset.mem_filter.mp hk).2
      change i - j = i - k at h
      omega
  have hHi : ∑ j ∈ hi, cappedKernel i j ≤ 2 := by
    refine le_trans ?_ (hGeom (hi.image (· - i)))
    rw [Finset.sum_image]
    · apply Finset.sum_le_sum
      intro j hj
      have hij := (Nat.le_of_not_ge (Finset.mem_filter.mp hj).2)
      simp only [cappedKernel, Nat.sub_eq_zero_of_le hij, Nat.zero_add, le_refl]
    · intro j hj k hk h
      have hij := (Nat.le_of_not_ge (Finset.mem_filter.mp hj).2)
      have hik := (Nat.le_of_not_ge (Finset.mem_filter.mp hk).2)
      change j - i = k - i at h
      omega
  have hPartition := Finset.sum_filter_add_sum_filter_not (s := I) (p := (· ≤ i)) (f := cappedKernel i)
  change (∑ j ∈ lo, cappedKernel i j) + (∑ j ∈ hi, cappedKernel i j) = _ at hPartition
  linarith

private theorem cappedKernel_gram {H : Hilbert} (z : ℕ → H.E) (a : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ i j, ‖⟪z i, z j⟫_ℂ‖ ≤ C * (cappedKernel i j * (a i * a j)))
    (I : Finset ℕ) : ‖∑ j ∈ I, z j‖^2 ≤ 4 * C * ∑ j ∈ I, (a j)^2 := by
  have hK (i j : ℕ) : 0 ≤ cappedKernel i j := by unfold cappedKernel; positivity
  have hSymm : (∑ i ∈ I, ∑ j ∈ I, cappedKernel i j * (a j)^2) =
      ∑ i ∈ I, ∑ j ∈ I, cappedKernel i j * (a i)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [cappedKernel_symm j i]
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, ⟪z i, z j⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
      simp only [inner_sum]
      rfl
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ‖⟪z i, z j⟫_ℂ‖ := by
      simp only [Complex.re_sum]
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Complex.re_le_norm _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, C * (cappedKernel i j * ((a i)^2 + (a j)^2) / 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      refine (hPair i j).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h := mul_le_mul_of_nonneg_left (show a i * a j ≤ ((a i)^2 + (a j)^2)/2 by nlinarith only [sq_nonneg (a i - a j)]) (hK i j)
      exact h.trans_eq (by ring)
    _ = C * ∑ i ∈ I, ∑ j ∈ I, cappedKernel i j * (a i)^2 := by
      have hStep (i : ℕ) : (∑ j ∈ I, C * (cappedKernel i j * ((a i)^2 + (a j)^2) / 2)) =
          C / 2 * ((∑ j ∈ I, cappedKernel i j * (a i)^2) + ∑ j ∈ I, cappedKernel i j * (a j)^2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      calc
        _ = ∑ i ∈ I, C / 2 * ((∑ j ∈ I, cappedKernel i j * (a i)^2) +
            ∑ j ∈ I, cappedKernel i j * (a j)^2) := Finset.sum_congr rfl fun i _ => hStep i
        _ = C / 2 * ((∑ i ∈ I, ∑ j ∈ I, cappedKernel i j * (a i)^2) +
            ∑ i ∈ I, ∑ j ∈ I, cappedKernel i j * (a j)^2) := by
          let U i := ∑ j ∈ I, cappedKernel i j * (a i)^2
          let V i := ∑ j ∈ I, cappedKernel i j * (a j)^2
          change (∑ i ∈ I, C / 2 * (U i + V i)) = C / 2 * ((∑ i ∈ I, U i) + ∑ i ∈ I, V i)
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by rw [hSymm]; ring
    _ ≤ _ := by
      rw [mul_comm 4 C, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (cappedKernel_sum I i) (sq_nonneg _)

/-- Synthesize nested spectral sublevels. Moving the two graph powers
to the smaller dyad gains a summable ratio when σ q ≥ 1. The marked
bank uses the same square budget for two different spectra. -/
theorem response_capped_power_series {H : Hilbert}
    (F : Spectrum H) (hF : F.nonnegative) {σ q D : ℝ} (hσ : 0 ≤ σ)
    (hq : 0 ≤ q) (hPrice : 1 ≤ σ * q) (hD : 0 ≤ D)
    (v : ℕ → H.E) (hV : ∀ j, F.P (Iic (D * r j ^ σ)) (v j) = v j)
    (hSquare : Summable (fun j => (r j ^ (σ * q) * ‖v j‖)^2)) :
    ∃ u, HasSum v u ∧ F.graphBound q u
      (2 * (1 + D)^q * Real.sqrt (∑' j, (r j ^ (σ * q) * ‖v j‖)^2)) := by
  let a j := r j ^ (σ * q) * ‖v j‖
  let C := (1 + D) ^ (q + q)
  have hC : 0 < C := Real.rpow_pos_of_pos (by linarith) _
  have hNorm (j : ℕ) {m : ℝ} (hm : 0 ≤ m) :
      F.graphBound m (v j) ((1 + D)^m * r j^(σ * m) * ‖v j‖) := by
    have hR := Real.one_le_rpow (r_one_le j) hσ
    have hr := zero_le_one.trans hR
    obtain ⟨z, hz, hzn⟩ := reached_wait_capped_power F hF (mul_nonneg hD hr) hm (hV j)
    refine ⟨z, hz, hzn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    rw [Real.rpow_mul (zero_le_one.trans (r_one_le j)),
      ← Real.mul_rpow (by positivity : 0 ≤ 1 + D) hr]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hR]) hm
  choose z hz hzn using fun j => hNorm j hq
  choose w hw hwn using fun j => hNorm j (add_nonneg hq hq)
  have hTwice (i : ℕ) : Graph (F.power q) (z i) (w i) := (powerProduct hF (hz i) q _).mpr (hw i)
  have hBound (i j : ℕ) (hij : i ≤ j) : ‖⟪z i, z j⟫_ℂ‖ ≤ C * (cappedKernel i j * (a i * a j)) := by
    have hBase (k : ℕ) : 0 < r k := zero_lt_one.trans_le (r_one_le k)
    have hScale : r i ^ (σ * q) ≤ cappedKernel i j * r j ^ (σ * q) := by
      have hj : r j = r i * (2 : ℝ)^(j - i) := by
        change (2 : ℝ)^j = (2 : ℝ)^i * (2 : ℝ)^(j - i)
        rw [← pow_add, Nat.add_sub_of_le hij]
      have hK : cappedKernel i j = ((2 : ℝ)^(j - i))⁻¹ := by
        simp only [cappedKernel, Nat.sub_eq_zero_of_le hij, Nat.zero_add, one_div, inv_pow]
      rw [hK, hj, Real.mul_rpow (hBase i).le (by positivity)]
      have hPow : (2 : ℝ)^(j - i) ≤ ((2 : ℝ)^(j - i))^(σ * q) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hPrice
      calc
        _ = ((2 : ℝ)^(j - i))⁻¹ * (r i^(σ * q) * (2 : ℝ)^(j - i)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (hBase i).le _)) (by positivity)
    have hPair := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint F q)) (hz j) (hTwice i)
    rw [← norm_inner_symm, hPair]
    calc
      _ ≤ ‖v j‖ * ‖w i‖ := norm_inner_le_norm _ _
      _ ≤ ‖v j‖ * (C * r i^(σ * (q + q)) * ‖v i‖) := mul_le_mul_of_nonneg_left (hwn i) (norm_nonneg _)
      _ = C * ((r i ^ (σ * q)) * (a i * ‖v j‖)) := by
        rw [mul_add, Real.rpow_add (hBase i)]
        dsimp only [a]
        ring
      _ ≤ C * ((cappedKernel i j * r j ^ (σ * q)) * (a i * ‖v j‖)) := by
        have ha : 0 ≤ a i := mul_nonneg (Real.rpow_nonneg (hBase i).le _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale (mul_nonneg ha (norm_nonneg _))) hC.le
      _ = _ := by dsimp only [a]; ring
  have hPair (i j : ℕ) : ‖⟪z i, z j⟫_ℂ‖ ≤ C * (cappedKernel i j * (a i * a j)) := by
    rcases le_total i j with h | h
    · exact hBound i j h
    · rw [norm_inner_symm, cappedKernel_symm i j, mul_comm (a i) (a j)]
      exact hBound j i h
  have hSum := cappedKernel_gram z a hC.le hPair
  have hzSum : Summable z := by
    refine summable_iff_vanishing_norm.mpr (fun ε hε => ?_)
    have hC' : 0 < 4 * C := by positivity
    obtain ⟨I, hI⟩ := (summable_iff_vanishing_norm.mp hSquare) (ε^2 / (4 * C)) (by positivity)
    refine ⟨I, fun U hU => ?_⟩
    have hT := hI U hU
    change ‖∑ i ∈ U, (a i)^2‖ < _ at hT
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), lt_div_iff₀ hC', mul_comm] at hT
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hSum U).trans_lt hT)
  have hvSum : Summable v := by
    refine summable_iff_vanishing_norm.mpr (fun ε hε => ?_)
    obtain ⟨I, hI⟩ := (summable_iff_vanishing_norm.mp hzSum) ε hε
    exact ⟨I, fun U hU => (powerExpansive hF hq
      (response_graph_finset_sum U fun j _ => hz j)).trans_lt (hI U hU)⟩
  refine ⟨∑' j, v j, hvSum.hasSum, ∑' j, z j, ?_, ?_⟩
  · exact graphLimit (powerClosed _ q) hvSum.hasSum hzSum.hasSum
      (Filter.Eventually.of_forall fun I => response_graph_finset_sum I fun j _ => hz j)
  · have hLimit : ‖∑' j, z j‖ ≤ Real.sqrt (4 * C * ∑' j, (a j)^2) := by
      refine le_of_tendsto' hzSum.hasSum.norm (fun I => ?_)
      rw [← Real.sqrt_sq (norm_nonneg (∑ j ∈ I, z j))]
      exact Real.sqrt_le_sqrt ((hSum I).trans (mul_le_mul_of_nonneg_left
        (hSquare.sum_le_tsum I (fun j _ => sq_nonneg (a j))) (by positivity)))
    refine hLimit.trans_eq ?_
    have hEq : C = ((1 + D)^q)^2 := by dsimp only [C]; rw [Real.rpow_add (by linarith), pow_two]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * C), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by norm_num, hEq, Real.sqrt_sq (by positivity)]

/-- The whole nested ordinary sublevel can be used at each extraction
dyad. The graph values need no assumed output orthogonality or bounded
support overlap. -/
theorem response_ordinary_capped_graph_series {H : Hilbert}
    (F : Spectrum H) (hF : F.nonnegative) {q D : ℝ} (hq : 1 ≤ q) (hD : 0 ≤ D)
    (v : ℕ → H.E) (hV : ∀ j, F.P (Iic (D * r j)) (v j) = v j)
    (hSquare : Summable (fun j => (r j ^ q * ‖v j‖)^2)) :
    ∃ u, HasSum v u ∧ F.graphBound q u (2 * (1 + D)^q * Real.sqrt (∑' j, (r j ^ q * ‖v j‖)^2)) := by
  have h := response_capped_power_series F hF (σ := 1) (q := q) zero_le_one
    (zero_le_one.trans hq) (by simpa only [one_mul] using hq) hD v
    (by simpa only [Real.rpow_one] using hV)
    (by simpa only [one_mul] using hSquare)
  simpa only [one_mul] using h

end CappedSeries

open private energy_marginal from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

private theorem response_admitted_active_budget
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v, f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v) :
    ∃ B₀ ≥ (0 : ℝ), ∀ pre g : x.H.E, Graph (x.F.energy.power (23/15)) pre g →
      let atClock := f.binding.symm (f.placement.symm pre)
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        ‖(PhysicalClockFactor.block clock j).activeProjection atClock‖^2 ≤ (B₀ * ‖g‖)^2 := by
  let V := f.binding.trans f.placement
  let π j := (PhysicalClockFactor.block clock j).activeProjection
  have hBand : HeadBand x (fun j v => V (π j v)) r := active_band clock V source fix
  have hp : (0 : ℝ) ≤ 23/15 := by norm_num
  obtain ⟨B₀, hB₀, hBudget⟩ := response_initial_placed_projection_square V π
    (fun j => (PhysicalClockFactor.block clock j).activeProjection_project)
    hBand.lower_pos hBand.fixes hp
  refine ⟨B₀, hB₀, ?_⟩
  intro pre g hg atClock
  simpa only [atClock, V, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
    using hBudget pre g hg

private theorem response_admitted_low_graph
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (label : Label) (L C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    {A₀ B₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (atClock : x.H.E)
    (budget : ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        ‖(PhysicalClockFactor.block clock j).activeProjection atClock‖^2 ≤ B₀^2)
    (event : Set (ℝ × (ResponseRetainedRow → Prop))) (hEvent : MeasurableSet event) :
    let σ := (responseRetainedObservable c C R₀ patch).spectral rows
    let v := fun j => x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
      (x.J (responseActiveSineAdmitted clock A G windows S actions j atClock)))
    ∃ low, HasSum (fun j => σ.P (event ∩ Prod.fst ⁻¹' Iic (A₀ * r j)) (v j)) low ∧
      x.F.energy.graphBound (23/15) low ((2 * (1 + A₀) ^ (23/15 : ℝ)) * B₀) := by
  intro σ v
  let e j := σ.P (event ∩ Prod.fst ⁻¹' Iic (A₀ * r j)) (v j)
  have hMeas (j : ℕ) : MeasurableSet (event ∩ Prod.fst ⁻¹' Iic (A₀ * r j)) :=
    hEvent.inter (measurable_fst measurableSet_Iic)
  have he (j : ℕ) : x.F.energy.P (Iic (A₀ * r j)) (e j) = e j := by
    rw [← energy_marginal rows C R₀ patch hF measurableSet_Iic]
    change (σ.P (Prod.fst ⁻¹' Iic (A₀ * r j)) * σ.P (event ∩ Prod.fst ⁻¹' Iic (A₀ * r j))) (v j) = _
    rw [← σ.inter _ _ (measurable_fst measurableSet_Iic) (hMeas j),
      inter_eq_right.mpr (fun _ x => x.2)]
  have hNorm (j : ℕ) : ‖e j‖ ≤ ‖(PhysicalClockFactor.block clock j).activeProjection atClock‖ := by
    have hProj : ‖e j‖ ≤ ‖v j‖ := by
      let I := event ∩ Prod.fst ⁻¹' Iic (A₀ * r j)
      change ‖σ.P I (v j)‖ ≤ ‖v j‖
      rw [← boundedInd σ (hMeas j), ← one_mul ‖v j‖]
      have hSym (x : ℝ × (ResponseRetainedRow → Prop)) : ‖ind I x‖ ≤ 1 := by
        by_cases hx : x ∈ I <;> simp [ind, hx]
      exact (σ.bounded (ind I)).le_of_opNorm_le (boundedNorm σ (indBB (hMeas j)) zero_le_one hSym) _
    refine hProj.trans ?_
    change ‖x.energyMap (w.W _ (x.J _))‖ ≤ _
    rw [x.energyMap.norm_map, LinearIsometryEquiv.norm_map, x.J.norm_map]
    exact response_active_sine_admitted_le clock A G windows S actions j atClock
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖e j‖)^2 ≤ B₀^2 := by
    refine le_trans ?_ (budget I)
    simp only [mul_pow]
    gcongr with j
    exact hNorm j
  obtain ⟨low, hLow, z, hz, hzn⟩ := response_ordinary_capped_graph_series x.F.energy
    (freeOrbit x.F c.quantum).positive (q := 23/15) (by norm_num) hA₀ e he
    (summable_of_sum_le (fun _ => sq_nonneg _) hFinite)
  have hSquare : Real.sqrt (∑' j, (r j ^ (23/15 : ℝ) * ‖e j‖)^2) ≤ B₀ := by
    have h := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFinite)
    rwa [Real.sqrt_sq hB₀] at h
  exact ⟨low, hLow, z, hz, hzn.trans (mul_le_mul_of_nonneg_left hSquare (by positivity))⟩

/-- The ordinary sublevels of the exact uncovered admitted output can
all be returned at the incident price. The additional cutoff is measured
at the original extraction dyad, and the actual response mask is retained. -/
theorem response_active_sine_admitted_middle_low_return
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hAssigned : Assigned x f) (label : Label) {L K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) (x.J.symm (x.wait t (x.energyMap.symm v))) z ∧
        ResponseMomentGraph rows 2 (x.J.symm (x.wait t (x.energyMap.symm v))) m ∧
        ‖z‖ + ‖m‖ ≤ M * ‖y‖)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ Q ≥ (0 : ℝ), ∀ (R D t s : ℝ) (u y : x.H.E),
      Graph (x.F.energy.power (23/15)) u y →
      let pre := f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u))))
      let atClock := f.binding.symm (f.placement.symm pre)
      let v := fun j => x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
        (x.J (responseActiveSineAdmitted clock A G windows S actions j atClock)))
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      let event := responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic D
      ∃ low, HasSum (fun j => σ.P (event ∩ Prod.fst ⁻¹' Iic (A₀ * r j)) (v j)) low ∧
        let out := x.J.symm (x.wait s (x.energyMap.symm low))
        ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph rows 2 out m ∧ ‖z‖ + ‖m‖ ≤ Q * ‖y‖ := by
  obtain ⟨B₀, hB₀, hBudget⟩ := response_admitted_active_budget clock source fix
  obtain ⟨D₀, hD₀, hPre⟩ := response_assigned_wait_return_preGraph hAssigned hRadial hRegular
  let P := 2 * (1 + A₀) ^ (23/15 : ℝ)
  let H := B₀ * (D₀ * K)
  refine ⟨M * (P * H), by positivity, ?_⟩
  intro R D t s u y hy pre atClock v σ event
  obtain ⟨a, ha, han⟩ := hEntry u y hy
  obtain ⟨g, hg, hgn⟩ := hPre t _ _ ha
  rw [response_assigned_wait_return_particle_cancel hAssigned] at hg
  have hG : ‖g‖ ≤ D₀ * (K * ‖y‖) := hgn.trans (mul_le_mul_of_nonneg_left han hD₀)
  have hEvent : MeasurableSet event :=
    (responseUncoveredHigh_measurable R).inter (measurable_fst measurableSet_Iic)
  have hBudget' (I : Finset ℕ) :
      ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        ‖(PhysicalClockFactor.block clock j).activeProjection atClock‖^2 ≤ (H * ‖y‖)^2 :=
    (hBudget pre g hg I).trans (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hG hB₀).trans_eq (by dsimp only [H]; ring)) 2)
  obtain ⟨low, hLow, z, hz, hzn⟩ := response_admitted_low_graph clock A G windows S actions
    rows hF label L C R₀ patch hA₀ (show 0 ≤ H * ‖y‖ by positivity) atClock hBudget' event hEvent
  obtain ⟨g₁, g₂, hg₁, hg₂, hn⟩ := hReturn s low z hz
  refine ⟨low, hLow, g₁, g₂, hg₁, hg₂, hn.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hzn hM).trans_eq (by dsimp only [P]; ring)

open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

/-- The actual admitted carrier supplies a polynomial graph bound after
the literal probe, forward identification and any of the original masks.
A rapid Hilbert leakage bound on that same projection therefore suffices
for the critical ordinary graph, without a new graph estimate on the
leakage. -/
theorem response_active_sine_admitted_mask_graph_of_leakage
    (a : Shear c) (rows : Sectors x.H) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary rows W) (hF : x.F = rows.fock c.hbar)
    (hAssigned : Assigned x f) (label : Label) {L : ℝ} (hL : 0 < L)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    ∃ γ ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ (j : ℕ) (u : x.H.E)
      (event : Set (ℝ × (ResponseRetainedRow → Prop))), MeasurableSet event →
      let v := responseActiveSineAdmitted clock A G windows S actions j u
      let p := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.J v))
      let e := ((responseRetainedObservable c C R₀ patch).spectral rows).P event p
      ∀ {B : ℝ}, 0 ≤ B → ‖e‖ ≤ B * r j ^ (-γ) * ‖v‖ →
        x.F.energy.graphBound (23/15) e (Real.sqrt (B * K) * ‖v‖) := by
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨b, A₁, hb, hA₁, hOut⟩ := hAssigned.2.2.2.1 (46/15) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge b
  let m := n + 1
  have hbm : b ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  obtain ⟨A₂, hA₂, hProbe⟩ := response_literal_probe_cut_price w a rows W hx label hL
    (show 0 < m from Nat.succ_pos n)
  rw [← hF] at hProbe
  obtain ⟨lo, hlo, hi, hHi, hAdmitted⟩ := PhysicalPolygonEnergyProjection.source_admitted_bands A G windows S
  have hM : 0 < c.mass := mass_pos
  have hHi₀ : 0 ≤ hi := by linarith
  let D := (1 + c.mass * hi) ^ (m : ℝ)
  let γ := (5/3 : ℝ) * (m : ℝ)
  let K := A₁ * (A₂ * D)
  have hK : 0 < K := by dsimp only [K, D]; positivity
  refine ⟨γ, by positivity, K, hK, ?_⟩
  intro j u event hEvent v p e B hB hLeak
  let R := r j ^ (5/3 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (r_one_le j) (by norm_num)
  have hTop : 0 ≤ c.mass * hi * R := mul_nonneg (mul_nonneg hM.le hHi₀) (zero_le_one.trans hR)
  have hv : x.F.energy.P (Iic (c.mass * hi * R)) v = v := by
    apply energy_fixes_superset x measurableSet_Icc measurableSet_Iic (fun _ h => h.2)
    exact hAdmitted 0 j (responseActiveSineSecond clock j u)
  obtain ⟨z, hz, hzn⟩ := reached_wait_capped_power x.F.energy hE hTop (Nat.cast_nonneg m) hv
  have hZ : ‖z‖ ≤ D * r j ^ γ * ‖v‖ := by
    refine hzn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [show γ = (5/3 : ℝ) * (m : ℝ) from rfl, Real.rpow_mul (zero_le_one.trans (r_one_le j)),
      ← Real.mul_rpow (by positivity : 0 ≤ 1 + c.mass * hi) (zero_le_one.trans hR)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hR]) (Nat.cast_nonneg m)
  obtain ⟨z₁, h₁, hn₁⟩ := hProbe (x.J v) z (by rwa [LinearIsometryEquiv.symm_apply_apply])
  obtain ⟨z₂, h₂, hn₂⟩ := powerMono hE hbm h₁
  obtain ⟨z₃, h₃, hn₃⟩ := closing_apply_graphControl hOut h₂
  have hForward : Graph (x.F.energy.power (46/15)) p z₃ := by
    simpa only [p, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using h₃
  have hNorm : ‖z₃‖ ≤ K * r j ^ γ * ‖v‖ := by
    have h₁' := hn₁.trans (mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hA₂))
    exact (hn₃.trans (mul_le_mul_of_nonneg_left (hn₂.trans h₁') hA₁.le)).trans_eq (by dsimp only [K]; ring)
  have hG : (rows.fock c.hbar).energy.graphBound (46/15) p (K * r j ^ γ * ‖v‖) := by
    rw [← hF]
    exact ⟨z₃, hForward, hNorm⟩
  obtain ⟨z₄, h₄, hn₄⟩ := (responseRetainedObservable c C R₀ patch).energy_graphBound rows hEvent hG
  rw [← hF] at h₄
  obtain ⟨z₅, h₅, hn₅⟩ := powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 46/15)
    ((powerZero (x.F.energy) e e).mpr rfl) h₄
  have hPositive : 0 < r j := zero_lt_one.trans_le (r_one_le j)
  have hPrice : ‖z₅‖^2 ≤ (Real.sqrt (B * K) * ‖v‖)^2 := by
    calc
      _ ≤ (B * r j ^ (-γ) * ‖v‖) * (K * r j ^ γ * ‖v‖) := hn₅.trans
        (mul_le_mul hLeak hn₄ (norm_nonneg _) (by positivity))
      _ = (B * K) * ‖v‖^2 := by
        rw [Real.rpow_neg hPositive.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hPositive γ)]
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hB hK.le)]
  refine ⟨z₅, ?_, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hPrice⟩
  simpa only [show (0 + 46/15 : ℝ) / 2 = 23/15 by norm_num] using h₅


open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
open private boundedAdd from QG.Spectral.Continuous
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

private theorem response_admitted_mask_split {H : Hilbert} (σ : Spectral H (ℝ × (ResponseRetainedRow → Prop)))
    {event : Set (ℝ × (ResponseRetainedRow → Prop))} (he : MeasurableSet event) (D : ℝ) (v : H.E) :
    σ.P (event ∩ Prod.fst ⁻¹' Iic D) v + σ.P (event ∩ Prod.fst ⁻¹' Ioi D) v = σ.P event v := by
  have hLow := he.inter (measurable_fst (measurableSet_Iic (a := D)))
  have hHigh := he.inter (measurable_fst (measurableSet_Ioi (a := D)))
  rw [← boundedInd σ hLow, ← boundedInd σ hHigh, ← boundedAdd σ (indBB hLow) (indBB hHigh)]
  suffices ind (event ∩ Prod.fst ⁻¹' Iic D) + ind (event ∩ Prod.fst ⁻¹' Ioi D) = ind event by
    rw [this, boundedInd σ he]
  ext z
  by_cases hz : z ∈ event
  · rcases le_or_gt z.1 D with h | h
    · simp [ind, hz, h, not_lt.mpr h, Pi.add_apply]
    · simp [ind, hz, h, not_le.mpr h, Pi.add_apply]
  · simp [ind, hz, Pi.add_apply]

/-- A Hilbert leakage bound only above the extraction price implies the
critical graph on the whole exact uncovered projection. The ordinary exit
is counted with its extraction-scale cap. -/
theorem response_active_sine_admitted_uncovered_graph_of_leakage
    (a : Shear c) (rows : Sectors x.H) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary rows W) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v, f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hAssigned : Assigned x f) (label : Label) {L : ℝ} (hL : 0 < L)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    ∃ γ ≥ (0 : ℝ), ∀ {A₀ B₁ : ℝ}, 0 ≤ A₀ → 0 ≤ B₁ →
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      let v := responseActiveSineAdmitted clock A G windows S actions
      let p (j : ℕ) (u : x.H.E) :=
        x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.J (v j u)))
      (∀ j u, ‖σ.P (responseUncoveredHigh (A₀ * r j)) (p j u)‖ ≤ B₁ * r j ^ (-γ) * ‖v j u‖) →
      ∃ Q ≥ (0 : ℝ), ∀ (R : ℝ) (event : Set (ℝ × (ResponseRetainedRow → Prop))),
        MeasurableSet event → event ⊆ responseUncoveredHigh R → ∀ (pre g : x.H.E),
        Graph (x.F.energy.power (23/15)) pre g →
        let u := f.binding.symm (f.placement.symm pre)
        ∃ mid, HasSum (fun j => σ.P event (p j u)) mid ∧
          x.F.energy.graphBound (23/15) mid (Q * ‖g‖) := by
  obtain ⟨γ, hγ, K, hK, hGraph⟩ := response_active_sine_admitted_mask_graph_of_leakage
    clock A G windows S actions a rows W hx hF hAssigned label hL C R₀ patch
  obtain ⟨B₀, hB₀, hBudget⟩ := response_admitted_active_budget clock source fix
  refine ⟨γ, hγ, ?_⟩
  intro A₀ B₁ hA₀ hB₁ σ v p hLeak
  let P := 2 * (1 + A₀) ^ (23/15 : ℝ)
  let F := Real.sqrt (B₁ * K)
  refine ⟨(P + 2 * F) * B₀, by positivity, ?_⟩
  intro R event hEvent hWithin pre g hg u
  obtain ⟨low, hLow, z₁, hz₁, hzn₁⟩ := response_admitted_low_graph clock A G windows S actions
    rows hF label L C R₀ patch hA₀ (show 0 ≤ B₀ * ‖g‖ by positivity) u (hBudget pre g hg) event hEvent
  let high j := event ∩ Prod.fst ⁻¹' Ioi (A₀ * r j)
  have hHigh (j : ℕ) : MeasurableSet (high j) := hEvent.inter (measurable_fst measurableSet_Ioi)
  have hSub (j : ℕ) : high j ⊆ responseUncoveredHigh (A₀ * r j) :=
    fun _ h => ⟨h.2, (hWithin h.1).2⟩
  have hRows (j : ℕ) : x.F.energy.graphBound (23/15) (σ.P (high j) (p j u))
      (F * (B₀ * ‖g‖) * (1/2 : ℝ)^j) := by
    have hSmall : ‖σ.P (high j) (p j u)‖ ≤ ‖σ.P (responseUncoveredHigh (A₀ * r j)) (p j u)‖ := by
      have hh := (responseRetainedObservable c C R₀ patch).contract rows (hHigh j)
        (σ.P (responseUncoveredHigh (A₀ * r j)) (p j u))
      change ‖(σ.P (high j) * σ.P (responseUncoveredHigh (A₀ * r j))) (p j u)‖ ≤ _ at hh
      rwa [← σ.inter _ _ (hHigh j) (responseUncoveredHigh_measurable _), inter_eq_left.mpr (hSub j)] at hh
    obtain ⟨z, hz, hzn⟩ := hGraph j u (high j) (hHigh j) hB₁ (hSmall.trans (hLeak j u))
    refine ⟨z, hz, hzn.trans ?_⟩
    change F * ‖v j u‖ ≤ F * (B₀ * ‖g‖) * (1/2 : ℝ)^j
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    let π := (PhysicalClockFactor.block clock j).activeProjection
    have hBudget' := hBudget pre g hg {j}
    change ∑ i ∈ {j}, (r i ^ (23/15 : ℝ))^2 *
      ‖(PhysicalClockFactor.block clock i).activeProjection u‖^2 ≤ _ at hBudget'
    rw [Finset.sum_singleton, ← mul_pow] at hBudget'
    have hOne : 1 ≤ r j := r_one_le j
    have hWeighted : r j ^ (23/15 : ℝ) * ‖π u‖ ≤ B₀ * ‖g‖ :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hBudget'
    have hScale : (2 : ℝ)^j ≤ r j ^ (23/15 : ℝ) := by
      calc
        _ = r j := rfl
        _ ≤ _ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne
            (by norm_num : (1 : ℝ) ≤ 23/15)
    have hWeighted' : (2 : ℝ)^j * ‖π u‖ ≤ B₀ * ‖g‖ :=
      (mul_le_mul_of_nonneg_right hScale (norm_nonneg _)).trans hWeighted
    refine (response_active_sine_admitted_le clock A G windows S actions j u).trans ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hWeighted'
  obtain ⟨upper, hUpper, z₂, hz₂, hzn₂⟩ := response_graph_geometric_series x.F.energy
    (freeOrbit x.F c.quantum).positive (by norm_num) (by norm_num) (by norm_num) _ hRows
  refine ⟨low + upper, ?_, z₁ + z₂, graph_add hz₁ hz₂, ?_⟩
  · exact (hLow.add hUpper).congr_fun fun j => (response_admitted_mask_split σ hEvent _ (p j u)).symm
  · refine (norm_add_le z₁ z₂).trans ((add_le_add hzn₁ hzn₂).trans_eq ?_)
    change P * (B₀ * ‖g‖) + (F * (B₀ * ‖g‖)) / (1 - 1/2) = _
    ring


/-- The admitted part of the actual active clock cut in placed coordinates. -/
def responseActiveSineAdmittedCut (pre : x.H.E) : x.H.E :=
  ∑' j, responseActiveSineAdmitted clock A G windows S actions j
    (f.binding.symm (f.placement.symm pre))

private theorem response_admitted_cut_operator
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v, f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v) :
    ∃ T : Op x.H, ∀ pre, T pre = responseActiveSineAdmittedCut clock A G windows S actions pre := by
  let V := (f.binding.trans f.placement).symm
  let R (j : ℕ) (pre : x.H.E) := responseActiveSineAdmitted clock A G windows S actions j (V pre)
  let out := responseActiveSineAdmittedCut clock A G windows S actions
  obtain ⟨K, hK, hZero⟩ := response_active_sine_admitted_power clock A G windows S actions
    rows hF source fix (q := 0) le_rfl
  have hWitness (pre : x.H.E) : HasSum (fun j => R j pre) (out pre) ∧ ‖out pre‖ ≤ K * ‖pre‖ := by
    have hPre := (powerZero x.F.energy pre pre).mpr rfl
    rw [show (5/3 : ℝ) * 0 = 0 by ring] at hZero
    obtain ⟨u, hu, z, hz, hn⟩ := hZero pre pre hPre
    change HasSum (fun j => R j pre) u at hu
    have hOut : out pre = u := hu.tsum_eq
    refine ⟨hOut.symm ▸ hu, ?_⟩
    rw [hOut, (powerZero _ _ _).mp hz]
    exact hn
  have hAdd (j : ℕ) (u v : x.H.E) : R j (u + v) = R j u + R j v := by
    simp only [R, responseActiveSineAdmitted, responseActiveSineSecond, map_add]
    abel
  have hSmul (j : ℕ) (k : ℂ) (u : x.H.E) : R j (k • u) = k • R j u := by
    simp only [R, responseActiveSineAdmitted, responseActiveSineSecond, map_smul, ← smul_add]
  let T : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := out
      map_add' := fun u v => (hWitness (u + v)).1.unique
        (((hWitness u).1.add (hWitness v).1).congr_fun fun j => hAdd j u v)
      map_smul' := fun k u => (hWitness (k • u)).1.unique
        (((hWitness u).1.const_smul k).congr_fun fun j => hSmul j k u) }
  exact ⟨T.mkContinuous K (fun u => (hWitness u).2), fun _ => rfl⟩

/-- Conditional completion of the admitted middle return on the original
incident dyads. The outgoing ceiling may vary with each incident dyad. -/
theorem response_active_sine_admitted_middle_series_return_of_leakage
    (a : Shear c) (rows : Sectors x.H) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary rows W) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v, f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hAssigned : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    (label : Label) {L K M : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) (x.J.symm (x.wait t (x.energyMap.symm v))) z ∧
        ResponseMomentGraph rows 2 (x.J.symm (x.wait t (x.energyMap.symm v))) m ∧
        ‖z‖ + ‖m‖ ≤ M * ‖y‖)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    ∃ γ ≥ (0 : ℝ), ∀ {A₀ B₁ : ℝ}, 0 ≤ A₀ → 0 ≤ B₁ →
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      let row := responseActiveSineAdmitted clock A G windows S actions
      let p (j : ℕ) (u : x.H.E) :=
        x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.J (row j u)))
      (∀ j u, ‖σ.P (responseUncoveredHigh (A₀ * r j)) (p j u)‖ ≤ B₁ * r j ^ (-γ) * ‖row j u‖) →
      ∃ b₀ ≥ (1 : ℝ), ∃ Q ≥ (0 : ℝ), ∀ (β : ℝ), b₀ ≤ β →
        ∀ (R N t s : ℝ), 1 ≤ N → ∀ (u y : x.H.E),
        Graph (x.F.energy.power (23/15)) u y →
        let v (i : ℕ) := x.F.energy.P (responseIncidentDyad i) u
        let pre (i : ℕ) := f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L (v i)))))
        let pᵢ (i : ℕ) := x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
          (x.J (responseActiveSineAdmittedCut clock A G windows S actions (pre i))))
        let D (i : ℕ) := N * (1 + (2 : ℝ)^i) ^ β - 1
        ∃ mid, HasSum (fun i => σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D i)) (pᵢ i)) mid ∧
          let out := x.J.symm (x.wait s (x.energyMap.symm mid))
          ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) out z ∧
            ResponseMomentGraph rows 2 out m ∧ ‖z‖ + ‖m‖ ≤ Q * ‖y‖ := by
  obtain ⟨γ, hγ, hCritical⟩ := response_active_sine_admitted_uncovered_graph_of_leakage
    clock A G windows S actions a rows W hx hF source fix hAssigned label hL C R₀ patch
  refine ⟨γ, hγ, ?_⟩
  intro A₀ B₁ hA₀ hB₁ σ row p hLeak
  obtain ⟨Q, hQ, hCritical⟩ := hCritical hA₀ hB₁ hLeak
  obtain ⟨D₀, hD₀, hPre⟩ := response_assigned_wait_return_preGraph hAssigned hRadial hRegular
  let probe := w.W (responseProbe L (amplitude c.hbar label))
  let U := probe.trans x.energyMap
  let pre (t : ℝ) (u : x.H.E) :=
    f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u))))
  let hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨Acut, hAcut⟩ := response_admitted_cut_operator clock A G windows S actions rows hF source fix
  let T (t : ℝ) : Op x.H := unitaryOp U * unitaryOp x.J * Acut *
    unitaryOp (f.radial.symm.trans f.regular.symm) * x.F.free t *
    unitaryOp ((x.F.scaling L).trans x.energyMap)
  have hT (t : ℝ) (u : x.H.E) : T t u = U (x.J
      (responseActiveSineAdmittedCut clock A G windows S actions (pre t u))) := by
    change U (x.J (Acut _)) = _
    rw [hAcut]
    rfl
  let masked (R t : ℝ) : Op x.H := σ.P (responseUncoveredHigh R) * T t
  have hFull (R t : ℝ) (u y : x.H.E) (hy : Graph (x.F.energy.power (23/15)) u y) :
      x.F.energy.graphBound (23/15) (masked R t u) ((Q * (D₀ * K)) * ‖y‖) := by
    obtain ⟨a, ha, han⟩ := hEntry u y hy
    obtain ⟨g, hg, hgn⟩ := hPre t _ _ ha
    rw [response_assigned_wait_return_particle_cancel hAssigned] at hg
    have hG : ‖g‖ ≤ (D₀ * K) * ‖y‖ :=
      (hgn.trans (mul_le_mul_of_nonneg_left han hD₀)).trans_eq (mul_assoc _ _ _).symm
    obtain ⟨mid, hMid, z, hz, hzn⟩ := hCritical R (responseUncoveredHigh R)
      (responseUncoveredHigh_measurable R) (Subset.rfl) (pre t u) g hg
    have hCut (j : ℕ) : σ.P (responseUncoveredHigh R) (p j (f.binding.symm (f.placement.symm (pre t u)))) =
        ((σ.P (responseUncoveredHigh R)).comp ((unitaryOp U).comp (unitaryOp x.J)))
          (row j (f.binding.symm (f.placement.symm (pre t u)))) := rfl
    have hMid' : mid = masked R t u := by
      rw [← hMid.tsum_eq, show masked R t u = σ.P (responseUncoveredHigh R) (T t u) from rfl,
        hT, responseActiveSineAdmittedCut]
      apply HasSum.tsum_eq
      obtain ⟨B₂, _, hZero⟩ := response_active_sine_admitted_power clock A G windows S actions
        rows hF source fix (q := 0) le_rfl
      have hPre₀ : Graph (x.F.energy.power ((5/3) * 0)) (pre t u) (pre t u) := by
        rw [mul_zero]
        exact (powerZero _ _ _).mpr rfl
      obtain ⟨_, hs, _⟩ := hZero (pre t u) (pre t u) hPre₀
      have hs' := hs.mapL ((σ.P (responseUncoveredHigh R)).comp ((unitaryOp U).comp (unitaryOp x.J)))
      rw [← hs.tsum_eq] at hs'
      exact hs'.congr_fun fun j => (hCut j).symm
    exact ⟨z, hMid' ▸ hz, (hzn.trans (mul_le_mul_of_nonneg_left hG hQ)).trans_eq (by ring)⟩
  obtain ⟨b, C₀, hb, hC₀, hOut⟩ := hAssigned.2.2.2.1 (23/15 + 1) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge b
  let m := n + 1
  have hbm : b ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨d, C₁, hd, hC₁, hReg⟩ := (hFactors f.regular (by simp)).2 ((5/3) * m) (by positivity)
  obtain ⟨k, C₂, hk, hC₂, hRad⟩ := (hFactors f.radial (by simp)).2 d hd
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [hAssigned.1]
    exact QG.Canonical.graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  obtain ⟨q, C₃, hq, hC₃, hMap⟩ := hMap k hk
  obtain ⟨C₄, hC₄, hAdmitted⟩ := response_active_sine_admitted_power clock A G windows S actions
    rows hF source fix hm
  obtain ⟨C₅, hC₅, hProbe⟩ := response_literal_probe_cut_price w a rows W hx label hL
    (show 0 < m from Nat.succ_pos n)
  rw [← hF] at hProbe
  let B₀ := (max 1 L⁻¹) ^ q
  let C₆ := C₀ * (C₅ * (C₄ * (C₁ * (C₂ * (C₃ * B₀)))))
  have hC₆ : 0 ≤ C₆ := by positivity
  have hCap (R : ℝ) {cap : ℝ} (hcap : 0 ≤ cap) (t : ℝ) (u y : x.H.E)
      (hu : boundedEnergy x cap u) (hy : Graph (x.F.energy.power (23/15)) u y) :
      x.F.energy.graphBound (23/15 + 1) (masked R t u) (C₆ * (1 + cap)^q * ‖y‖) := by
    obtain ⟨y₁, hy₁, h₁⟩ := reached_wait_capped_power x.F.energy hE hcap hq hu
    have hY₁ : ‖y₁‖ ≤ (1 + cap)^q * ‖y‖ :=
      h₁.trans (mul_le_mul_of_nonneg_left (powerExpansive hE (by norm_num) hy) (by positivity))
    have hScale : x.F.energy.graphBound q (x.F.scaling L u) (B₀ * ‖y₁‖) := by
      rw [hF] at hy₁ ⊢
      exact sharpReturn_scaling_power c rows hL hq hy₁
    obtain ⟨y₂, hy₂, h₂⟩ := hScale
    obtain ⟨y₃, hy₃, h₃⟩ := closing_apply_graphControl hMap hy₂
    obtain ⟨hy₄, h₄⟩ := response_free_energyGraph k t hy₃
    obtain ⟨y₅, hy₅, h₅⟩ := closing_apply_graphControl hRad hy₄
    obtain ⟨y₆, hy₆, h₆⟩ := closing_apply_graphControl hReg hy₅
    obtain ⟨out, hs, y₇, hy₇, h₇⟩ := hAdmitted (pre t u) y₆ hy₆
    rw [← hs.tsum_eq] at hy₇
    change Graph (x.F.energy.power m) (responseActiveSineAdmittedCut clock A G windows S actions (pre t u)) y₇ at hy₇
    obtain ⟨y₈, hy₈, h₈⟩ := hProbe (x.J _) y₇ (by rwa [LinearIsometryEquiv.symm_apply_apply])
    obtain ⟨y₉, hy₉, h₉⟩ := powerMono hE hbm hy₈
    obtain ⟨z, hz, hzn⟩ := closing_apply_graphControl hOut hy₉
    have hRaw : x.F.energy.graphBound (23/15 + 1) (T t u) (C₆ * (1 + cap)^q * ‖y‖) := by
      refine ⟨z, ?_, hzn.trans ?_⟩
      · simpa only [hT, probe, U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using hz
      · rw [h₄] at h₅
        have hB₀ : 0 ≤ B₀ := by positivity
        have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hY₁ hB₀)
        have h₃' := h₃.trans (mul_le_mul_of_nonneg_left h₂' hC₃.le)
        have h₅' := h₅.trans (mul_le_mul_of_nonneg_left h₃' hC₂.le)
        have h₆' := h₆.trans (mul_le_mul_of_nonneg_left h₅' hC₁.le)
        have h₇' := h₇.trans (mul_le_mul_of_nonneg_left h₆' hC₄)
        have h₈' := h₈.trans (mul_le_mul_of_nonneg_left h₇' (zero_le_one.trans hC₅))
        exact (mul_le_mul_of_nonneg_left (h₉.trans h₈') hC₀.le).trans_eq (by dsimp only [C₆]; ring)
    rw [hF] at hRaw ⊢
    exact (responseRetainedObservable c C R₀ patch).energy_graphBound rows
      (responseUncoveredHigh_measurable R) hRaw
  refine ⟨q + 1, by linarith, M * (Q * (D₀ * K) + 2 * C₆), by positivity, ?_⟩
  intro β hβ R N t s hN u y hy v preᵢ pᵢ D
  obtain ⟨mid, hmid, z, hz, hzn⟩ := response_uncovered_middle_series_of_component rows hF C R₀ patch
    (masked R) hC₆ hq hβ (hFull R) (hCap R) R N t hN u y hy
  have hMasked (i : ℕ) :
      σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D i)) (masked R t (v i)) =
        σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D i)) (pᵢ i) := by
    let event := responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D i)
    have hEvent : MeasurableSet event :=
      (responseUncoveredHigh_measurable R).inter (measurable_fst measurableSet_Iic)
    change (σ.P event * σ.P (responseUncoveredHigh R)) (T t (v i)) = σ.P event (pᵢ i)
    rw [← σ.inter _ _ hEvent (responseUncoveredHigh_measurable R),
      inter_eq_left.mpr (fun _ h => h.1), hT]
    rfl
  obtain ⟨z', m', hz', hm', hn⟩ := hReturn s mid z hz
  refine ⟨mid, hmid.congr_fun (fun i => (hMasked i).symm), z', m', hz', hm', hn.trans ?_⟩
  have hDiv : 2 * C₆ / N ≤ 2 * C₆ := div_le_self (mul_nonneg (by norm_num) hC₆) hN
  exact (mul_le_mul_of_nonneg_left (hzn.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right hDiv _) (norm_nonneg _))) hM).trans_eq (mul_assoc _ _ _).symm

end QG.Scalar.Fields
