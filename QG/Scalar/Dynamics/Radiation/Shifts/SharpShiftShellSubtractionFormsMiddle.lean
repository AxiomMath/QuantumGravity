import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsRows
import QG.Scalar.Fields.Newton.Profiles.NewtonColourDifference

/-! Outside-power forms for the original visible and middle projections. -/

noncomputable section

open MeasureTheory Set QG.Spectral
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_wave middle_project middle_count middle_energy)

namespace QG.Scalar.Dynamics.Radiation

open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private visibleProjection_star visibleProjection_finiteCount
  from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- On a closed energy interval at count cutoff `n`, the visible sum
inherits the local outside-power commutator bound with the same constant. -/
theorem shell_subtraction_power_visible (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n : ℕ) (lo hi b : ℝ)
    {J : Set Space3} (hJ : MeasurableSet J) (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G : Op completedHilbert := (impulseActiveEnergy completedSectors c.hbar hJ).bounded (shellSubtractionWeight b m)
    let B := Icc lo hi
    (∀ i ∈ I, lo ≤ c.mass * (10^5 * r i) →
      ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
        E.P B x = x → E.P B y = y →
        ‖⟪x, G (K n i y) - K n i (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
      E.P B x = x → E.P B y = y →
      ‖⟪x, G (visibleSum c visible stage K I n y) -
        visibleSum c visible stage K I n (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖ := by
  intro E G B hK x y hx hy hxB hyB
  let P (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  have hP (i : ℕ) : IsStarProjection (P i) := visibleProjection_star c visible i stage
  have hB : MeasurableSet B := measurableSet_Icc
  have hBand (i : ℕ) {v : completedHilbert.E} (hv : E.P B v = v) :
      E.P B (P i v) = P i v := by
    have hComm : Commute (P i) (E.P B) := visible_energy_cut c visible i stage hB
    calc
      E.P B (P i v) = P i (E.P B v) :=
        congrArg (fun T : Op completedHilbert => T v) hComm.eq.symm
      _ = P i v := congrArg (P i) hv
  have hComm (i : ℕ) (v : completedHilbert.E) : P i (G v) = G (P i v) := by
    let F := impulseActiveObservable c.hbar hJ
    have hf := shellSubtractionWeight_borel b m
    apply completedSectors.ext
    intro n₀
    filter_upwards [visible_wave c visible i stage n₀ (G v), visible_wave c visible i stage n₀ v,
      F.spectral_bounded completedSectors hf n₀ (P i v),
      F.spectral_bounded completedSectors hf n₀ v] with k hPG hPV hGP hGV
    change completedSectors.wave n₀ (G (P i v)) k =
      shellSubtractionWeight b m (F.value n₀ k) • completedSectors.wave n₀ (P i v) k at hGP
    change completedSectors.wave n₀ (G v) k =
      shellSubtractionWeight b m (F.value n₀ k) • completedSectors.wave n₀ v k at hGV
    rw [hPG, hGP, hPV, hGV]
    split <;> simp
  let w (i : ℕ) := G (K n i (P i y)) - K n i (G (P i y))
  have hPair (i : ℕ) (hi : i ∈ I) :
      ‖⟪P i x, w i⟫_ℂ‖ ≤ κ * (‖P i x‖ * ‖P i (G y)‖) := by
    by_cases hl : lo ≤ c.mass * (10^5 * r i)
    · rw [hComm, ← mul_assoc]
      exact hK i hi hl (P i x) (P i y)
        (visibleProjection_finiteCount c visible i stage hx)
        (visibleProjection_finiteCount c visible i stage hy) (hBand i hxB) (hBand i hyB)
    · let C := Iic (c.mass * (10^5 * r i))
      have hC : MeasurableSet C := measurableSet_Iic
      have hCap : E.P C (P i y) = P i y := visible_energy_cap c visible i stage y
      have hDisjoint : B ∩ C = ∅ :=
        (Set.disjoint_left.mpr fun _ (hb : _ ∈ B) (hc : _ ∈ C) =>
          hl (hb.1.trans hc)).inter_eq
      have hZero : P i y = 0 := by
        calc
          P i y = (E.P B * E.P C) (P i y) := by
            rw [mul_apply_eq_comp, hCap, hBand i hyB]
          _ = 0 := by
            rw [← E.inter _ _ hB hC, hDisjoint]
            exact (lawZero E MeasurableSet.empty (P i y)).mp measure_empty
      rw [hComm i y, hZero]
      simp [w, hZero]
  have hApart : Pairwise fun i j => P i * P j = 0 := fun _ _ hij =>
    outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
  have hProj (v : completedHilbert.E) : Real.sqrt (∑ i ∈ I, ‖P i v‖ ^ 2) ≤ ‖v‖ := by
    have hOrth : Pairwise fun i j => ⟪P i v, P j v⟫_ℂ = 0 := by
      intro i j hij
      rw [← ContinuousLinearMap.adjoint_inner_right, (hP i).isSelfAdjoint.adjoint_eq]
      change ⟪v, (P i * P j) v⟫_ℂ = 0
      simp only [hApart hij, zero_apply, inner_zero_right]
    let Q := ∑ i ∈ I, P i
    have hQ : IsStarProjection Q := disjointProjections_sum P hP hApart I
    have hContract : ‖Q v‖ ≤ ‖v‖ :=
      (Q.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hQ.norm_le _))
    rw [← norm_sum_sq (fun i => P i v) I hOrth, ← sum_apply, Real.sqrt_sq (norm_nonneg _)]
    exact hContract
  have hSum : G (visibleSum c visible stage K I n y) - visibleSum c visible stage K I n (G y) =
      ∑ i ∈ I, P i (w i) := by
    simp only [visibleSum, sum_apply, mul_apply_eq_comp, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change G (P i (K n i (P i y))) - P i (K n i (P i (G y))) = P i (w i)
    dsimp only [w]
    rw [map_sub, hComm i y, hComm i (K n i (P i y))]
  calc
    _ = ‖∑ i ∈ I, ⟪P i x, w i⟫_ℂ‖ := by
      rw [hSum, inner_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← ContinuousLinearMap.adjoint_inner_left, (hP i).isSelfAdjoint.adjoint_eq]
    _ ≤ ∑ i ∈ I, κ * (‖P i x‖ * ‖P i (G y)‖) :=
      norm_sum_le_of_le _ hPair
    _ = κ * ∑ i ∈ I, ‖P i x‖ * ‖P i (G y)‖ := (Finset.mul_sum ..).symm
    _ ≤ κ * (Real.sqrt (∑ i ∈ I, ‖P i x‖ ^ 2) * Real.sqrt (∑ i ∈ I, ‖P i (G y)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I _ _) hκ
    _ ≤ κ * (‖x‖ * ‖G y‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hProj x) (hProj (G y)) (Real.sqrt_nonneg _) (norm_nonneg _)) hκ
    _ = _ := (mul_assoc _ _ _).symm


/-- The middle guard preserves the outside-power commutator estimate for the
raw row minus the visible sum, with one copy of the bound for each row. -/
theorem shell_subtraction_power_difference (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (T : ℕ → Op completedHilbert) (A K : ℕ → ℕ → Op completedHilbert)
    (j : ℕ) (hj : first ≤ j) {C : ℝ} (hT : Difference c visible first stage T C)
    {J : Set Space3} (hJ : MeasurableSet J) (q : ℕ) (b D : ℝ) (hD : c.mass * (16 * r j) ≤ D) {κ : ℝ} (hκ : 0 ≤ κ) :
    let _E : Spectrum completedHilbert := (base c).F.energy
    let G : Op completedHilbert := (impulseActiveEnergy completedSectors c.hbar hJ).bounded (shellSubtractionWeight b q)
    let M := middle c visible stage j
    let Z := difference c visible stage T j
    (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      Z v = M (A n j (M v) -
        ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0)) →
    (∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
      boundedEnergy (base c) D x → boundedEnergy (base c) D y →
      ‖⟪x, G (A n j y) - A n j (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    (∀ i, visible ≤ i → c.mass * (r j / 16) ≤ c.mass * (10^5 * r i) →
      ∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
        boundedEnergy (base c) D x → boundedEnergy (base c) D y →
        ‖⟪x, G (K n i y) - K n i (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖G (Z v) - Z (G v)‖ ≤ 2 * κ * ‖G v‖ := by
  intro E G M Z hRead hA hK n v hv
  let lo := c.mass * (r j / 16)
  let hi := c.mass * (16 * r j)
  let I := commonIndices c visible hi
  let V (m : ℕ) := visibleSum c visible stage K I m
  have hProject := middle_project c visible stage j
  have hM : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hContract (u : completedHilbert.E) : ‖M u‖ ≤ ‖u‖ := by
    apply (M.le_opNorm u).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM.norm_le _) (norm_nonneg u)
  have hBand (u : completedHilbert.E) : E.P (Icc lo hi) (M u) = M u := by
    let B := band c j
    have hB : MeasurableSet B := measurableSet_Icc
    have hRight : M * E.P B = M := by
      let S := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
      change (S * E.P B) * E.P B = S * E.P B
      rw [mul_assoc, ← E.inter _ _ hB hB, inter_self]
    have hLeft : E.P B * M = M := by
      simpa only [star_mul, (E.symm B hB).star_eq, hM.isSelfAdjoint.star_eq]
        using congrArg star hRight
    exact congrArg (fun L : Op completedHilbert => L u) hLeft
  let F := impulseActiveObservable c.hbar hJ
  have hWave (m : ℕ) (u : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave m (G u) k =
        shellSubtractionWeight b q (F.value m k) • completedSectors.wave m u k :=
    F.spectral_bounded completedSectors (shellSubtractionWeight_borel b q) m u
  have hComm (u : completedHilbert.E) : M (G u) = G (M u) := by
    apply completedSectors.ext
    intro m
    filter_upwards [middle_wave c visible stage j m (G u), middle_wave c visible stage j m u,
      hWave m (M u), hWave m u] with k hMG hM' hGM hG
    rw [hMG, hGM, hM', hG]
    split <;> simp
  have hGCount {m : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) m u) :
      finiteCount (base c) m (G u) := by
    refine (finiteCount_iff (x := base c) m (G u)).mpr fun k hk => ?_
    filter_upwards [hWave k u, (finiteCount_iff (x := base c) m u).mp hu k hk] with p hG hZero
    change completedSectors.wave k u p = (0 : Spins k → ℂ) at hZero
    change completedSectors.wave k (G u) p = (0 : Spins k → ℂ)
    rw [hG, hZero, smul_zero]
  have hReadFinite (m : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) m u) :
      Z u = M (A m j (M u) - V m (M u)) := by
    have hUnit : E.P univ (M u) = M u := by rw [E.unit, one_apply_eq_self]
    have hSum := (common_hasSum visible stage K m MeasurableSet.univ
      (middle_energy c visible stage j u)).tsum_eq
    change (∑' i, if visible ≤ i then commonTerm c visible stage K m i (E.P univ (M u)) else 0) =
      ∑ i ∈ I, commonTerm c visible stage K m i (E.P univ (M u)) at hSum
    rw [hUnit] at hSum
    rw [hRead m u hu, hSum]
    simp only [V, visibleSum, sum_apply, mul_apply_eq_comp, commonTerm]
  have hEnergyBand {u : completedHilbert.E} (hu : E.P (Icc lo hi) u = u) :
      boundedEnergy (base c) D u := by
    apply boundedEnergy_mono hD
    change E.P (Iic hi) u = u
    calc
      _ = (E.P (Iic hi) * E.P (Icc lo hi)) u := congrArg (E.P (Iic hi)) hu.symm
      _ = u := by
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
          inter_eq_right.mpr (fun _ h => h.2), hu]
  have hTest (m : ℕ) (x u : completedHilbert.E)
      (hx : finiteCount (base c) m x) (hu : finiteCount (base c) m u) :
      ‖⟪x, G (Z u) - Z (G u)⟫_ℂ‖ ≤ 2 * κ * ‖x‖ * ‖G u‖ := by
    have hxM := middle_count c visible stage j hx
    have huM := middle_count c visible stage j hu
    have hEnergy (w : completedHilbert.E) : boundedEnergy (base c) D (M w) :=
      boundedEnergy_mono hD (middle_energy c visible stage j w)
    let a := G (A m j (M u)) - A m j (G (M u))
    let z₀ := G (V m (M u)) - V m (G (M u))
    have hRaw : ‖⟪M x, a⟫_ℂ‖ ≤ κ * ‖M x‖ * ‖G (M u)‖ :=
      hA m (M x) (M u) hxM huM (hEnergy x) (hEnergy u)
    have hVisible : ‖⟪M x, z₀⟫_ℂ‖ ≤ κ * ‖M x‖ * ‖G (M u)‖ :=
      shell_subtraction_power_visible c visible stage K I m lo hi b hJ q hκ
        (fun i hiI hActive p q hp hq hpB hqB =>
          hK i (Finset.mem_Ico.mp hiI).1 hActive m p q hp hq (hEnergyBand hpB) (hEnergyBand hqB))
        (M x) (M u) hxM huM (hBand x) (hBand u)
    have hExpand : G (Z u) - Z (G u) = M (a - z₀) := by
      rw [hReadFinite m u hu, hReadFinite m (G u) (hGCount hu), ← hComm, hComm u]
      rw [← map_sub]
      congr 1
      dsimp only [a, z₀]
      rw [map_sub]
      abel
    rw [hExpand, ← ContinuousLinearMap.adjoint_inner_left, hM.isSelfAdjoint.adjoint_eq,
      inner_sub_right]
    calc
      _ ≤ ‖⟪M x, a⟫_ℂ‖ + ‖⟪M x, z₀⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ κ * ‖M x‖ * ‖G (M u)‖ + κ * ‖M x‖ * ‖G (M u)‖ := add_le_add hRaw hVisible
      _ = (2 * κ) * (‖M x‖ * ‖G (M u)‖) := by ring
      _ ≤ (2 * κ) * (‖x‖ * ‖G u‖) := by
        rw [← hComm u]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hContract x) (hContract (G u)) (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (by norm_num) hκ)
      _ = _ := (mul_assoc _ _ _).symm
  let z := G (Z v) - Z (G v)
  have hzCount : finiteCount (base c) (n + 1) z := by
    let N : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
    have h₁ : N (G (Z v)) = G (Z v) := hGCount (hT.step j hj n v hv).1
    have h₂ : N (Z (G v)) = Z (G v) := (hT.step j hj n (G v) (hGCount hv)).1
    change N (G (Z v) - Z (G v)) = _
    rw [map_sub N, h₁, h₂]
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have hPair := hTest (n + 1) z v hzCount (finiteCount_mono (Nat.le_succ n) hv)
    change ‖⟪z, z⟫_ℂ‖ ≤ 2 * κ * ‖z‖ * ‖G v‖ at hPair
    rw [inner_self_eq_norm_sq_to_K] at hPair
    have hSq : ‖z‖ ^ 2 ≤ (2 * κ * ‖G v‖) * ‖z‖ := by
      rw [mul_right_comm _ ‖G v‖ ‖z‖]
      simpa using hPair
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))


end QG.Scalar.Dynamics.Radiation
