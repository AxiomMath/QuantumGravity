import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayGuarded
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMovingGuard

/-! Guard identities for the local and visible subtraction rows at the moving count allowance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ContinuousLinearMap ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private ray_visible_soft from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVisible
open private opening_guard_stage from QG.Scalar.Dynamics.Einstein.Opening.OpeningMovingGuard
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The common visible sum is fixed by both guards at every comparable dyad,
even when the visible operator uses a larger input-count cutoff. -/
theorem opening_visible_rows (c : Constants) (visible : ℕ) (W : Canonical.RadialDelay.Windows)
    (K : ℕ → ℕ → Op completedHilbert) (spectators : NewtonRaySpectators c visible K)
    {C : ℝ} (hC : 0 ≤ C) (hidden : Hidden c visible K C)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {n m : ℕ} {v : completedHilbert.E}, n ≤ m → (n : ℝ) ≤ B * openingSubtractionLoad c W d →
        finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
        (∀ k, ∀ᵐ u ∂volume, completedSectors.wave k v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        let stage (i : ℕ) := W.stage (r i)
        let y := newtonColourVisible c visible stage K d m v
        outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) y = y ∧
        middle c visible stage j y = y ∧ NewtonHitSupport c j y := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  let scale := 2 * c.mass * (10^5 : ℝ)
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  let stageWeight (d : ℝ) := (W.stage (d/(8*c.mass)) : ℝ)^(23/32 : ℝ)
  have hArg : Tendsto (fun d : ℝ => d/(8*c.mass)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  let allowance := (1000/8 : ℝ) * (B+1) * scale^2
  have hAllowance : 0 < allowance := by dsimp only [allowance]; positivity
  have hStageLoss : ∀ᶠ d : ℝ in atTop,
      c.mass * ((B+1) * stageWeight d) * scale^2 ≤ d/1000 := by
    filter_upwards [hArg.eventually (opening_guard_stage W hAllowance)] with d h
    obtain ⟨hPos, hBound, _⟩ := h
    change 0 < allowance * stageWeight d at hPos
    change allowance * stageWeight d * (128 : ℝ)^2 * 32 ≤ d/(8*c.mass) at hBound
    have hSmall := (show allowance * stageWeight d ≤ allowance * stageWeight d * (128 : ℝ)^2 * 32
      by nlinarith only [hPos.le]).trans hBound
    have hPaid := (le_div_iff₀ (show 0 < 8*c.mass by positivity)).mp hSmall
    calc
      _ = (allowance * stageWeight d * (8*c.mass))/1000 := by dsimp only [allowance]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hPaid (by norm_num)
  filter_upwards [opening_moving_guard c visible W (K := B+1) (by positivity),
    (W.unbounded.comp hArg).eventually_ge_atTop 1, hStageLoss, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((8/c.mass) * scale^2)] with d guard hStage hLoss hd hFrequency
  intro j hj n m v hnm hn hv hBand hSoft stage y
  have hd₀ := zero_lt_one.trans_le hd
  have hStageOne : 1 ≤ stageWeight d :=
    Real.one_le_rpow (by exact_mod_cast hStage) (by norm_num)
  have hLoad : 1 ≤ openingSubtractionLoad c W d :=
    (one_le_pow₀ hd (n := 2)).trans (le_mul_of_one_le_left (sq_nonneg d) hStageOne)
  have hn₁ : ((n + 1 : ℕ) : ℝ) ≤ (B+1) * openingSubtractionLoad c W d := by
    push_cast
    linarith only [hn, hLoad]
  let E := (base c).F.energy
  let I := commonIndices c visible (128*d)
  let S := visibleSum c visible stage K I
  let G := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
  let M := middle c visible stage j
  let D (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  let term (i : ℕ) := D i (K n i (D i v))
  have hStep (k : ℕ) (hk : finiteCount (base c) k v) :
      finiteCount (base c) (k + 1) (S k v) :=
    (visibleSum_count_bound c visible stage K I k
      (C := C * ((k : ℝ) + 1)) (by positivity)
      (fun i hi => hidden.step i (Finset.mem_Ico.mp hi).1 k) hk).1
  have hStable : S m v = S n v := by
    have hvm := finiteCount_mono hnm hv
    have hLeft := hStep m hvm
    have hRight := finiteCount_mono (Nat.succ_le_succ hnm) (hStep n hv)
    let z := S m v - S n v
    have hz : finiteCount (base c) (m+1) z := by
      let P : Op completedHilbert := (base c).F.number.P (Iic ((m + 1 : ℕ) : ℝ))
      change P (S m v) = S m v at hLeft
      change P (S n v) = S n v at hRight
      change P (S m v - S n v) = S m v - S n v
      rw [map_sub P, hLeft, hRight]
    have hPair (k : ℕ) (hk : finiteCount (base c) k v) :
        ⟪S k v, z⟫_ℂ = ⟪v, S (m+1) z⟫_ℂ :=
      visibleSum_symmetric c visible stage K I k (m+1)
        (fun i hi => hidden.symmetric i (Finset.mem_Ico.mp hi).1 k (m+1)) hk hz
    have hZero : ⟪z, z⟫_ℂ = 0 := by
      change ⟪S m v - S n v, z⟫_ℂ = 0
      rw [inner_sub_left, hPair m hvm, hPair n hv, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  have hCarryBand (i : ℕ) {k : ℝ} {w : completedHilbert.E}
      (hw : E.P (newtonColourBand d k) w = w) :
      E.P (newtonColourBand d k) (D i w) = D i w := by
    have hComm := DFunLike.congr_fun (visible_energy_cut c visible i stage
      (show MeasurableSet (newtonColourBand d k) from measurableSet_Icc)).eq w
    change D i (E.P (newtonColourBand d k) w) = E.P (newtonColourBand d k) (D i w) at hComm
    rw [hw] at hComm
    exact hComm.symm
  have hTerm (i : ℕ) (hi : i ∈ I) :
      G (term i) = term i ∧ M (term i) = term i ∧ NewtonHitSupport c j (term i) := by
    let w := D i v
    have hwBand : E.P (newtonColourBand d 3) w = w := hCarryBand i hBand
    by_cases hActive : d ≤ scale * r i
    · let a := (r i ^ 4)⁻¹
      have ha : 0 ≤ a := inv_nonneg.mpr (pow_nonneg (radialDyad_pos i).le 4)
      have hRadius : d/scale ≤ r i := (div_le_iff₀ hScale).mpr (by simpa only [mul_comm] using hActive)
      have hRadiusSq : (d/scale)^2 ≤ (r i)^2 :=
        pow_le_pow_left₀ (by positivity) hRadius 2
      have hInv : a ≤ ((d/scale)^2)⁻¹ :=
        inv_anti₀ (by positivity)
          (hRadiusSq.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)))
      have hAfterLoss : c.mass * ((n+1 : ℕ) : ℝ) * a ≤ d/1000 := calc
        _ ≤ (c.mass * ((B+1) * openingSubtractionLoad c W d)) * ((d/scale)^2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn₁ hMass.le) hInv ha (by positivity)
        _ = c.mass * ((B+1) * stageWeight d) * scale^2 := by
          dsimp only [openingSubtractionLoad, stageWeight]
          field_simp [hd₀.ne', hScale.ne']
        _ ≤ _ := hLoss
      have hBeforeLoss : c.mass * (n : ℝ) * a ≤ d/1000 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.le_succ n) hMass.le) ha).trans hAfterLoss
      have hSqrt : Real.sqrt (8*d/c.mass) ≤ r i := by
        rw [← Real.sqrt_sq (radialDyad_pos i).le]
        apply Real.sqrt_le_sqrt
        calc
          _ = (8/c.mass)*d := by ring
          _ ≤ (d/scale^2)*d := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (by positivity)).mpr hFrequency) hd₀.le
          _ = (d/scale)^2 := by field_simp [hScale.ne']
          _ ≤ _ := hRadiusSq
      have hSoftCut : a ≤ (Real.sqrt (8*d/c.mass))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (by positivity))
          (hSqrt.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))
      let T := K n i
      have hw : finiteCount (base c) n w := visibleProjection_finiteCount c visible i stage hv
      have hTw : finiteCount (base c) (n+1) (T w) :=
        (hidden.step i (Finset.mem_Ico.mp hi).1 n w hw).1
      have hHidden := spectators i (Finset.mem_Ico.mp hi).1 n
      have hTwBand : E.P (newtonColourBand d 10) (T w) = T w :=
        newton_ray_visible_band hd₀ ha hBeforeLoss hAfterLoss hHidden.1 hw hTw hwBand
      have hTwSoft := hHidden.2 hSoftCut (ray_visible_soft c visible i stage hSoft)
      have hCount := visibleProjection_finiteCount c visible i stage hTw
      have hBand' := hCarryBand i hTwBand
      have hSoft' := ray_visible_soft c visible i stage hTwSoft
      exact guard j hj hn₁ hCount hBand' hSoft'
    · have hZero : w = 0 := by
        apply completedSectors.ext
        intro k
        have hWave := energy_wave (base c)
          (show MeasurableSet (newtonColourBand d 3) from measurableSet_Icc) k w
        rw [hwBand] at hWave
        have hCap := (boundedEnergy_iff (x := base c) _ w).mp
          (visible_energy_cap c visible i stage v) k
        filter_upwards [hWave, hCap, wave_zero completedSectors k] with u hu hCap hZero
        rw [hZero]
        by_cases hE : (freeTotal c.hbar u).1 ∈ newtonColourBand d 3
        · have hLower : d - 3 * (d/1000) ≤ (freeTotal c.hbar u).1 := hE.1
          have hSmall : 2 * (c.mass * (10^5 * r i)) < d := by
            simpa only [scale, mul_assoc] using lt_of_not_ge hActive
          exact hCap (by linarith only [hd, hSmall, hLower])
        · exact hu.trans (ite_eq_right hE)
      have hTermZero : term i = 0 := by
        change D i (K n i w) = 0
        rw [hZero, map_zero, map_zero]
      rw [hTermZero, map_zero, map_zero]
      refine ⟨rfl, rfl, fun n => ?_⟩
      filter_upwards [wave_zero completedSectors n] with u hu hne
      exact (hne hu).elim
  change G (S m v) = S m v ∧ M (S m v) = S m v ∧ NewtonHitSupport c j (S m v)
  have hSum : S n v = ∑ i ∈ I, term i := by
    simp only [S, visibleSum, sum_apply, mul_apply_eq_comp, term, D]
  rw [hStable, hSum]
  refine ⟨?_,?_,newton_hit_support_sum I term (fun i hi => (hTerm i hi).2.2)⟩
  · rw [map_sum G]
    exact Finset.sum_congr rfl fun i hi => (hTerm i hi).1
  · rw [map_sum M]
    exact Finset.sum_congr rfl fun i hi => (hTerm i hi).2.1

/-- Both placements on the local orbit use a common moving
count allowance and the square gap of the current colour. -/
theorem opening_guarded_rows {c : Constants} {visible : ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {C B : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ i : Bool, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {k : ℕ}, k % 2 = (if i then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
      ∀ {n m : ℕ}, n ≤ m → (n:ℝ) + 1 ≤ B * openingSubtractionLoad c W d →
      ∀ {w : completedHilbert.E}, finiteCount (base c) n w →
        (base c).F.energy.P (newtonColourBand d 3) w = w → newtonLocalVacuum k w = w →
        let stage (i : ℕ) := W.stage (r i)
        let F := (D i).row m
        let T := newtonColourVisible c visible stage (K i) d m
        let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
        let M := middle c visible stage j
        P w = w ∧ M w = w ∧ P (F w) = F w ∧ M (F w) = F w ∧
          P (T w) = T w ∧ M (T w) = T w ∧
          NewtonHitSupport c j w ∧ NewtonHitSupport c j (F w) ∧ NewtonHitSupport c j (T w) := by
  have common := eventually_all.mpr fun i =>
    opening_visible_rows c visible W (K i) (spectators i) hC (hidden i) hB
  have transfers := eventually_all.mpr fun i => (D i).transfer
  filter_upwards [eventually_gt_atTop (0 : ℝ), opening_moving_guard c visible W hB,
    common, transfers] with d hd guard visibleStep transfer
  simp only [neg_div] at guard visibleStep
  intro i j hj k hk hCap n m hnm hCount w hw hBand hVac stage F T P M
  let E : Spectrum completedHilbert := (base c).F.energy
  have soft {v : completedHilbert.E} (hv : newtonLocalVacuum k v = v) :
      ∀ l, ∀ᵐ u ∂volume, completedSectors.wave l v u ≠ 0 →
        ∀ a, frequency c (u a) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro l
    filter_upwards [(newton_ray_vacuum_iff _ _).mp hv l] with u hu hne a
    exact (mul_le_mul_of_nonneg_left (hu hne a) (show 0 ≤ c.length from Real.sqrt_nonneg _)).trans hCap
  have widen {v : completedHilbert.E} {a : ℝ} (ha : a ≤ 10)
      (hv : E.P (newtonColourBand d a) v = v) : E.P (newtonColourBand d 10) v = v :=
    (congrArg (E.P (newtonColourBand d 10)) hv.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd ha) v).trans hv)
  have hn := (le_add_of_nonneg_right zero_le_one).trans hCount
  obtain ⟨hP, hM, hHit⟩ := guard j hj hn hw (widen (by norm_num : (3:ℝ) ≤ 10) hBand) (soft hVac)
  have hm := finiteCount_mono hnm hw
  have hEq : F w = (D i).row n w :=
    graphUnique ((D i).step m w hm).1 ((D i).step n w hw).1
  have hRise : finiteCount (base c) (n+1) (F w) := hEq.symm ▸ (D i).raises n w hw
  have hF : E.P (newtonColourBand d 4) (F w) = F w := transfer i hm hBand
  have hSoft := soft (newton_ray_vacuum_row rotation i hk hm hVac)
  have hNext : ((n+1:ℕ):ℝ) ≤ B * openingSubtractionLoad c W d := by simpa only [Nat.cast_add,Nat.cast_one] using hCount
  obtain ⟨hPF, hMF, hHitF⟩ := guard j hj hNext hRise (widen (by norm_num : (4:ℝ) ≤ 10) hF) hSoft
  obtain ⟨hPT,hMT,hT⟩ := visibleStep i j hj hnm hn hw hBand (soft hVac)
  exact ⟨hP, hM, hPF, hMF, hPT, hMT, hHit, hHitF, hT⟩

end QG.Scalar.Dynamics.Einstein
