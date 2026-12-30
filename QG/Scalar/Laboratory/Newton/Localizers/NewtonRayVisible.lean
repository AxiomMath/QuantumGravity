import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayGuard
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySpectators
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSupport
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVisibleBand
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

/-! Exact guard action on the common visible sum of a soft Newton input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ContinuousLinearMap ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem ray_visible_soft (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    {a : ℝ} {v : completedHilbert.E}
    (hv : ∀ m, ∀ᵐ u ∂volume, completedSectors.wave m v u ≠ 0 → ∀ k, frequency c (u k) ≤ a) :
    ∀ m, ∀ᵐ u ∂volume,
      completedSectors.wave m (outerVisibleCarrierProjection completedSectors c visible i stage v) u ≠ 0 →
        ∀ k, frequency c (u k) ≤ a := by
  intro m
  filter_upwards [visible_wave c visible i stage m v, hv m] with u hWave hSoft hNonzero
  apply hSoft
  intro hZero
  exact hNonzero (hWave.trans (by simp only [hZero, ite_self]))

/-- The common visible sum is fixed by both guards at every comparable dyad,
even when the visible operator uses a larger input-count cutoff. -/
theorem newton_ray_visible_rows (c : Constants) (visible : ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (spectators : NewtonRaySpectators c visible K)
    {C : ℝ} (hC : 0 ≤ C) (hidden : Hidden c visible K C)
    {stage : ℕ → ℕ} (growth : Tendsto stage atTop atTop) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {n m : ℕ} {v : completedHilbert.E}, n ≤ m → (n : ℝ) ≤ B*d^2 →
        finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
        (∀ k, ∀ᵐ u ∂volume, completedSectors.wave k v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        let y := newtonColourVisible c visible stage K d m v
        outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) y = y ∧
        middle c visible stage j y = y ∧ NewtonHitSupport c j y := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  let scale := 2 * c.mass * (10^5 : ℝ)
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  filter_upwards [newton_ray_guard c visible growth (K := B+1) (by positivity),
    newton_hit_support c visible growth (B := B+1) (by positivity),
    eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (c.mass * (B+1) * scale^2 * 1000),
    eventually_ge_atTop ((8/c.mass) * scale^2)] with d guard support hd hLoss hFrequency
  intro j hj n m v hnm hn hv hBand hSoft y
  have hd₀ := zero_lt_one.trans_le hd
  have hn₁ : ((n + 1 : ℕ) : ℝ) ≤ (B+1)*d^2 := by
    push_cast
    linarith only [hn, one_le_pow₀ hd (n := 2)]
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
        _ ≤ (c.mass * ((B+1)*d^2)) * ((d/scale)^2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn₁ hMass.le) hInv ha (by positivity)
        _ = c.mass * (B+1) * scale^2 := by field_simp [hd₀.ne', hScale.ne']
        _ ≤ _ := (le_div_iff₀ (by norm_num)).mpr hLoss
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
      have pass := guard j hj hn₁ hCount hBand' hSoft'
      exact ⟨pass.1,pass.2,support j hj hn₁ hCount hBand' hSoft'⟩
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

/-- The common visible sum is fixed by both guards at every comparable dyad,
even when the visible operator uses a larger input-count cutoff. -/
theorem newton_ray_visible (c : Constants) (visible : ℕ)
    (K : ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    {C : ℝ} (hC : 0 ≤ C) (hidden : Hidden c visible (hiddenLift c K) C)
    {stage : ℕ → ℕ} (growth : Tendsto stage atTop atTop) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {n m : ℕ} {v : completedHilbert.E}, n ≤ m → (n : ℝ) ≤ B*d^2 →
        finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
        (∀ k, ∀ᵐ u ∂volume, completedSectors.wave k v u ≠ 0 →
          ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        let y := newtonColourVisible c visible stage (hiddenLift c K) d m v
        outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) y = y ∧
        middle c visible stage j y = y := by
  filter_upwards [newton_ray_visible_rows c visible _ (newton_ray_spectators_lift c visible K)
    hC hidden growth hB] with d pass j hj n m v hnm hn hv hBand hSoft
  obtain ⟨left,right,_⟩ := pass j hj hnm hn hv hBand hSoft
  exact ⟨left,right⟩

end QG.Scalar.Laboratory
