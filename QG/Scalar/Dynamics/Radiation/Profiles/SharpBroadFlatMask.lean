import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFactor
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadInterior
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin

/-! Rapid flatness of the registered Newton mask on the near dyads. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem broad_charge_le_square (c : Constants) (B t : ℝ) {m : ℕ} (k : Shell m) :
    (newtonColourCharge c B t).value m k ≤
      c.length^2 * responseSquareObservable.value m k := by
  simp only [newtonColourCharge, responseSquareObservable, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ frequency c (k i)^2 := by
      split_ifs
      · exact min_le_left _ _
      · exact sq_nonneg _
    _ = _ := mul_pow _ _ _

/-- The square cap for a small incident centre lies on the occupation plateau.
The independent carrier and energy estimates give a rapid error for the full mask. -/
theorem BroadInputs.flatMask
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {L R D : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hsmall : Tendsto (fun n => responseCoherentSquareCenter (toAmp c (y n)) * Real.sqrt (1 + (W₀.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0)) (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ j i, (L n)^(98/100 : ℝ) ≤ r (Z.window.d+i) →
      r (Z.window.d+i) ≤ (L n)^(102/100 : ℝ) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ‖Y.mask j i u - u‖ ≤ (L n)^(-p) * D n := by
  let K := c.length^2
  let M := max (a * K) K
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hM : 0 < M := (sq_pos_of_pos hLength).trans_le (le_max_right _ _)
  let t := (δ^2 / 4) / M
  have ht : 0 < t := by dsimp only [t]; positivity
  have hMt : M * t = δ^2 / 4 := by
    dsimp only [t]
    rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
  have hMargin : 0 < t / 2 := half_pos ht
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop (5 : ℝ), h.1,
    hL.eventually (softGuard_stage_lower W₀ ht), hsmall.eventually_le_const hMargin,
    hL.eventually (broad_reference_ceiling c), h.square hL hy hp',
    h.carrier hL hy hI Ec hp', h.cut completedSectors rfl hL hy.centre (p+1) hp']
    with n hLarge hInput hFloor hStage hCeiling hSquare hCarrier hEnergy
  intro j i hLo hHi u
  let l := L n
  let s := r (Z.window.d+i)
  let w := Z.window.J i
  let S₀ := 1 + (W₀.stage (l^5) : ℝ)
  let S := Real.sqrt S₀
  let J := t / S
  let H := newtonGlobalSmooth c δ a (r j) s w
  let A := Y.mask j i
  have hS₀ : 1 ≤ S₀ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hS : 0 < S := Real.sqrt_pos.2 (zero_lt_one.trans_le hS₀)
  have hSle : S ≤ S₀ := by
    dsimp only [S]
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hS₀ (by norm_num : (1/2:ℝ) ≤ 1)
  have hSquareFloor : l^(-3/20:ℝ) ≤ J :=
    hFloor.trans (div_le_div_of_nonneg_left ht.le hS hSle)
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 5).trans hLarge
  have hl₀ := zero_lt_one.trans_le hl₁
  have hs : 0 < s := (Real.rpow_pos_of_pos hl₀ _).trans_le hLo
  have hw : 1 < w := (by norm_num : (1 : ℝ) < 3).trans_le (Z.window.stage i).1
  have hw₀ := zero_lt_one.trans hw
  have hwStage : w ≤ S₀ := by
    have hsLarge : s ≤ l^5 := hHi.trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num))
    change Z.window.J i ≤ 1 + (W₀.stage (l^5) : ℝ)
    rw [show Z.window.J i = (W₀.stage s : ℝ) from Z.scheduled.index i]
    exact (Nat.cast_le.mpr (W₀.increasing hsLarge)).trans (by linarith)
  have hCentre : responseCoherentSquareCenter (toAmp c (y n)) ≤ J/2 := by
    change responseCoherentSquareCenter (toAmp c (y n)) * S ≤ t / 2 at hStage
    dsimp only [J]
    rw [div_div, le_div_iff₀ (by positivity), ← mul_assoc]
    linarith only [hStage]
  obtain ⟨z, hz, hSupport⟩ := hSquare hSquareFloor hCentre
  obtain ⟨(b : completedHilbert.E), hb, _, _, hCap⟩ := hEnergy
  obtain ⟨P, hP, hWave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r j)) (newtonColourExclusion_isometry c W₀ Ec (r j))
  have hCarrierError : ‖P u-u‖ ≤ l^(-(p+1)) * D n := hCarrier P hP hWave
  have hPhysical : boundedEnergy (base c) (c.mass*s^2) b := by
    apply boundedEnergy_mono _ hCap
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hl₀.le _) (by norm_num)).trans
      (hCeiling.2 hLo)
  have hFactor : A b = P (H b) := (broad_factor Y j i P hWave hPhysical).1
  have hFixed : H z = z := by
    apply completedSectors.ext
    intro m
    filter_upwards [newton_global_smooth_wave c δ a (r j) s w m z, hSupport m]
      with k hWaveZ hk
    change completedSectors.wave m (H z) k = _ at hWaveZ
    rw [hWaveZ]
    by_cases hZero : completedSectors.wave m z k = 0
    · rw [hZero, smul_zero]
    have hCharge (q : ℝ) : (newtonColourCharge c (r j) q).value m k ≤ K * J :=
      (broad_charge_le_square c (r j) q k).trans
        (mul_le_mul_of_nonneg_left (hk hZero).le (sq_nonneg _))
    have hScaled (q : ℝ) {B β : ℝ} (hB : 0 ≤ B) (hBM : B * K ≤ M) (hβ : β ≤ 1/2) :
        B * (newtonColourCharge c (r j) q).value m k * w^β ≤ δ^2/4 := calc
      _ ≤ B * (K * J) * w^β :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCharge q) hB)
          (Real.rpow_nonneg hw₀.le _)
      _ = (B * K) * J * w^β := by ring
      _ ≤ (M * J) * S := by
        have hJ : 0 ≤ J := div_nonneg ht.le hS.le
        apply mul_le_mul (mul_le_mul_of_nonneg_right hBM hJ) _
          (Real.rpow_nonneg hw₀.le _) (mul_nonneg hM.le hJ)
        dsimp only [S]
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow_of_exponent_le hw.le hβ).trans
          (Real.rpow_le_rpow hw₀.le hwStage (by norm_num))
      _ = M * t := by rw [mul_assoc, show J * S = t from div_mul_cancel₀ _ hS.ne']
      _ = _ := hMt
    have hOne : newtonColourCut δ a w ((newtonColourCharge c (r j) (1/s)).value m k)
        ((newtonColourCharge c (r j) (w^32/s)).value m k) = 1 := by
      apply newtonColourCut_one δ a w _ _ hδ ha hw
        (newtonColourCharge_bound c (r j) (by positivity : 0 ≤ 1/s) m k).1
      · rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hw₀.le, ← div_eq_mul_inv]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hw₀ _)).2
        exact (hScaled (1/s) ha.le (le_max_left _ _) (by norm_num)).trans
          (by nlinarith only [sq_nonneg δ])
      · rw [mul_comm]
        simpa only [one_mul] using
          hScaled (w^32/s) (B := 1) zero_le_one
            (by simpa only [one_mul] using le_max_right (a*K) K) (by norm_num)
    rw [hOne, Complex.ofReal_one, one_smul]
  have hH : NewtonColourMask c H := newton_global_smooth_mask c δ a (r j) s w
  have hA : NewtonColourMask c A := Y.masks j i
  have hSmoothError : ‖H u-u‖ ≤ 2 * (l^(-(p+1)) * D n) := calc
    _ ≤ ‖H u-H z‖ + ‖H z-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u-z‖ + ‖u-z‖ := by
      rw [← map_sub H, hFixed, norm_sub_rev z u]
      exact add_le_add (hH.contract (u-z)) le_rfl
    _ ≤ _ := by rw [two_mul]; exact add_le_add hz hz
  have hEnergyError : ‖A u - P (H u)‖ ≤ 2 * (l^(-(p+1)) * D n) := calc
    _ ≤ ‖A u - A b‖ + ‖A b - P (H u)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u-b‖ + ‖u-b‖ := by
      rw [← map_sub A, hFactor, ← map_sub P, ← map_sub H]
      exact add_le_add (hA.contract (u-b))
        (((hP.contract (H (b-u))).trans (hH.contract (b-u))).trans (by rw [norm_sub_rev]))
    _ ≤ _ := by rw [two_mul]; exact add_le_add hb hb
  change ‖A u - u‖ ≤ l^(-p) * D n
  calc
    _ ≤ ‖A u - P (H u)‖ + ‖P (H u) - P u‖ + ‖P u - u‖ := by
      simpa only [dist_eq_norm] using dist_triangle4 (A u) (P (H u)) (P u) u
    _ ≤ 2*(l^(-(p+1))*D n) + 2*(l^(-(p+1))*D n) + l^(-(p+1))*D n := by
      rw [← map_sub P]
      exact add_le_add (add_le_add hEnergyError ((hP.contract (H u-u)).trans hSmoothError))
        hCarrierError
    _ = 5*(l^(-(p+1))*D n) := by ring
    _ ≤ _ := broad_tail_absorb hl₀ hLarge ((norm_nonneg _).trans hInput.2.2)

end QG.Scalar.Dynamics.Radiation
