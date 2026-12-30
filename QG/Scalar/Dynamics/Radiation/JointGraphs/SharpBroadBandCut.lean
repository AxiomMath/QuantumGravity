import QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Integration.Operations.DyadicClockMesh
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! The near-band count cut on bounded-energy columns and the corresponding residual estimate. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private hit_contraction from QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual
open private stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The physical energy cap bounds the occupation of the selected near band. -/
theorem broad_band_energy_cut (c : Constants) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop,
      let n := ⌊(r j)^5⌋₊ - 1
      let B := ((relativeEntry_countBandNumber (nearBand c j) (nearBand_measurable c j)).spectral
        completedSectors).P (Iic (n:ℝ))
      16 ≤ n ∧ n+1 ≤ ⌊(r j)^5⌋₊ ∧ ∀ v, boundedEnergy (base c) (K*r j) v → B v = v := by
  classical
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [radialDyad_tendsto.eventually_ge_atTop (3:ℝ),
    radialDyad_tendsto.eventually_ge_atTop (2*K/c.mass)] with j hThree hLarge
  let l := r j
  let V := nearBand c j
  let hV : MeasurableSet V := nearBand_measurable c j
  let A := relativeEntry_countBandNumber V hV
  let n := ⌊l^5⌋₊ - 1
  let B := (A.spectral completedSectors).P (Iic (n:ℝ))
  let e := c.mass*(l^3)⁻¹
  have hl : 0 < l := (div_pos (mul_pos zero_lt_two hK) hm).trans_le hLarge
  have he : 0 < e := mul_pos hm (inv_pos.mpr (pow_pos hl _))
  have hMin (k : Space3) (hk : k ∈ V) : e ≤ c.hbar*‖k‖ := by
    have hk' : (l^3)⁻¹ ≤ frequency c k := hk.1
    rw [← mass_mul_frequency]
    exact mul_le_mul_of_nonneg_left hk' hm.le
  have hFive : (17:ℝ) ≤ l^5 :=
    (by norm_num : (17:ℝ) ≤ 3^5).trans (pow_le_pow_left₀ (by norm_num) hThree _)
  have hFloor : 17 ≤ ⌊l^5⌋₊ := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hFive)
  have hPrice : K*l ≤ e*(l^5/2) := calc
    _ = (2*K)*l/2 := by ring
    _ ≤ (l*c.mass)*l/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hLarge) hl.le) (by norm_num)
    _ = _ := by
      dsimp only [e]
      field_simp [hl.ne']
  change 16 ≤ n ∧ n+1 ≤ ⌊l^5⌋₊ ∧ ∀ v, boundedEnergy (base c) (K*l) v → B v = v
  refine ⟨by dsimp only [n]; omega, by dsimp only [n]; omega, ?_⟩
  intro v hv
  apply completedSectors.ext
  intro m
  filter_upwards [A.spectral_event completedSectors (Iic (n:ℝ)) measurableSet_Iic m v,
    (boundedEnergy_iff (x := base c) (K*l) v).mp hv m] with k hWave hEnergy
  rw [hWave]
  by_cases hz : completedSectors.wave m v k = 0
  · simp only [hz, ite_self]
  have hCap : (freeTotal c.hbar k).1 ≤ K*l := le_of_not_gt (fun h => hz (hEnergy h))
  have hCount : A.value m k ≤ l^5/2 :=
    (mul_le_mul_iff_right₀ he).mp
      ((relativeEntry_countBand_energy c.quantum.le hV hMin k).trans (hCap.trans hPrice))
  let q := (Finset.univ.filter fun i : Fin m => k i ∈ V).card
  have hValue : A.value m k = (q:ℝ) := by
    simp only [A, q, relativeEntry_countBandNumber, Finset.sum_boole]
  have hq : q+1 ≤ ⌊l^5⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one, ← hValue]
    linarith only [hCount, hFive]
  refine ite_eq_left ?_
  rw [mem_Iic, hValue]
  exact Nat.cast_le.mpr (by dsimp only [n]; omega)

/-- A projection cut loses at most six times the relative input tolerance times the input bound
when replaced by its selected component, also after any contraction. -/
theorem broad_hit_residual {c : Constants} (G : Bool → NewtonLocalGroup c)
    (i : Bool) (t : ℝ) (Q P R : Op completedHilbert) (u : completedHilbert.E)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hQ : IsStarProjection Q) (hP : IsStarProjection P)
    (hR : IsStarProjection R) (_hD : 0 ≤ D) (hu : ‖u‖ ≤ D) (hInput : ‖u - P u‖ ≤ δ*D) :
    let y := (G i).flow t (if i then (G false).flow (-1/c.hbar) u else u)
    let A := newtonHitPath G i P t
    ‖y - Q y‖ ≤ 3*δ*D →
    ‖(1-R) * (Q * A * Q)‖ ≤ 2*δ →
    ‖(1-R) (Q y)‖ ≤ 6*δ*D ∧ ‖y‖ ≤ D ∧
      ∀ X : Op completedHilbert, ‖X‖ ≤ 1 →
        ‖X (Q y) - X ((R * Q) y)‖ ≤ 6*δ*D := by
  intro y A hTail hNear
  let U := (G false).flow (if i then -1/c.hbar else 0)
  let W := (G i).flow t
  have hy : y = W (U u) := by
    cases i
    · change (G false).flow t u = (G false).flow t ((G false).flow 0 u)
      rw [stone_zero (G false).stone]
    · rfl
  have hAy : A y = W (U (P u)) := by
    change W (U (P (U.symm (W.symm y)))) = _
    rw [hy, W.symm_apply_apply, U.symm_apply_apply]
  have hNorm : ‖y‖ ≤ D := by
    rw [hy, W.norm_map, U.norm_map]
    exact hu
  have hDefect : ‖y - A y‖ ≤ δ*D := by
    rw [hAy, hy, ← W.map_sub, ← U.map_sub, W.norm_map, U.norm_map]
    exact hInput
  have hA (v : completedHilbert.E) : ‖A v‖ ≤ ‖v‖ := by
    change ‖W (U (P (U.symm (W.symm v))))‖ ≤ ‖v‖
    rw [W.norm_map, U.norm_map]
    exact (hit_contraction hP.norm_le _).trans_eq (by rw [U.symm.norm_map, W.symm.norm_map])
  have hTail' : ‖y - A (Q y)‖ ≤ 4*δ*D := by
    rw [show y - A (Q y) = (y - A y) + A (y - Q y) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans ((add_le_add hDefect ((hA _).trans hTail)).trans_eq (by ring))
  let T : Op completedHilbert := (1-R) * (Q * A * Q)
  let F : Op completedHilbert := (1-R) * Q
  have hT : ‖T y‖ ≤ 2*δ*D :=
    (T.le_of_opNorm_le hNear y).trans (mul_le_mul_of_nonneg_left hNorm (mul_nonneg zero_le_two hδ))
  have hF : ‖F (y - A (Q y))‖ ≤ 4*δ*D := by
    change ‖(1-R) (Q (y - A (Q y)))‖ ≤ _
    exact (hit_contraction hR.one_sub.norm_le _).trans
      ((hit_contraction hQ.norm_le _).trans hTail')
  have hSplit : (1-R) (Q y) = T y + F (y - A (Q y)) := by
    change F y = F (A (Q y)) + F (y - A (Q y))
    rw [map_sub]
    abel
  have hResidual : ‖(1-R) (Q y)‖ ≤ 6*δ*D := by
    rw [hSplit]
    exact (norm_add_le _ _).trans ((add_le_add hT hF).trans_eq (by ring))
  refine ⟨hResidual, hNorm, fun X hX => ?_⟩
  change ‖X (Q y) - X (R (Q y))‖ ≤ _
  rw [← map_sub]
  exact (hit_contraction hX ((1-R) (Q y))).trans hResidual

end QG.Scalar.Dynamics.Radiation
