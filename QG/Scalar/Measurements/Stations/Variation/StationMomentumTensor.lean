import QG.Scalar.Measurements.Stations.Variation.StationMomentumFree
import QG.Scalar.Measurements.Stations.Variation.StationMomentumTest
import QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-! Assemble the component estimates in the compact tensor test norm. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Scalar.Geometry
open scoped ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def stationMomentumTensorEnergy (f : Function3) (x : Space3) : ℝ :=
  (f x)^2 + ∑ k : Axis, (partialD f k x)^2

private theorem stationMomentumTensor_energy_integrable {f : Function3}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (stationMomentumTensorEnergy f) :=
  (hf.continuous.memLp_of_hasCompactSupport hs : MemLp f 2 volume).integrable_sq.add
    (integrable_finsetSum _ fun k _ => (compact_partialD_memLp hf hs 2 k).integrable_sq)

private theorem stationMomentumTensor_pair {P f : Function3} {A : ℝ} (hA : 0 ≤ A)
    (hP : MemLp P 2 volume) (hPA : lpNorm P 2 volume ≤ A)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun x => P x * f x) ∧
      |∫ x : Space3, P x * f x| ≤ A * Real.sqrt (∫ x : Space3, stationMomentumTensorEnergy f x) := by
  have hF : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hPair := spatial_holder_pair hP hF
  refine ⟨hPair.1, hPair.2.trans (mul_le_mul hPA ?_ lpNorm_nonneg hA)⟩
  calc
    lpNorm f 2 volume = Real.sqrt (∫ x : Space3, (f x)^2) :=
      (Real.sqrt_sq (show 0 ≤ lpNorm f 2 volume from lpNorm_nonneg)).symm.trans
        (congrArg Real.sqrt (lpNorm_two_sq hF.aestronglyMeasurable))
    _ ≤ _ := Real.sqrt_le_sqrt
      (integral_mono hF.integrable_sq (stationMomentumTensor_energy_integrable hf hs)
        (fun x => le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg (partialD f k x))))

private theorem stationMomentumTensor_sum (P : Metric3) {A : ℝ} (hA : 0 ≤ A)
    (hPair : ∀ i j : Axis, ∀ f : Function3, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun x => P x i j * f x) ∧
        |∫ x : Space3, P x i j * f x| ≤ A * Real.sqrt (∫ x : Space3, stationMomentumTensorEnergy f x)) :
    StationMomentumDual P (9*A) := by
  intro T hT
  let E (i j : Axis) := stationMomentumTensorEnergy (T i j)
  let N := Real.sqrt (∫ x : Space3, ∑ i : Axis, ∑ j : Axis, E i j x)
  have hInt (i j : Axis) : Integrable (E i j) :=
    stationMomentumTensor_energy_integrable (hT i j).1 (hT i j).2
  have hE (i j : Axis) (x : Space3) : 0 ≤ E i j x :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hDom (i j : Axis) : Real.sqrt (∫ x : Space3, E i j x) ≤ N := by
    apply Real.sqrt_le_sqrt
    apply integral_mono (hInt i j)
      (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hInt p q)
    intro x
    exact (Finset.single_le_sum (fun q _ => hE i q x) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => hE p q x) (Finset.mem_univ i))
  have hSlot (i j : Axis) := hPair i j (T i j) (hT i j).1 (hT i j).2
  have hSplit : (∫ x : Space3, ∑ i : Axis, ∑ j : Axis, P x i j * T i j x) =
      ∑ i : Axis, ∑ j : Axis, ∫ x : Space3, P x i j * T i j x := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hSlot i j).1)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => (hSlot i j).1)
  change |∫ x : Space3, ∑ i : Axis, ∑ j : Axis, P x i j * T i j x| ≤ (9*A) * N
  rw [hSplit]
  calc
    _ ≤ ∑ i : Axis, |∑ j : Axis, ∫ x : Space3, P x i j * T i j x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Axis, ∑ j : Axis, |∫ x : Space3, P x i j * T i j x| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Axis, ∑ _ : Axis, A * N :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (hSlot i j).2.trans (mul_le_mul_of_nonneg_left (hDom i j) hA)
    _ = _ := by
      simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

theorem stationMomentum_tensor {A : ℝ} (hA : 0 ≤ A) (P : Metric3)
    (hP : ∀ i j, MemLp (fun x => P x i j) 2 volume ∧ lpNorm (fun x => P x i j) 2 volume ≤ A) :
    StationMomentumDual P (9*A) :=
  stationMomentumTensor_sum P hA fun i j _ hf hs =>
    stationMomentumTensor_pair hA (hP i j).1 (hP i j).2 hf hs

theorem stationMomentum_tensor_free (c : Constants) :
    ∃ C > (0:ℝ), ∀ (w : Label) {A : ℝ}, 0 ≤ A → ∀ P : Metric3,
      (∀ i j, MemLp (fun x => P x i j) 2 volume ∧ lpNorm (fun x => P x i j) 2 volume ≤ A) →
      StationMomentumDual
        (fun x i j => velocity (energyData c w) (tt i j) x / c.kappa + P x i j)
        (C * normAmp (amplitude c.hbar w) + 9*A) := by
  obtain ⟨L, hL, hFree⟩ := stationMomentum_free c
  have hκ := QG.Geometry.kappa_pos c
  refine ⟨9 * (L / c.kappa), by positivity, ?_⟩
  intro w A hA P hP
  let B := (L / c.kappa) * normAmp (amplitude c.hbar w)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hL.le hκ.le) (Real.sqrt_nonneg _)
  rw [show 9 * (L / c.kappa) * normAmp (amplitude c.hbar w) + 9*A = 9 * (B + A) by
    dsimp [B]; ring]
  apply stationMomentumTensor_sum _ (add_nonneg hB hA)
  intro i j f hf hs
  let v := velocity (energyData c w) (tt i j)
  have hVc : Continuous v :=
    (QG.Canonical.Energy.velocity_smooth (QG.Canonical.CarrierLabels.smoothLabels c w) _).continuous
  have hV : Integrable (fun x => v x * f x) :=
    (hVc.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  obtain ⟨hI, hPBound⟩ := stationMomentumTensor_pair hA (hP i j).1 (hP i j).2 hf hs
  let S := Real.sqrt (∫ x : Space3, stationMomentumTensorEnergy f x)
  have hSplit (x : Space3) : (v x / c.kappa + P x i j) * f x =
      (v x * f x) / c.kappa + P x i j * f x := by ring
  refine ⟨((hV.div_const c.kappa).add hI).congr (.of_forall fun x => (hSplit x).symm), ?_⟩
  change |∫ x : Space3, (v x / c.kappa + P x i j) * f x| ≤ (B + A) * S
  simp only [hSplit, integral_add (hV.div_const c.kappa) hI, integral_div]
  calc
    _ ≤ |(∫ x : Space3, v x * f x) / c.kappa| + |∫ x : Space3, P x i j * f x| :=
      abs_add_le _ _
    _ ≤ B * S + A * S := by
      refine add_le_add ?_ hPBound
      rw [abs_div, abs_of_pos hκ]
      calc
        _ ≤ (L * normAmp (amplitude c.hbar w) * S) / c.kappa :=
          div_le_div_of_nonneg_right (hFree w (tt i j) f hf hs) hκ.le
        _ = _ := by dsimp [B]; ring
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
