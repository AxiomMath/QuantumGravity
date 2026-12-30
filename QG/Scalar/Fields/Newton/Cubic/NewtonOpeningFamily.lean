import QG.Canonical.Evolution
import QG.Canonical.CarrierLabels
import QG.Geometry.Constraints.Weights
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Compact families of instantaneous openings for the Newton calibration. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Geometry (testDerivatives testDerivatives_apply weightTest weightTest_apply)
open QG.Boson.Labels (sliceComponent)
open QG.Scalar.Geometry (energyData_smul xNorm_add_le xNorm_smul xNorm_nonneg
  xNorm_zero xNorm_eq_of_ae)
open private position_energyData velocity_energyData from QG.Canonical.EnergyLabels

variable {c : Constants} {x : Realized c}

private theorem openingSliceBound (z a : Slice) (m d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ u : ℝ, |u| ≤ R → ∀ (w : Fin m → Axis) i r,
      |spatialDerivative (sliceComponent i (z + u • a)) (List.ofFn w) r| *
        bracket r ^ d ≤ B := by
  classical
  let F (j : (Fin m → Axis) × Component) :=
    weightTest (d : ℝ) ∘L testDerivatives (List.ofFn j.1) ∘L sliceComponent j.2
  let p := SchwartzMap.seminorm ℝ (E := Space3) (F := ℝ) 0 0
  let b (j : (Fin m → Axis) × Component) := p (F j z) + R * p (F j a)
  have hb (j : (Fin m → Axis) × Component) : 0 ≤ b j :=
    add_nonneg (apply_nonneg p _) (mul_nonneg hR (apply_nonneg p _))
  refine ⟨∑ j, b j, Finset.sum_nonneg (fun j _ => hb j), fun u hu w i r => ?_⟩
  let j := (w,i)
  have h := SchwartzMap.norm_le_seminorm ℝ (F j (z + u • a)) r
  have hpoint : F j (z + u • a) r =
      bracket r ^ d * spatialDerivative (sliceComponent i (z + u • a)) (List.ofFn w) r := by
    change weightTest (d : ℝ) (testDerivatives (List.ofFn w) (sliceComponent i (z + u • a))) r = _
    rw [weightTest_apply, testDerivatives_apply, Real.rpow_natCast]
    rfl
  have hbracket : 0 ≤ bracket r ^ d := pow_nonneg (Real.sqrt_nonneg _) _
  rw [hpoint, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbracket, mul_comm] at h
  refine h.trans ((show p (F j (z + u • a)) ≤ b j from ?_).trans
    (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)))
  rw [map_add, map_smul]
  refine (map_add_le_add p _ _).trans (add_le_add_right ?_ _)
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hu (apply_nonneg p _)

private theorem openingEnergyDataAffine (z a : Label) (u : ℝ) :
    energyData c (z + u • a) = energyData c z + u • energyData c a := by
  calc
    energyData c (z + u • a) = energyData c z + energyData c (u • a) := by
      funext k
      simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]
    _ = _ := by rw [energyData_smul]

private theorem openingDataBound (z a : Label) (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ u : ℝ, |u| ≤ R → uniformData m B (energyData c (z + u • a)) := by
  obtain ⟨P,hP,hPos⟩ := openingSliceBound z.1 a.1 m (m + 1) hR
  obtain ⟨V,_,hVel⟩ := openingSliceBound z.2 a.2 m (m + 2) hR
  let N := xNorm m (energyData c z) + R * xNorm m (energyData c a)
  refine ⟨max N (max P V), hP.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun u hu => ⟨?_, fun l i r => ?_⟩⟩
  · have hz := Canonical.CarrierLabels.smoothLabels c z m
    have ha := Canonical.CarrierLabels.smoothLabels c a m
    rw [openingEnergyDataAffine]
    refine (xNorm_add_le hz (QG.Scalar.Geometry.x_smul u ha)).trans ?_
    rw [xNorm_smul u ha]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hu (xNorm_nonneg _ _)) _).trans
      (le_max_left _ _)
  · rw [position_energyData, velocity_energyData]
    exact ⟨(hPos u hu l i r).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hVel u hu l i r).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- A compact affine family of zero-wait openings is a good history family
once its restart energies fit a common strict size margin. All marked slices
use the zero-time initial equality for the actual canonical flow. -/
theorem newton_opening_goodFamily (e : Canonical.Background x) (z a : Label) (K : Set ℝ)
    (hK : IsCompact K) (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) e.small)
    (hsize : ∀ u ∈ K, xNorm 6 (energyData c (z + u • a)) ≤ δ) :
    Canonical.GoodFamily e ((fun u => [(z + u • a,(0:ℝ))]) '' K) := by
  left
  refine ⟨?_, ?_, ?_⟩
  · let F : ℝ → Fin 1 → Label × ℝ := fun u _ => (z + u • a,0)
    have hF : Continuous F := by
      apply continuous_pi
      intro i
      exact (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
    refine ⟨1, F '' K, hK.image hF, ?_⟩
    rw [Set.image_image]
    rfl
  · let η := min (e.small - δ) e.time
    have hη : 0 < η := lt_min (sub_pos.mpr hδ.2) e.positive.2.2.1
    refine ⟨η, hη, ?_⟩
    rintro _ ⟨u,hu,rfl⟩ i
    have hre : Canonical.restart e [(z + u • a,(0:ℝ))] i = energyData c (z + u • a) := by
      simp [Canonical.restart, Canonical.follow]
    rw [hre]
    refine ⟨Canonical.CarrierLabels.smoothLabels c _, δ, hδ.1, hsize u hu, ?_, ?_⟩
    · have := min_le_left (e.small - δ) e.time
      dsimp only [η]
      linarith
    · simp [η]
  · intro m
    obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
    obtain ⟨B,hB,hData⟩ := openingDataBound (c := c) z a m (le_max_left 0 R)
    refine ⟨B, ?_⟩
    rintro _ ⟨u,hu,rfl⟩ h hh
    have hBound := hData u ((hR (mem_image_of_mem _ hu)).trans (le_max_right 0 R))
    rcases hh with rfl | ⟨i,hi,s,_,rfl⟩
    · have hp (j : Component) : position (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, position_energyData]
        simp
      have hv (j : Component) : velocity (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, velocity_energyData]
        simp
      simpa [Canonical.follow, uniformData, hp, hv, QG.Geometry.spatialDerivative_zero] using hB
    · have hi₀ : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      have hflow : Canonical.follow e (prefixAt [(z + u • a,(0:ℝ))] 0 s) =
          e.flow (energyData c (z + u • a)) 0 := by
        simp [prefixAt, Canonical.follow]
      have he := ((e.evolution _ δ (Canonical.CarrierLabels.smoothLabels c _)
        (hsize u hu) ⟨hδ.1,hδ.2.le⟩).1).1
      rw [hflow]
      obtain ⟨hp,hv⟩ := Canonical.RegularSlices.fields_congr he
      simpa only [uniformData, xNorm_eq_of_ae m he, hp, hv] using hBound

/-- Pointwise strict order-six bounds on a compact opening family give one
positive restart size strictly below the allowed size. -/
theorem newton_opening_strict_family (e : Canonical.Background x) (z a : Label) (K : Set ℝ)
    (hK : IsCompact K) (hsize : ∀ u ∈ K, xNorm 6 (energyData c (z + u • a)) < e.small) :
    Canonical.GoodFamily e ((fun u => [(z + u • a,(0:ℝ))]) '' K) := by
  let F (u : ℝ) := xNorm 6 (energyData c (z + u • a))
  let y := xWeight 6 (energyData c z)
  let v := xWeight 6 (energyData c a)
  have hy : Amplitude y := Canonical.CarrierLabels.smoothLabels c z 6
  have hv : Amplitude v := Canonical.CarrierLabels.smoothLabels c a 6
  have hWeighted (u : ℝ) : xWeight 6 (energyData c (z + u • a)) = y + u • v := by
    rw [openingEnergyDataAffine]
    funext k
    simp only [xWeight, weightedAmp, y, v, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm (bracket k ^ (6 : ℕ)) u]
  have hNorm (u : ℝ) : F u = ‖ampLp y + ampLp (u • v)‖ := by
    unfold F xNorm
    rw [hWeighted, ← ampLp_norm (amplitude_add hy (line_valid hv u)),
      ampLp_add hy (line_valid hv u)]
  have hCont : Continuous F := by
    rw [funext hNorm]
    exact (continuous_const.add (line_continuous hv)).norm
  have hSmall : 0 < e.small := e.positive.2.1
  by_cases hNonempty : K.Nonempty
  · obtain ⟨u, hu, hMax⟩ := hK.exists_isMaxOn hNonempty hCont.continuousOn
    let δ := (F u + e.small) / 2
    have hu₀ : 0 ≤ F u := xNorm_nonneg _ _
    have hu₁ : F u < e.small := hsize u hu
    have hδ : δ ∈ Ioo (0 : ℝ) e.small := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    apply newton_opening_goodFamily e z a K hK δ hδ
    intro v hv
    exact (hMax hv).trans (by dsimp [δ]; linarith)
  · apply newton_opening_goodFamily e z a K hK (e.small / 2)
      ⟨half_pos hSmall, half_lt_self hSmall⟩
    intro u hu
    exact (hNonempty ⟨u, hu⟩).elim

end QG.Scalar.Fields
