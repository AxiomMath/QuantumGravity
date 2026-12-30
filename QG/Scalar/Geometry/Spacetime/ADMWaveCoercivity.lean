import QG.Scalar.Fields.Slices.ADMSystemEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform coercivity of the physical ADM wave energy on compact patches. -/

noncomputable section
open Set Matrix
open scoped Matrix

namespace QG.Scalar.Geometry
open ScalarModel Fields

theorem admWaveEnergyPair_smul (h : Mat3) (a b : ℝ) (U Z : ADMFirstOrderState) :
    admWaveEnergyPair h (a • U) (b • Z) = a * b * admWaveEnergyPair h U Z := by
  simp only [admWaveEnergyPair, admSpatialPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem admWaveEnergyPair_continuousOn {X : Type*} [TopologicalSpace X] {K : Set X}
    (h : X → Mat3) (hinv : ∀ i j, ContinuousOn (fun p => (h p)⁻¹ i j) K) :
    ContinuousOn (fun w : X × ADMFirstOrderState => admWaveEnergyPair (h w.1) w.2 w.2)
      (K ×ˢ Set.univ) := by
  have hc (i j : Axis) :
      ContinuousOn (fun w : X × ADMFirstOrderState => (h w.1)⁻¹ i j) (K ×ˢ Set.univ) :=
    (hinv i j).comp continuous_fst.continuousOn fun _ hw => hw.1
  have hv (i : Axis) : Continuous fun w : X × ADMFirstOrderState => w.2.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hb : Continuous fun w : X × ADMFirstOrderState => w.2.1 :=
    continuous_fst.comp continuous_snd
  have hu : Continuous fun w : X × ADMFirstOrderState => w.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  simp only [admWaveEnergyPair, admSpatialPair, dotProduct, mulVec, Finset.mul_sum]
  exact (((hb.mul hb).continuousOn).add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hv i).continuousOn.mul ((hc i j).mul
      (hv j).continuousOn))).add (hu.mul hu).continuousOn

/-- Positive definiteness gives one lower energy bound for every state
throughout a compact patch where the inverse spatial entries are continuous. -/
theorem admWaveEnergy_coercive_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (h : X → Mat3)
    (hh : ∀ p ∈ K, (h p).PosDef)
    (hinv : ∀ i j, ContinuousOn (fun p => (h p)⁻¹ i j) K) :
    ∃ c > 0, ∀ p ∈ K, ∀ U : ADMFirstOrderState,
      c * ‖U‖ ^ 2 ≤ admWaveEnergyPair (h p) U U := by
  by_cases he : K.Nonempty
  · let S := Metric.sphere (0 : ADMFirstOrderState) 1
    have hSn : S.Nonempty := ⟨(1,0,0), by simp [S]⟩
    let e (w : X × ADMFirstOrderState) := admWaveEnergyPair (h w.1) w.2 w.2
    have hc : ContinuousOn e (K ×ˢ S) :=
      (admWaveEnergyPair_continuousOn h hinv).mono fun _ hw => ⟨hw.1, Set.mem_univ _⟩
    obtain ⟨w, hw, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn (he.prod hSn) hc
    have hw₁ : w.1 ∈ K := hw.1
    have hw₂ : ‖w.2‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hw.2
    have hwc : 0 < e w := by
      apply lt_of_le_of_ne (admWaveEnergy_nonneg (hh w.1 hw₁) w.2)
      intro hz
      have hzero := (admWaveEnergy_eq_zero (hh w.1 hw₁)).mp hz.symm
      simp [hzero] at hw₂
    refine ⟨e w, hwc, fun p hp U => ?_⟩
    by_cases hU : U = 0
    · simp [hU, admWaveEnergyPair, admSpatialPair]
    have hn : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
    let u : ADMFirstOrderState := ‖U‖⁻¹ • U
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hn]
    have huS : u ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu
    have hm : e w ≤ e (p,u) := hmin ⟨hp,huS⟩
    have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖U‖)
    have hscaled : ‖U‖ • u = U := by
      change ‖U‖ • (‖U‖⁻¹ • U) = U
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc
      e w * ‖U‖ ^ 2 ≤ e (p,u) * ‖U‖ ^ 2 := hmul
      _ = admWaveEnergyPair (h p) (‖U‖ • u) (‖U‖ • u) := by
        rw [admWaveEnergyPair_smul]
        dsimp [e]
        ring
      _ = _ := by rw [hscaled]
  · exact ⟨1, zero_lt_one, fun p hp => (he ⟨p,hp⟩).elim⟩

theorem admWaveSystemEnergy_coercive_on_compact {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (h : X → Mat3)
    (hh : ∀ p ∈ K, (h p).PosDef)
    (hinv : ∀ i j, ContinuousOn (fun p => (h p)⁻¹ i j) K) :
    ∃ c > 0, ∀ p ∈ K, ∀ U : ι → ADMFirstOrderState,
      c * (∑ i, ‖U i‖ ^ 2) ≤ admWaveSystemEnergy (h p) U := by
  obtain ⟨c, hc, hbound⟩ := admWaveEnergy_coercive_on_compact hK h hh hinv
  exact ⟨c, hc, fun p hp U => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound p hp (U i)⟩

end QG.Scalar.Geometry
