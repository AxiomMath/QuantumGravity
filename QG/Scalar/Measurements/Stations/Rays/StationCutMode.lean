import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical
import QG.Scalar.Measurements.Stations.Rays.StationCapOrders

/-! The normalized real radial cut in four L² coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false

abbrev StationCutL2 (b : ℝ) := Lp ℝ 2 (volume.restrict (Ioo (0:ℝ) b))
abbrev StationCutMode (b : ℝ) := PiLp 2 (fun _ : Fin 4 => StationCutL2 b)
def StationCutRegular (b : ℝ) (f p : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 f x) ∧ f 0 = 0 ∧ ContinuousOn p (Icc 0 b)

private def stationCutCoordinate (b : ℝ) (n : ℕ) (f p : ℝ → ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun x => f x / b, p, deriv f, fun x => Real.sqrt ((n:ℝ)*(n+1)) * (f x / x)]

private def stationCutToLp (b : ℝ) (f : ℝ → ℝ) : StationCutL2 b := by
  classical
  exact if h : MemLp f 2 (volume.restrict (Ioo (0:ℝ) b)) then h.toLp f else 0

def stationCutMode (b : ℝ) (n : ℕ) (f p : ℝ → ℝ) : StationCutMode b :=
  WithLp.toLp 2 fun i => stationCutToLp b (stationCutCoordinate b n f p i)

def StationCutMode.form {b : ℝ} (Y T : StationCutMode b) : ℝ :=
  b * (⟪T 0,Y 1⟫_ℝ - ⟪T 1,Y 0⟫_ℝ)

private theorem stationCut_memLp_of_continuousOn {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) : MemLp f 2 (volume.restrict (Ioo (0:ℝ) b)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1
      ((hf.pow 2).intervalIntegrable_of_Icc hb.le))

private theorem stationCutCoordinate_memLp {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular b f p) (i : Fin 4) :
    MemLp (stationCutCoordinate b n f p i) 2 (volume.restrict (Ioo (0:ℝ) b)) := by
  have hf : ContinuousOn f (Icc 0 b) := fun x hx => (h.1 x hx).continuousAt.continuousWithinAt
  obtain ⟨hD, hQ, _⟩ := stationCap_hardy hb h.1 h.2.1
  fin_cases i
  · exact stationCut_memLp_of_continuousOn hb (hf.div_const b)
  · exact stationCut_memLp_of_continuousOn hb h.2.2
  · exact (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 hD)
  · have hQuot : ContinuousOn (fun x => f x / x) (Ioo 0 b) :=
      (hf.mono Ioo_subset_Icc_self).div continuousOn_id (fun _ hx => hx.1.ne')
    have hMem := (memLp_two_iff_integrable_sq
      (hQuot.aestronglyMeasurable measurableSet_Ioo)).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 hQ)
    exact hMem.const_mul (Real.sqrt ((n:ℝ)*(n+1)))

private theorem stationCutCoordinate_ae {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular b f p) (i : Fin 4) :
    ⇑(stationCutMode b n f p i) =ᵐ[volume.restrict (Ioo (0:ℝ) b)] stationCutCoordinate b n f p i := by
  have hMem := stationCutCoordinate_memLp hb n h i
  simpa only [stationCutMode, PiLp.toLp_apply, stationCutToLp, dite_eq_left hMem] using hMem.coeFn_toLp

/-- The four L² coordinates have the indicated representatives on the open cut. -/
theorem stationCutMode_ae {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular b f p) :
    (⇑(stationCutMode b n f p 0) =ᵐ[volume.restrict (Ioo (0:ℝ) b)] fun x => f x / b) ∧
    (⇑(stationCutMode b n f p 1) =ᵐ[volume.restrict (Ioo (0:ℝ) b)] p) ∧
    (⇑(stationCutMode b n f p 2) =ᵐ[volume.restrict (Ioo (0:ℝ) b)] deriv f) ∧
    (⇑(stationCutMode b n f p 3) =ᵐ[volume.restrict (Ioo (0:ℝ) b)]
      fun x => Real.sqrt ((n:ℝ)*(n+1)) * (f x / x)) :=
  ⟨stationCutCoordinate_ae hb n h 0, stationCutCoordinate_ae hb n h 1,
    stationCutCoordinate_ae hb n h 2, stationCutCoordinate_ae hb n h 3⟩

private theorem stationCut_inner {b : ℝ} {u v : StationCutL2 b} {f g : ℝ → ℝ}
    (hu : ⇑u =ᵐ[volume.restrict (Ioo (0:ℝ) b)] f)
    (hv : ⇑v =ᵐ[volume.restrict (Ioo (0:ℝ) b)] g) :
    ⟪u,v⟫_ℝ = ∫ x in Ioo (0:ℝ) b, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy, RCLike.inner_apply', conj_trivial]

theorem stationCutMode_bound {b : ℝ} (hb : 0 < b) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular b f p) :
    stationCapData b n f p ≤ ‖stationCutMode b n f p‖^2 ∧
    ‖stationCutMode b n f p‖^2 ≤ 5 * stationCapData b n f p := by
  let c := stationCutCoordinate b n f p
  let E (i : Fin 4) := ∫ x in (0:ℝ)..b, (c i x)^2
  have hInt (i : Fin 4) : IntervalIntegrable (fun x => (c i x)^2) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2
      (stationCutCoordinate_memLp hb n h i).integrable_sq
  have hPos (i : Fin 4) : 0 ≤ E i :=
    intervalIntegral.integral_nonneg_of_forall hb.le fun _ => sq_nonneg _
  have hNorm : ‖stationCutMode b n f p‖^2 = E 0 + E 1 + E 2 + E 3 := by
    have hRead (i : Fin 4) : ‖stationCutMode b n f p i‖^2 = E i := by
      rw [← real_inner_self_eq_norm_sq, stationCut_inner (stationCutCoordinate_ae hb n h i)
        (stationCutCoordinate_ae hb n h i)]
      simp only [E, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo, pow_two, c]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [hRead, Fin.sum_univ_four, add_assoc]
  have hData : stationCapData b n f p = E 1 + (E 2 + E 3) := by
    have hDensity : (fun x => (p x)^2 + Area.Cone.degreeDensity n f x) =
        fun x => (c 1 x)^2 + ((c 2 x)^2 + (c 3 x)^2) := by
      funext x
      change (p x)^2 + ((deriv f x)^2 + (n:ℝ)*(n+1)*(f x / x)^2) =
        (p x)^2 + ((deriv f x)^2 + (Real.sqrt ((n:ℝ)*(n+1)) * (f x / x))^2)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp only [stationCapData, hDensity, E, intervalIntegral.integral_add (hInt 1)
      ((hInt 2).add (hInt 3)), intervalIntegral.integral_add (hInt 2) (hInt 3)]
  obtain ⟨_, hQ, hHardy⟩ := stationCap_hardy hb h.1 h.2.1
  have hExtra : E 0 ≤ ∫ x in (0:ℝ)..b, (f x/x)^2 := by
    simp only [E, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    apply integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 (hInt 0))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 hQ)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change (f x / b)^2 ≤ (f x / x)^2
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hx.1 2)
      (pow_le_pow_left₀ hx.1.le hx.2.le 2)
  have hExtraBound : E 0 ≤ 4 * E 2 := hExtra.trans hHardy
  constructor <;> linarith only [hNorm, hData, hExtraBound, hPos 0, hPos 1, hPos 3]

theorem stationCutMode_form {b : ℝ} (hb : 0 < b) (n : ℕ) {f p g q : ℝ → ℝ}
    (h : StationCutRegular b f p) (k : StationCutRegular b g q) :
    (stationCutMode b n f p).form (stationCutMode b n g q) =
      ∫ x in (0:ℝ)..b, g x * p x - q x * f x := by
  obtain ⟨hf, hp, _, _⟩ := stationCutMode_ae hb n h
  obtain ⟨hg, hq, _, _⟩ := stationCutMode_ae hb n k
  have hfg : ContinuousOn f (Icc 0 b) ∧ ContinuousOn g (Icc 0 b) :=
    ⟨fun x hx => (h.1 x hx).continuousAt.continuousWithinAt,
      fun x hx => (k.1 x hx).continuousAt.continuousWithinAt⟩
  have h₁ : IntegrableOn (fun x => g x / b * p x) (Ioo (0:ℝ) b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1
      (((hfg.2.div_const b).mul h.2.2).intervalIntegrable_of_Icc hb.le)
  have h₂ : IntegrableOn (fun x => q x * (f x / b)) (Ioo (0:ℝ) b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1
      ((k.2.2.mul (hfg.1.div_const b)).intervalIntegrable_of_Icc hb.le)
  rw [StationCutMode.form, stationCut_inner hg hp, stationCut_inner hq hf, ← integral_sub h₁ h₂,
    ← integral_const_mul, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by field_simp [hb.ne']

end QG.Scalar.Measurements.Stations
