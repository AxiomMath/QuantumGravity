import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxIntegral

/-! A subtraction identity from all smooth tests on an open rectangle. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBoxSub {l d : ℝ} (hl : 0 < l) (hd : 0 < d)
    {X Y Z : ℝ × ℝ → ℝ}
    (hX : ContinuousOn X (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
    (hY : ContinuousOn Y (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
    (hZ : ContinuousOn Z (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
    (test : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Ioo (0:ℝ) l ×ˢ Ioo (0:ℝ) d → (∀ p, |f p| ≤ 1) →
      (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, Z (t,r) * f (t,r)) =
      (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, X (t,r) * f (t,r)) -
      (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, Y (t,r) * f (t,r))) :
    ∀ t ∈ Ioo (0:ℝ) l, ∀ r ∈ Ioo (0:ℝ) d, Z (t,r) = X (t,r) - Y (t,r) := by
  let U := Ioo (0:ℝ) l ×ˢ Ioo (0:ℝ) d
  let C := Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d
  have hUC : U ⊆ C := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hInt {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G C) : IntegrableOn G U :=
    (hG.integrableOn_compact hC).mono_set hUC
  have hFubini {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G C) :
      (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, G (t,r)) = ∫ p in U, G p := by
    have hIG := hInt hG
    rw [Measure.volume_eq_prod ℝ ℝ] at hIG ⊢
    simp_rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hd.le,
      integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_prod G hIG).symm
  let W (p : ℝ × ℝ) : ℝ := X p - Y p - Z p
  have hW : ContinuousOn W C := (hX.sub hY).sub hZ
  have hBound : (∫ r in (0:ℝ)..d, ∫ t in (0:ℝ)..l, |W (t,r)|) ≤ 0 := by
    apply stationWaveBoxIntegral hl hd hW
    intro f hf hs hb
    have hfc : ContinuousOn f C := hf.continuous.continuousOn
    have hXf : ContinuousOn (fun p => X p * f p) C := hX.mul hfc
    have hYf : ContinuousOn (fun p => Y p * f p) C := hY.mul hfc
    have hZf : ContinuousOn (fun p => Z p * f p) C := hZ.mul hfc
    have hWf : ContinuousOn (fun p => W p * f p) C := hW.mul hfc
    have hTest := test f hf hs hb
    rw [hFubini hZf, hFubini hXf, hFubini hYf] at hTest
    rw [hFubini hWf]
    change (∫ p in U, (X p - Y p - Z p) * f p) ≤ 0
    simp only [sub_mul]
    have hXYi : IntegrableOn (fun p => X p * f p - Y p * f p) U :=
      (hInt hXf).sub (hInt hYf)
    rw [integral_sub hXYi (hInt hZf),
      integral_sub (hInt hXf) (hInt hYf)]
    simp only [hTest, sub_self, le_refl]
  have hAbs : ContinuousOn (fun p => |W p|) C := hW.abs
  have hSwap : IntegrableOn (Function.uncurry (fun t r => |W (t,r)|))
      (uIoc 0 l ×ˢ uIoc 0 d) := by
    rw [uIoc_of_le hl.le, uIoc_of_le hd.le]
    exact (hAbs.integrableOn_compact hC).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← intervalIntegral_intervalIntegral_swap hSwap, hFubini hAbs] at hBound
  have hZero : (∫ p in U, |W p|) = 0 :=
    le_antisymm hBound (integral_nonneg fun p => abs_nonneg (W p))
  have hAE : (fun p => |W p|) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg (W p)) (hInt hAbs)).mp hZero
  have hPoint : EqOn (fun p => |W p|) 0 U :=
    Measure.eqOn_open_of_ae_eq hAE (isOpen_Ioo.prod isOpen_Ioo) (hAbs.mono hUC) continuousOn_const
  intro t ht r hr
  have hp : |W (t,r)| = 0 := hPoint ⟨ht,hr⟩
  exact (sub_eq_zero.mp (abs_eq_zero.mp hp)).symm

end QG.Scalar.Measurements.Stations
