import QG.Scalar.Integration.ClockLines.RegisteredLineWindow

/-! Insert the normalized hard window on the physical registered line. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Canonical.ReleasedColumn

set_option autoImplicit false
set_option maxHeartbeats 400000

local instance (H : Hilbert) : MeasurableSpace H.E := borel _
local instance (H : Hilbert) : BorelSpace H.E := ⟨rfl⟩

private def insertLine : ReleaseIndex × ℝ ≃ᵐ JointIndex :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl Front.Fine).prodCongr MeasurableEquiv.prodComm)

variable (H : Hilbert) (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "μin" => (μ.prod (volume : Measure (ℝ × Space3)))
local notation "μout" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem insertLine_preserving : MeasurePreserving insertLine ((μin).prod volume) μout :=
  ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc μ (volume : Measure (ℝ × Space3)) (volume : Measure ℝ))

private theorem dropLine_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun p : JointIndex => (p.1, p.2.2)) μout μin :=
  Measure.quasiMeasurePreserving_fst.comp
    ((insertLine_preserving μ).symm insertLine).quasiMeasurePreserving

variable (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)

private def lineDilationFn (v : Lp H.E 2 μin) (p : JointIndex) : H.E :=
  lineWindow g b p.1 p.2.1 p.2.2.1 • v (p.1, p.2.2)

omit [IsFiniteMeasure μ] in
private theorem lineDilationFn_stronglyMeasurable (v : Lp H.E 2 μin) :
    StronglyMeasurable (lineDilationFn H μ g b v) :=
  (lineWindow_measurable g b).stronglyMeasurable.smul
    ((Lp.stronglyMeasurable v).comp_measurable (measurable_fst.prodMk measurable_snd.snd))

include hg in
private theorem lineDilationFn_square (v : Lp H.E 2 μin) :
    (∫⁻ p, ‖lineDilationFn H μ g b v p‖ₑ ^ (2 : ℕ) ∂μout) = ∫⁻ y, ‖v y‖ₑ ^ (2 : ℕ) ∂μin := by
  let F (p : JointIndex) := ‖lineDilationFn H μ g b v p‖ₑ ^ (2 : ℕ)
  have hF : Measurable F := (lineDilationFn_stronglyMeasurable H μ g b v).enorm.pow_const _
  calc
    _ = ∫⁻ z : ReleaseIndex × ℝ, F (insertLine z) ∂(μin).prod volume :=
      ((insertLine_preserving μ).lintegral_comp_emb insertLine.measurableEmbedding F).symm
    _ = ∫⁻ y : ReleaseIndex, ∫⁻ d : ℝ, F (insertLine (y, d)) ∂volume ∂μin :=
      lintegral_prod _ (hF.comp insertLine.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      change (∫⁻ d : ℝ, ‖lineWindow g b y.1 d y.2.1 • v y‖ₑ ^ (2 : ℕ)) = _
      have hFinite : ‖v y‖ₑ ^ (2 : ℕ) ≠ ∞ := ENNReal.pow_ne_top enorm_ne_top
      simp only [enorm_smul, mul_pow]
      rw [lintegral_mul_const' _ _ hFinite, lineWindow_mass g hg b y.1 y.2.1, one_mul]

include hg in
private theorem lineDilationFn_eLpNorm (v : Lp H.E 2 μin) :
    eLpNorm (lineDilationFn H μ g b v) 2 μout = eLpNorm (⇑v) 2 μin := by
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast a 2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (lineDilationFn_stronglyMeasurable H μ g b v).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable v)]
  simp only [ENNReal.toReal_ofNat, hpow, lineDilationFn_square H μ g hg b v]

include hg in
private theorem lineDilationFn_memLp (v : Lp H.E 2 μin) : MemLp (lineDilationFn H μ g b v) 2 μout := by
  rw [memLp_iff, lineDilationFn_eLpNorm H μ g hg b v]
  exact (Lp.memLp v).eLpNorm_lt_top

private def lineDilationValue (v : Lp H.E 2 μin) : Lp H.E 2 μout :=
  (lineDilationFn_memLp H μ g hg b v).toLp _

private theorem lineDilationValue_ae (v : Lp H.E 2 μin) :
    lineDilationValue H μ g hg b v =ᵐ[μout] lineDilationFn H μ g b v :=
  MemLp.coeFn_toLp _

/-- Isometric insertion of the window at the original fine label and age frequency. -/
def lineDilation : Lp H.E 2 μin →ₗᵢ[ℂ] Lp H.E 2 μout where
  toFun := lineDilationValue H μ g hg b
  map_add' v w := by
    apply Lp.ext
    filter_upwards [lineDilationValue_ae H μ g hg b (v + w), lineDilationValue_ae H μ g hg b v,
      lineDilationValue_ae H μ g hg b w,
      Lp.coeFn_add (lineDilationValue H μ g hg b v) (lineDilationValue H μ g hg b w),
      (dropLine_quasiMeasurePreserving μ).ae (Lp.coeFn_add v w)] with p hvw hv hw hout hin
    rw [hout, Pi.add_apply, hvw, hv, hw]
    simp only [lineDilationFn, hin, Pi.add_apply, smul_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [lineDilationValue_ae H μ g hg b (z • v), lineDilationValue_ae H μ g hg b v,
      Lp.coeFn_smul z (lineDilationValue H μ g hg b v),
      (dropLine_quasiMeasurePreserving μ).ae (Lp.coeFn_smul z v)] with p hzv hv hout hin
    change lineDilationValue H μ g hg b (z • v) p = (z • lineDilationValue H μ g hg b v) p
    rw [hout, Pi.smul_apply, hzv, hv]
    simp only [lineDilationFn, hin, Pi.smul_apply]
    exact smul_comm _ _ _
  norm_map' v := by
    change ‖lineDilationValue H μ g hg b v‖ = ‖v‖
    rw [lineDilationValue, Lp.norm_toLp, lineDilationFn_eLpNorm H μ g hg b v, Lp.norm_def]

theorem lineDilation_ae (v : Lp H.E 2 μin) :
    lineDilation H μ g hg b v =ᵐ[μout]
      fun p => lineWindow g b p.1 p.2.1 p.2.2.1 • v (p.1, p.2.2) :=
  lineDilationValue_ae H μ g hg b v

end QG.Scalar.Integration.RegisteredClockBlocks
