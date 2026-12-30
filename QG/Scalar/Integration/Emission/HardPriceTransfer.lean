import QG.ScalarModel.ScalarTests
import QG.Boson.Diagonal
import QG.Recognition.Spectral

/-! Cross-spectral leakage on the canonical hard event implies both hard price tests. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Integration

open ScalarModel BH Boson Recognition

variable {c : Constants} {b : Radius}

/-- The all-species moving hard-charge observable of `trueHard`. -/
def hardObservable (c : Constants) (m : ℝ) : ShellObservable ℝ where
  value _ k := Body.bandSum c k (Set.Ioi (m^(1/4:ℝ)))
  measurable n := by
    unfold Body.bandSum
    apply Finset.measurable_sum
    intro i _
    have hf : Measurable (fun k : Shell n => frequency c (k i)) := by
      unfold frequency
      fun_prop
    exact Measurable.ite (measurableSet_Ioi.preimage hf) hf measurable_const
  perm n σ k := by
    unfold Body.bandSum
    exact Equiv.sum_comp σ fun i =>
      if frequency c (k i) ∈ Set.Ioi (m^(1/4:ℝ)) then frequency c (k i) else 0

private def ordinarySectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The spectral event for the hard window of relative width `δ`. -/
def hardWindow (m δ : ℝ) : Set ℝ := {d | |d-m| ≤ m*δ}

private theorem hardWindow_measurable (m δ : ℝ) : MeasurableSet (hardWindow m δ) :=
  measurableSet_le (measurable_id.sub_const m).abs measurable_const

/-- The actual hard-window projector acting on ordinary wave coordinates. -/
def hardEvent (x : Realized c) (m δ : ℝ) : Op x.H :=
  ((hardObservable c m).spectral (ordinarySectors x)).P (hardWindow m δ)

/-- The hard-event Born mass is the full squared projection norm, summed over
every occupation and spin. -/
theorem hardEvent_born (x : Realized c) (m : ℝ) (v : x.H.E) (δ : ℝ) :
    (∑' n, ∫⁻ k : Shell n, if
      |Body.bandSum c k (Set.Ioi (m^(1/4:ℝ)))-m| ≤ m*δ then
        ∑ a, ENNReal.ofReal ‖x.F.wave n (ordinary x v) k a‖^2 else 0) =
      ENNReal.ofReal (‖hardEvent x m δ (ordinary x v)‖^2) := by
  let S := ordinarySectors x
  let w := hardEvent x m δ (ordinary x v)
  have hsum := ShellObservable.mass_sum S w
  change _ = ENNReal.ofReal (‖w‖^2)
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ => measureReal_nonneg) hsum.summable]
  apply tsum_congr
  intro n
  let := sectorMass_finite (S.valid n w)
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), sectorMass,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [(hardObservable c m).spectral_event S (hardWindow m δ)
    (hardWindow_measurable m δ) n (ordinary x v)] with k hk
  change S.wave n w k = if |Body.bandSum c k (Set.Ioi (m^(1/4:ℝ)))-m| ≤ m*δ then
    x.F.wave n (ordinary x v) k else 0 at hk
  rw [hk]
  split_ifs
  · simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
  · simp

theorem trueHard_iff_hardEvent (x : Realized c) (m : ℝ) (v : x.H.E) (δ : ℝ) :
    trueHard x m v δ ↔ 1-δ ≤ ‖hardEvent x m δ (ordinary x v)‖^2 := by
  unfold trueHard
  rw [hardEvent_born, ge_iff_le, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]

/-- The true generator cutoff transported to the ordinary coordinates. -/
def trueEnergyCut (x : Realized c) (m L : ℝ) : Op x.H :=
  pullOp x.J (x.D.energy.P (Set.Iic (c.mass*L*m)))

/-- The high ordinary kinetic event in the canonical hard price. -/
def hardKineticTail (x : Realized c) (p : Body.Calibration b) (m ε : ℝ) : Op x.H :=
  x.F.energy.P (Set.Ioi (c.mass*(1+ε)*(Body.kappa p true)^(-8/3:ℝ)*m^(5/3:ℝ)))

/-- The remaining supplier is a uniform operator-norm estimate on the
composition of the three actual spectral events, in the displayed order. -/
def HardPriceLeakage (x : Realized c) (p : Body.Calibration b) : Prop :=
  ∀ L > (0:ℝ), ∀ ε > (0:ℝ), ∀ r > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ᶠ m in atTop, ‖hardKineticTail x p m ε * hardEvent x m δ * trueEnergyCut x m L‖ ≤ r

private theorem projection_defect {H : Hilbert} {X : Type} [MeasurableSpace X]
    (B : Spectral H X) {s : Set X} (hs : MeasurableSet s) (v : H.E) :
    ‖v - B.P s v‖ = Real.sqrt (‖v‖^2 - ‖B.P s v‖^2) := by
  simpa only [dist_eq_norm, norm_sub_rev, fromSpectral, B.unit, one_apply_eq_self] using
    (fromSpectral B).toEvents.nested hs MeasurableSet.univ (Set.subset_univ s) v

private theorem projection_defect_sq {H : Hilbert} {X : Type} [MeasurableSpace X]
    (B : Spectral H X) {s : Set X} (hs : MeasurableSet s) (v : H.E) :
    ‖v - B.P s v‖^2 = (B.law v).real sᶜ := by
  rw [projection_defect B hs, ← lawMass B v, ← B.mass v s hs,
    Real.sq_sqrt (sub_nonneg.mpr (by
      let := B.finite v
      exact measureReal_mono (Set.subset_univ s)))]
  let := B.finite v
  linarith [measureReal_add_measureReal_compl (μ := B.law v) hs]

private theorem trueEnergyCut_apply (x : Realized c) (m L : ℝ) (v : x.H.E) :
    trueEnergyCut x m L (ordinary x v) =
      ordinary x (x.D.energy.P (Set.Iic (c.mass*L*m)) v) := by
  simp only [trueEnergyCut, ordinary, pullOp, mul_apply_eq_comp, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]

private theorem trueEnergyCut_mean_defect (x : Realized c) {C L m : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hm : 0 < m) (v : x.H.E)
    (hmean : (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law v) ≤ ENNReal.ofReal (C*m)) :
    ‖ordinary x v - trueEnergyCut x m L (ordinary x v)‖^2 ≤ C/L := by
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let μ := x.D.energy.law v
  let := x.D.energy.finite v
  have hf : Measurable (fun d : ℝ => ENNReal.ofReal (d/c.mass)) := by fun_prop
  have hsub : Set.Ioi (c.mass*L*m) ⊆
      {d | ENNReal.ofReal (L*m) ≤ ENNReal.ofReal (d/c.mass)} := by
    intro d hd
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hc).mpr
    calc
      L*m*c.mass = c.mass*L*m := by ring
      _ ≤ d := hd.le
  have hmul : ENNReal.ofReal (L*m) * μ (Set.Ioi (c.mass*L*m)) ≤ ENNReal.ofReal (C*m) := by
    calc
      _ ≤ ENNReal.ofReal (L*m) *
          μ {d | ENNReal.ofReal (L*m) ≤ ENNReal.ofReal (d/c.mass)} := by gcongr
      _ ≤ _ := ((mul_meas_ge_le_lintegral (μ := μ) hf _).trans hmean)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL.le hm.le),
    ENNReal.toReal_ofReal (mul_nonneg hC.le hm.le)] at hreal
  rw [trueEnergyCut_apply, ordinary, ordinary, ← map_sub, LinearIsometryEquiv.norm_map,
    projection_defect_sq x.D.energy measurableSet_Iic, Set.compl_Iic]
  apply (le_div_iff₀ hL).mpr
  apply le_of_mul_le_mul_right _ hm
  simpa only [measureReal_def, mul_assoc, mul_left_comm, mul_comm] using hreal

private theorem trueEnergyCut_mass_defect (x : Realized c) {C L m δ : ℝ}
    (hCL : C ≤ L) (hm : 0 ≤ m) (v : x.H.E) (hv : ‖v‖ = 1)
    (hmass : 1-δ ≤ ‖x.D.energy.P (Set.Iic (c.mass*C*m)) v‖^2) :
    ‖ordinary x v - trueEnergyCut x m L (ordinary x v)‖^2 ≤ δ := by
  have hc : 0 ≤ c.mass := Real.sqrt_nonneg _
  let B := x.D.energy
  let := B.finite v
  have hsub : Set.Iic (c.mass*C*m) ⊆ Set.Iic (c.mass*L*m) :=
    Set.Iic_subset_Iic.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCL hc) hm)
  have hmono := measureReal_mono (μ := B.law v) hsub
  rw [B.mass _ _ measurableSet_Iic, B.mass _ _ measurableSet_Iic] at hmono
  rw [trueEnergyCut_apply, ordinary, ordinary, ← map_sub, LinearIsometryEquiv.norm_map,
    projection_defect_sq B measurableSet_Iic]
  have htotal := measureReal_add_measureReal_compl (μ := B.law v)
    (measurableSet_Iic (a := c.mass*L*m))
  rw [lawMass B v, hv, one_pow, B.mass _ _ measurableSet_Iic] at htotal
  linarith

/-- The same eventual mass scale and window width work for both hypotheses in `hardPrices`,
with the specified squared-norm tolerance. -/
theorem hardPrices_of_leakage (x : Realized c) (p : Body.Calibration b)
    (h : HardPriceLeakage x p) : hardPrices x p := by
  intro C hC ε hε η hη
  let r := Real.sqrt η / 3
  have hr : 0 < r := div_pos (Real.sqrt_pos.2 hη) (by norm_num)
  let L := max C (C/r^2)
  have hCL : C ≤ L := le_max_left _ _
  have hL : 0 < L := hC.trans_le hCL
  obtain ⟨δ₀, hδ₀, hleak⟩ := h L hL ε hε r hr
  let δ := min δ₀ (r^2)
  have hδ₁ : δ ≤ δ₀ := min_le_left _ _
  have hδ₂ : δ ≤ r^2 := min_le_right _ _
  refine ⟨δ, lt_min hδ₀ (sq_pos_of_pos hr), ?_⟩
  filter_upwards [hleak, eventually_gt_atTop (0:ℝ)] with m hmLeak hm v hv hhard hinput
  let ψ := ordinary x v
  have hψ : ‖ψ‖ = 1 := by
    change ‖x.J.symm v‖ = 1
    rw [LinearIsometryEquiv.norm_map, hv]
  let B := (hardObservable c m).spectral (ordinarySectors x)
  let P := hardEvent x m δ₀
  let Q := trueEnergyCut x m L
  let K := hardKineticTail x p m ε
  have hP : ‖ψ - P ψ‖ ≤ r := by
    let := B.finite ψ
    have hsub : hardWindow m δ ⊆ hardWindow m δ₀ :=
      fun d hd => hd.trans (mul_le_mul_of_nonneg_left hδ₁ hm.le)
    have hmono := measureReal_mono (μ := B.law ψ) hsub
    rw [B.mass _ _ (hardWindow_measurable m δ), B.mass _ _ (hardWindow_measurable m δ₀)] at hmono
    have hgood := (trueHard_iff_hardEvent x m v δ).mp hhard
    have hproj : 1-δ ≤ ‖B.P (hardWindow m δ₀) ψ‖^2 := hgood.trans hmono
    change ‖ψ - B.P (hardWindow m δ₀) ψ‖ ≤ r
    rw [projection_defect B (hardWindow_measurable m δ₀), hψ, one_pow]
    exact Real.sqrt_le_iff.mpr ⟨hr.le, by linarith⟩
  have hQsq : ‖ψ - Q ψ‖^2 ≤ r^2 := by
    rcases hinput with hmean | hmass
    · have hratio : C/L ≤ r^2 := by
        apply (div_le_iff₀ hL).mpr
        have hh : C/r^2 ≤ L := le_max_right _ _
        rw [div_le_iff₀ (sq_pos_of_pos hr)] at hh
        exact hh.trans_eq (mul_comm _ _)
      exact (trueEnergyCut_mean_defect x hC hL hm v hmean).trans hratio
    · exact (trueEnergyCut_mass_defect x hCL hm.le v hv hmass).trans hδ₂
  have hQ : ‖ψ - Q ψ‖ ≤ r := by
    nlinarith [norm_nonneg (ψ - Q ψ)]
  have hPc (u : x.H.E) : ‖P u‖ ≤ ‖u‖ :=
    (fromSpectral B).toEvents.contract (hardWindow_measurable m δ₀) u
  have hKc (u : x.H.E) : ‖K u‖ ≤ ‖u‖ :=
    (fromSpectral x.F.energy).toEvents.contract measurableSet_Ioi u
  have hKPQ : ‖K (P (Q ψ))‖ ≤ r := by
    have hbound := (K * P * Q).le_opNorm ψ
    rw [hψ, mul_one] at hbound
    exact hbound.trans hmLeak
  have hdecomp : K ψ = K (P (Q ψ)) + K (ψ - P ψ) + K (P (ψ - Q ψ)) := by
    simp only [map_sub]
    abel
  have hnorm : ‖K ψ‖ ≤ 3*r := by
    rw [hdecomp]
    calc
      _ ≤ ‖K (P (Q ψ))‖ + ‖K (ψ - P ψ)‖ + ‖K (P (ψ - Q ψ))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ r + r + r :=
        add_le_add (add_le_add hKPQ ((hKc _).trans hP)) ((hKc _).trans ((hPc _).trans hQ))
      _ = 3*r := by ring
  change ‖K ψ‖^2 ≤ η
  calc
    ‖K ψ‖^2 ≤ (3*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = η := by rw [show 3*r = Real.sqrt η by dsimp [r]; ring, Real.sq_sqrt hη.le]

end QG.Scalar.Integration
