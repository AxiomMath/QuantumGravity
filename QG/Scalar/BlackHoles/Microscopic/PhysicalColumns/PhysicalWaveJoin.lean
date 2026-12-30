import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Witness.Split

/-! The canonical two-wave join on each physical multipole and on the
complete Fock space. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Boson QG.Scalar.Scattering
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic

open private openingSelector openingSelector_positive physicalTaper_measurable physicalTaper_bound
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private radialCoefficient_ae from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalRadialChart
open private cartesianAmp cartesianRadialAmplitude_apply
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection

private theorem angle_norm (n : Angle) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using n.property

private theorem angular_atAngle_measurable (H : Harmonics) (i : ModeIndex) (a : Component) :
    Measurable (fun n : Angle => (angularFiber H i n.val a : ℂ)) := by
  apply Complex.continuous_ofReal.measurable.comp
  apply Continuous.measurable
  apply (QG.Scalar.Evaporation.angularFiber_continuousOn H i a).comp_continuous continuous_subtype_val
  intro n
  exact norm_ne_zero_iff.mp (by rw [angle_norm n]; norm_num)

private theorem mode_component_measurable (H : Harmonics) (i : ModeIndex) (a : Component)
    {f : Wave} (hf : Measurable f) : Measurable (fun k => mode H i f k a) := by
  have hnorm : Continuous (fun k : Space3 => ‖k‖) := continuous_norm
  have hdir : ContinuousOn (fun k : Space3 => ‖k‖⁻¹ • k) ({0}ᶜ : Set Space3) :=
    (hnorm.continuousOn.inv₀ fun k hk => norm_ne_zero_iff.mpr hk).smul continuousOn_id
  have hAng : ContinuousOn (fun k : Space3 => angularFiber H i (‖k‖⁻¹ • k) a) {k | k ≠ 0} :=
    (QG.Scalar.Evaporation.angularFiber_continuousOn H i a).comp hdir fun k hk => by
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk
  have hMeas := hAng.measurable_of_countable_compl (by simp)
  exact ((hf.comp hnorm.measurable).mul (Complex.continuous_ofReal.measurable.comp hMeas)).div
    (Complex.continuous_ofReal.measurable.comp hnorm.measurable)

private theorem dilate_mode_component_measurable (H : Harmonics) (i : ModeIndex) (a : Component)
    {f : Wave} (hf : Measurable f) (L : ℝ) :
    Measurable (fun k => dilate L (mode H i f) k a) :=
  measurable_const.mul ((mode_component_measurable H i a hf).comp (measurable_const_smul L))

private theorem ae_radial_snd {P : ℝ → Prop} (hm : MeasurableSet {t | P t})
    (h : ∀ᵐ t ∂volume, P t) : ∀ᵐ p ∂(RadialMeasure), P p.2 :=
  (ae_prod_iff_ae_ae (measurable_snd hm)).mpr (ae_of_all _ fun _ => h)

private theorem radialCoefficient_mode_positive (H : Harmonics) (i : ModeIndex) (a : Component)
    {L : ℝ} (hL : 0 < L) (f : Wave) (p : Angle × ℝ) (ht : 0 < p.2) :
    radialCoefficient (fun k => dilate L (mode H i f) k a) p =
      (angularFiber H i p.1.val a : ℂ) * ((Real.sqrt L : ℂ) * f (L * p.2)) := by
  have hn : ‖L • (p.2 • p.1.val)‖ = L * p.2 := by
    simp only [norm_smul, Real.norm_of_nonneg hL.le, Real.norm_of_nonneg ht.le, angle_norm, mul_one]
  have hd : ‖L • (p.2 • p.1.val)‖⁻¹ • (L • (p.2 • p.1.val)) = p.1.val := by
    rw [hn, smul_smul L, inv_smul_smul₀ (mul_ne_zero hL.ne' ht.ne')]
  have hcoef : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one]
  simp only [radialCoefficient, ht, ite_true, dilate, mode, hcoef, Complex.ofReal_mul]
  rw [hd, hn, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr ht.ne']


private theorem radialCoefficient_dilate_mode (H : Harmonics) (i : ModeIndex) (a : Component)
    {L : ℝ} (hL : 0 < L) {f : Wave} (hf : Measurable f) (z : LineL2)
    (he : z =ᵐ[volume] f) (hz : ∀ᵐ t ∂volume, t ≤ 0 → z t = 0) :
    ∀ᵐ p ∂(RadialMeasure),
      radialCoefficient (fun k => dilate L (mode H i f) k a) p =
        (angularFiber H i p.1.val a : ℂ) * lineDilation hL z p.2 := by
  have h :
      ∀ᵐ k ∂volume, lineDilation hL z k = (Real.sqrt L : ℂ) * f (L * k) :=
    (lineDilation_ae hL z).trans (((Measure.quasiMeasurePreserving_smul
      (volume : Measure ℝ) hL.ne').ae he).mono fun _ hk => congrArg ((Real.sqrt L : ℂ) * ·) hk)
  have hk := ae_radial_snd (measurableSet_eq_fun
    (Lp.stronglyMeasurable (lineDilation hL z)).measurable
    (measurable_const.mul (hf.comp (measurable_const.mul measurable_id)))) h
  have hzero : ∀ᵐ k ∂volume, k ≤ 0 → lineDilation hL z k = 0 := by
    filter_upwards [lineDilation_ae hL z,
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hL.ne').ae hz] with k h₁ h₂ hk
    rw [h₁, show z (L * k) = 0 from h₂ (mul_nonpos_of_nonneg_of_nonpos hL.le hk), mul_zero]
  have hzero' := ae_radial_snd ((measurableSet_le measurable_id measurable_const).himp
    (measurableSet_eq_fun (Lp.stronglyMeasurable (lineDilation hL z)).measurable measurable_const))
    hzero
  filter_upwards [hk, hzero'] with p hp hz
  by_cases ht : 0 < p.2
  · change lineDilation hL z p.2 = (Real.sqrt L : ℂ) * f (L * p.2) at hp
    rw [radialCoefficient_mode_positive H i a hL f p ht, hp]
  · simp only [radialCoefficient, ht, ite_false, hz (le_of_not_gt ht), mul_zero]

private theorem positiveBand_memLp {f : Wave} (hf : positiveBand f) : MemLp f 2 volume :=
  (hf.1 0).continuous.memLp_of_hasCompactSupport hf.2.1

private theorem positiveBand_zero {f : Wave} (hf : positiveBand f) (k : ℝ) (hk : k ≤ 0) : f k = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hk) (hf.2.2 h))

private theorem bandClass_positive {f : Wave} (hf : positiveBand f) :
    ∀ᵐ k ∂volume, k ≤ 0 → (positiveBand_memLp hf).toLp f k = 0 := by
  filter_upwards [(positiveBand_memLp hf).coeFn_toLp] with k hk h₀
  exact hk.trans (positiveBand_zero hf k h₀)

private theorem cartesianRadialAmplitude_dilate_mode (H : Harmonics) (i : ModeIndex)
    {L : ℝ} (hL : 0 < L) {Q : Op lineHilbert} (hQ : PositiveFrequencyRange Q)
    {f : Wave} (hf : positiveBand f) :
    cartesianRadialAmplitude (scaledLineCut hL Q) (dilate L (mode H i f)) =ᵐ[volume]
      dilate L (mode H i (Q ((positiveBand_memLp hf).toLp f))) := by
  let w := fun z => dilate L (mode H i z)
  let T := scaledLineCut hL Q
  let u := (positiveBand_memLp hf).toLp f
  let D := lineDilation hL
  have hT := scaledLineCut_positiveFrequency hL hQ
  have hw : Amplitude (w f) := dilate_valid hL (QG.Scalar.Evaporation.positiveBand_mode_valid H i hf)
  rw [cartesianRadialAmplitude_apply T hw]
  suffices h : ∀ᵐ k ∂volume, ∀ a : Component,
      cartesianRadialOperator T (cartesianAmp hw a) k = w (Q u) k a from
    h.mono fun _ he => funext he
  apply ae_all_iff.mpr
  intro a
  let v := cartesianAmp hw a
  let o := cartesianRadialOperator T v
  have hcart : Measurable (fun k => w f k a) :=
    dilate_mode_component_measurable H i a (hf.1 0).continuous.measurable L
  have hchart : radialChart v =ᵐ[RadialMeasure] radialCoefficient (fun k => w f k a) :=
    (radialChart_ae v).trans (radialCoefficient_ae (Lp.stronglyMeasurable v).measurable hcart
      (hw.1 a).coeFn_toLp)
  have hsep := hchart.trans (radialCoefficient_dilate_mode H i a hL (hf.1 0).continuous.measurable u
    (positiveBand_memLp hf).coeFn_toLp (bandClass_positive hf))
  have hout := radialProductOperator_separated T (angular_atAngle_measurable H i a) (D u) hsep
  have hp := cartesianRadialOperator_polar hT v
  have hinv : T (D u) = D (Q u) := by
    change D (Q (D.symm (D u))) = D (Q u)
    rw [D.symm_apply_apply]
  change radialChart o = radialProductOperator solid T (radialChart v) at hp
  rw [← hp, hinv] at hout
  have hn := (Lp.stronglyMeasurable (Q u)).measurable
  have hcmp := radialCoefficient_dilate_mode H i a hL hn (Q u) EventuallyEq.rfl (hQ u)
  apply (ae_momentum_radial_iff (measurableSet_eq_fun (Lp.stronglyMeasurable o).measurable
    (dilate_mode_component_measurable H i a hn L))).mpr
  filter_upwards [radialChart_ae o, hout, hcmp] with p hp ho ht hpos
  have he := hp.symm.trans (ho.trans ht.symm)
  simp only [radialCoefficient, hpos, ite_true] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') he

private theorem dilate_mode_congr (H : Harmonics) (i : ModeIndex) {L : ℝ} (hL : 0 < L)
    {f g : Wave} (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    dilate L (mode H i f) =ᵐ[volume] dilate L (mode H i g) := by
  have hLmeas : Measurable (fun t : ℝ => L * t) := measurable_const.mul measurable_id
  have hrad := ae_radial_snd (measurableSet_eq_fun (hf.comp hLmeas) (hg.comp hLmeas))
    ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hL.ne').ae he)
  suffices h : ∀ᵐ k : Space3 ∂volume, ∀ a,
      dilate L (mode H i f) k a = dilate L (mode H i g) k a from
    h.mono fun _ hk => funext hk
  apply ae_all_iff.mpr
  intro a
  apply (ae_momentum_radial_iff (measurableSet_eq_fun
    (dilate_mode_component_measurable H i a hf L)
    (dilate_mode_component_measurable H i a hg L))).mpr
  filter_upwards [hrad] with p hp ht
  change f (L * p.2) = g (L * p.2) at hp
  simp only [dilate, mode, norm_smul, Real.norm_of_nonneg hL.le,
    Real.norm_of_nonneg ht.le, angle_norm, mul_one, hp]

private theorem propagate_ae (b : ℝ) {f : Wave} (hf : MemLp f 2 volume) :
    lineDate b (hf.toLp f) =ᵐ[volume] propagate b f := by
  filter_upwards [lineDate_ae b (hf.toLp f), hf.coeFn_toLp] with t ht hf
  simp only [propagate, ← hf, ht]

private theorem separate_ae {χ : ℝ → ℝ} (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (B b : ℝ) {f g : Wave} (hf : positiveBand f) (hg : positiveBand g) :
    let T := datedLineCut (openingSelector hc hχ B) b
    let u := (positiveBand_memLp hf).toLp f
    let v := (positiveBand_memLp hg).toLp g
    (fun t => T u t + (g t - T v t)) =ᵐ[volume]
      separate (physicalSpeedProjection hc hχ B) b f g := by
  let P := openingSelector hc hχ B
  let T := datedLineCut P b
  let u := (positiveBand_memLp hf).toLp f
  let v := (positiveBand_memLp hg).toLp g
  let z := lineDate (-b) (u - v)
  have hz : z =ᵐ[volume] propagate (-b) (f - g) :=
    propagate_ae (-b) ((positiveBand_memLp hf).sub (positiveBand_memLp hg))
  have hmem : MemLp (propagate (-b) (f - g)) 2 volume := (Lp.memLp z).ae_eq hz
  have he : hmem.toLp _ = z := Lp.ext (hmem.coeFn_toLp.trans hz.symm)
  have hread : physicalSpeedProjection hc hχ B (propagate (-b) (f - g)) = (P z : Wave) := by
    simp only [physicalSpeedProjection, dite_eq_left hmem, he, P]
  have hline : lineDate b (P z) = T u - T v := T.map_sub u v
  have hdate := lineDate_ae b (P z)
  rw [hline] at hdate
  filter_upwards [hdate, Lp.coeFn_sub (T u) (T v)] with k hk hsub
  change T u k + (g k - T v k) = separate (physicalSpeedProjection hc hχ B) b f g k
  rw [separate, hread, Pi.add_apply, propagate, ← hk, hsub, Pi.sub_apply]
  ring

private theorem separate_measurable {χ : ℝ → ℝ} (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (B b : ℝ) {f g : Wave} (hg : positiveBand g) :
    Measurable (separate (physicalSpeedProjection hc hχ B) b f g) := by
  have hphase : Measurable (fun k : ℝ => cis (-b * k)) := by unfold cis; fun_prop
  have hQ : Measurable (physicalSpeedProjection hc hχ B (propagate (-b) (f - g))) := by
    unfold physicalSpeedProjection
    split
    · exact (Lp.stronglyMeasurable _).measurable
    · exact measurable_const
  exact (hphase.mul hQ).add (hg.1 0).continuous.measurable

variable {χ : ℝ → ℝ}

private def travellingProjection (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (B : ℝ) {L : ℝ} (hL : 0 < L) (b : ℝ) : WaveProjection :=
  let P := openingSelector hc hχ B
  let T := datedLineCut P b
  physicalWaveProjection (scaledLineCut hL T)
    (scaledLineCut_project hL (datedLineCut_project
      (timeSelector_project (physicalTaper_measurable hc) (physicalTaper_bound hχ) B) b))
    (scaledLineCut_positiveFrequency hL (datedLineCut_positiveFrequency
      (openingSelector_positive hc hχ B) b))

private theorem travellingProjection_radial (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (B b : ℝ) {L : ℝ} (hL : 0 < L) (H : Harmonics) (i : ModeIndex)
    {f g : Wave} (hf : positiveBand f) (hg : positiveBand g) :
    let w := fun z => dilate L (mode H i z)
    (travellingProjection hc hχ B hL b).merge (w f) (w g) =ᵐ[volume]
      w (separate (physicalSpeedProjection hc hχ B) b f g) := by
  let T := datedLineCut (openingSelector hc hχ B) b
  let u := (positiveBand_memLp hf).toLp f
  let v := (positiveBand_memLp hg).toLp g
  let w := fun z => dilate L (mode H i z)
  let W : Wave := fun t => T u t + (g t - T v t)
  have hT : PositiveFrequencyRange T :=
    datedLineCut_positiveFrequency (openingSelector_positive hc hχ B) b
  have h₁ := cartesianRadialAmplitude_dilate_mode H i hL hT hf
  have h₂ := cartesianRadialAmplitude_dilate_mode H i hL hT hg
  have hW : Measurable W :=
    (Lp.stronglyMeasurable (T u)).measurable.add
      ((hg.1 0).continuous.measurable.sub (Lp.stronglyMeasurable (T v)).measurable)
  refine EventuallyEq.trans ?_ (dilate_mode_congr H i hL hW (separate_measurable hc hχ B b hg)
    (separate_ae hc hχ B b hf hg))
  filter_upwards [h₁, h₂] with k hk hg
  funext a
  change (cartesianRadialAmplitude (scaledLineCut hL T) (w f) k a +
    (w g k a - cartesianRadialAmplitude (scaledLineCut hL T) (w g) k a)) = w W k a
  rw [congrFun hk a, congrFun hg a]
  simp only [w, W, u, v, dilate, mode, add_mul, sub_mul, add_div, sub_div, mul_add, mul_sub]

/-- The physical two-wave join on the whole realized Fock space. The
same delayed radial projection acts on each multipole and all occupations. -/
def physicalWaveCombine {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) (χ : ℝ → ℝ) (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) : Combine x H s := by
  let B := r s.1 ^ (9 / 4 : ℝ)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let P := travellingProjection hc hχ B hL
  let hJ := QG.Witness.hasSplit x.H x.H
  let J := hJ.choose_spec.some
  exact
    { χ := χ
      taper := ⟨hc, hχ⟩
      Q := physicalSpeedProjection hc hχ B
      delayed := physicalSpeedProjection_speedCut hc hχ B
      L := fun b => (P b).merge
      radial := fun b i f g hf hg => travellingProjection_radial hc hχ B b hL H i hf hg
      total := hJ.choose
      joint := J
      mix := fun b => mergeLift x.F J (P b)
      Γ := fun b => ⟨mergeLift_contraction x.F J (P b),
        fun _ _ hf hg => mergeLift_expVec x.F J (P b) hf hg⟩ }

theorem physicalWaveCombine_amplitude {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) (χ : ℝ → ℝ) (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Amplitude ((physicalWaveCombine x H s χ hc hχ).L b f g) :=
  (travellingProjection hc hχ (r s.1 ^ (9 / 4 : ℝ))
    (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) b).valid_merge hf hg

theorem physicalWaveCombine_coisometry {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) (χ : ℝ → ℝ) (hc : positiveBand (fun k => (χ k : ℂ)))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) (v : x.H.E) :
    let J := (physicalWaveCombine x H s χ hc hχ).mix b
    J (J.adjoint v) = v :=
  mergeLift_adjoint_apply x.F _ _ v

/-- The canonical opening uses the taper that is one throughout its
original working band. -/
def openingWaveCombine {c : Constants} (x : Realized c) (H : Harmonics) (s : IdleLaw.Setting) :
    Combine x H s :=
  physicalWaveCombine x H s (openingFrequency s) (openingFrequency_taper s).1
    (openingFrequency_taper s).2

theorem openingWaveCombine_amplitude {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) (b : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Amplitude ((openingWaveCombine x H s).L b f g) :=
  physicalWaveCombine_amplitude x H s _ _ _ b hf hg

theorem openingWaveCombine_working {c : Constants} (x : Realized c) (H : Harmonics)
    (s : IdleLaw.Setting) {h : ℝ} (hh : r s.1 * h ∈ plateau (r s.1) 16) :
    (openingWaveCombine x H s).χ h = 1 :=
  openingFrequency_working s hh

end QG.Scalar.Microscopic
