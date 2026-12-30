import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestLab
import QG.Scalar.Scattering.Radial.OccupationLogMassProduct

/-! Exact occupation-packet measure in the laboratory chart, including the zero-zoom chart. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private softRestLabShape from QG.Scalar.Scattering.SoftLimits.Packets.SoftRestLab
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite softRestBaseMeasure := by
  let : SFinite (occupationLegMeasure.prod phaseTwo) :=
    Measure.prod.instSFinite (μ := occupationLegMeasure) (ν := phaseTwo)
  exact Measure.prod.instSFinite (μ := (volume : Measure Space3))
    (ν := occupationLegMeasure.prod phaseTwo)

/-- The canonical log-mass half density on the scaled timelike domain. -/
def softRestDensity (ϑ : Cutoff) (a : ℝ) (z : SoftRestBase × ℝ) : ℝ :=
  if z.1 ∈ softRestDomain a then
    halfDensity 3 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1
  else 0

theorem measurable_softRestDensity (ϑ : Cutoff) (a : ℝ) :
    Measurable (softRestDensity ϑ a) := by
  unfold softRestDensity
  apply Measurable.ite ((softRestDomain_measurable a).preimage measurable_fst) _ measurable_const
  unfold halfDensity momentumAt massAt
  fun_prop

private theorem measurable_softRestLab (ϑ : Cutoff) (a : ℝ) :
    Measurable (softRestLab ϑ a) := by
  have hfirst : Measurable (firstTwo (α := Space3)) :=
    Measurable.of_eval fun j => by fin_cases j <;> exact measurable_pi_apply _
  have hq : Measurable (fun z : SoftRestBase => (softRestChart a z).2) :=
    measurable_snd.comp (softRestChart_measurable a)
  have hs : (fun z : SoftRestBase => softRestLabShape a z) =
      fun z => Fin.snoc (firstTwo (softRestChart a z).2) z.2.1 := by
    funext z i
    fin_cases i <;> rfl
  have hrest : Measurable (fun z : SoftRestBase => softRestLabShape a z) := by
    rw [hs]
    exact (measurable_shell_snoc 2).comp
      ((hfirst.comp hq).prodMk (measurable_fst.comp measurable_snd))
  let e (z : SoftRestBase × ℝ) : OccupationLogMassSpace 1 :=
    ((z.1.1, softRestLabShape a z.1), z.2)
  have he : Measurable e :=
    (((measurable_fst.comp measurable_fst).prodMk (hrest.comp measurable_fst))).prodMk measurable_snd
  change Measurable (occupationLogMassShell ϑ ∘ e)
  exact (measurable_occupationLogMassShell ϑ 1).comp he

private theorem lintegral_softRest_packet_snoc {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationPacketMeasure 1) =
      ∫⁻ q, ∫⁻ k, F (Fin.snoc q k) ∂occupationLegMeasure ∂occupationPacketMeasure 0 := by
  have hw (n : ℕ) : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hsn : Measurable (fun z : Shell 2 × Space3 => F (Fin.snoc z.1 z.2)) :=
    hF.comp (measurable_shell_snoc 2)
  calc
    _ = ∫⁻ p : Shell 3, ENNReal.ofReal (onShell p) * F p :=
      lintegral_withDensity_eq_lintegral_mul _ (hw 1) hF
    _ = ∫⁻ z : Shell 2 × Space3, ENNReal.ofReal (onShell (Fin.snoc z.1 z.2)) * F (Fin.snoc z.1 z.2)
        ∂(volume : Measure (Shell 2)).prod (volume : Measure Space3) :=
      ((shell_snoc_volume_preserving 2).lintegral_comp ((hw 1).mul hF)).symm
    _ = ∫⁻ z : Shell 2 × Space3, F (Fin.snoc z.1 z.2)
        ∂(occupationPacketMeasure 0).prod occupationLegMeasure := by
      have hW : Measurable (fun z : Shell 2 × Space3 =>
          ENNReal.ofReal (onShell z.1) * ENNReal.ofReal (legMeasure z.2)) :=
        ((hw 0).comp measurable_fst).mul (measurable_occupationLegWeight.comp measurable_snd)
      rw [occupationPacketMeasure, occupationLegMeasure,
        prod_withDensity (hw 0) measurable_occupationLegWeight,
        lintegral_withDensity_eq_lintegral_mul _ hW hsn]
      refine lintegral_congr fun z => ?_
      simp only [Pi.mul_apply, onShell_shell_snoc, ENNReal.ofReal_mul (onShell_nonneg z.1)]
    _ = _ := lintegral_prod _ hsn.aemeasurable

private def softRestScaleLeg (s : ℝ) (k : Shell 3) : Shell 3 :=
  Fin.snoc (firstTwo k) (s • k 2)

private theorem measurable_softRestScaleLeg (s : ℝ) : Measurable (softRestScaleLeg s) :=
  (measurable_shell_snoc 2).comp
    ((Measurable.of_eval fun j => by fin_cases j <;> exact measurable_pi_apply _).prodMk
      ((measurable_const_smul s).comp (measurable_pi_apply 2)))

private theorem softRestScaleLeg_snoc (s : ℝ) (q : Shell 2) (k : Space3) :
    softRestScaleLeg s (Fin.snoc q k) = Fin.snoc q (s • k) := by
  have h : firstTwo (Fin.snoc q k) = q := by funext j; fin_cases j <;> rfl
  rw [softRestScaleLeg, h]
  rfl

private theorem softRestScaleLeg_inv {s : ℝ} (hs : s ≠ 0) (k : Shell 3) :
    softRestScaleLeg s⁻¹ (softRestScaleLeg s k) = k := by
  change softRestScaleLeg s⁻¹ (Fin.snoc (firstTwo k) (s • k 2)) = k
  rw [softRestScaleLeg_snoc, inv_smul_smul₀ hs]
  funext j
  fin_cases j <;> rfl

private theorem lintegral_softRest_packet_scale {s : ℝ} (hs : 0 < s)
    {G : Shell 3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G p ∂occupationPacketMeasure 1) =
      ENNReal.ofReal (s^2) * ∫⁻ p, G (softRestScaleLeg s p) ∂occupationPacketMeasure 1 := by
  let H (q : Shell 2) (k : Space3) := G (Fin.snoc q k)
  have hH := hG.comp (measurable_shell_snoc 2)
  have hK : Measurable (fun p => G (softRestScaleLeg s p)) :=
    hG.comp (measurable_softRestScaleLeg s)
  have hinner : Measurable (fun q : Shell 2 =>
      ∫⁻ k, G (softRestScaleLeg s (Fin.snoc q k)) ∂occupationLegMeasure) :=
    (hK.comp (measurable_shell_snoc 2)).lintegral_prod_right'
  rw [lintegral_softRest_packet_snoc hG, lintegral_softRest_packet_snoc hK,
    ← lintegral_const_mul'' _ hinner.aemeasurable]
  refine lintegral_congr fun q => ?_
  simp only [softRestScaleLeg_snoc]
  exact lintegral_radialLegMeasure_dilate hs (hH.comp (measurable_const.prodMk measurable_id))

private theorem lintegral_softRestLab_pos (ϑ : Cutoff) {a : ℝ} (ha : 0 < a)
    {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (softRestDensity ϑ a z ^ 2) * F (softRestLab ϑ a z)
      ∂softRestBaseMeasure.prod (volume : Measure ℝ)) =
      ∫⁻ p, F p ∂occupationPacketMeasure 1 := by
  let μ := softRestBaseMeasure.prod (volume : Measure ℝ)
  let D : Set (SoftRestBase × ℝ) := softRestDomain a ×ˢ univ
  let ψ : SoftRestBase × ℝ → OccupationLogMassSpace 1 := Prod.map (softRestChart a) id
  let c := ENNReal.ofReal ((a^5)^2)
  let G (p : Shell 3) := F (softRestScaleLeg (a^5)⁻¹ p)
  let K (z : OccupationLogMassSpace 1) := occupationLogMassWeight ϑ z * G (occupationLogMassShell ϑ z)
  have hG : Measurable G := hF.comp (measurable_softRestScaleLeg _)
  have hK : Measurable K := (measurable_occupationLogMassWeight ϑ 1).mul
    (hG.comp (measurable_occupationLogMassShell ϑ 1))
  have hψ : MeasurePreserving ψ (c • μ.restrict D) (occupationLogMassProduct 1) := by
    have h := (softRestChart_preserving ha).prod (MeasurePreserving.id (volume : Measure ℝ))
    change MeasurePreserving ψ (c • μ.restrict D) _
    rw [show μ.restrict D =
        (softRestBaseMeasure.restrict (softRestDomain a)).prod (volume : Measure ℝ) by
      dsimp only [μ, D]
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    rw [Measure.prod_smul_left] at h
    exact h
  have hD : MeasurableSet D := (softRestDomain_measurable a).prod MeasurableSet.univ
  have hchart (z : SoftRestBase × ℝ) :
      G (occupationLogMassShell ϑ (ψ z)) = F (softRestLab ϑ a z) := by
    have h := softRestLab_shell ϑ ha z
    change softRestScaleLeg (a^5) (softRestLab ϑ a z) = occupationLogMassShell ϑ (ψ z) at h
    rw [← h]
    exact congrArg F (softRestScaleLeg_inv (pow_ne_zero 5 ha.ne') _)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (pow_pos ha 5) 2)).ne'
  apply (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).mp
  calc
    c * (∫⁻ z, ENNReal.ofReal (softRestDensity ϑ a z ^ 2) * F (softRestLab ϑ a z) ∂μ) =
        c * (∫⁻ z in D, K (ψ z) ∂μ) := by
      rw [← lintegral_indicator hD]
      congr 1
      refine lintegral_congr fun z => ?_
      by_cases hz : z.1 ∈ softRestDomain a
      · rw [indicator_of_mem (show z ∈ D from ⟨hz, mem_univ _⟩), softRestDensity, ite_eq_left hz]
        change _ = occupationLogMassWeight ϑ (ψ z) * G (occupationLogMassShell ϑ (ψ z))
        rw [hchart]
        rfl
      · rw [indicator_of_notMem (show z ∉ D from fun h => hz h.1), softRestDensity, ite_eq_right hz]
        simp
    _ = ∫⁻ z, K (ψ z) ∂c • μ.restrict D := by rw [lintegral_smul_measure]; rfl
    _ = ∫⁻ z, K z ∂occupationLogMassProduct 1 := hψ.lintegral_comp hK
    _ = ∫⁻ p, G p ∂occupationPacketMeasure 1 := lintegral_occupationLogMassProduct_shell ϑ 1 hG
    _ = c * ∫⁻ p, F p ∂occupationPacketMeasure 1 := by
      rw [lintegral_softRest_packet_scale (pow_pos ha 5) hG]
      congr 1
      exact lintegral_congr fun p => congrArg F (softRestScaleLeg_inv (pow_ne_zero 5 ha.ne') p)

private theorem softRestLab_zero_snoc (ϑ : Cutoff) (v k : Space3) (u : Angle) (y : ℝ) :
    softRestLab ϑ 0 ((v, k, u), y) = Fin.snoc
      (shellAt (boostedRestPair (1, 0) u) (massAt ϑ y) (momentumAt ϑ v y))
      (momentumMap (pairBoost (momentumAt ϑ v y) (momentumAt_future ϑ v y)) (massAt ϑ y • k)) := by
  unfold softRestLab
  rw [show softRestLabShape 0 (v, k, u) = Fin.snoc (boostedRestPair (1, 0) u) k by
    simp [softRestLabShape, nullVec]]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [shellAt, Fin.snoc_last, momentumMap, nullVec_smul_nonneg (massAt_pos ϑ y).le]
    rfl
  · simp only [shellAt, Fin.snoc_castSucc]

private theorem softRestDensity_zero (ϑ : Cutoff) (z : SoftRestBase × ℝ) :
    softRestDensity ϑ 0 z = halfDensity 3 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 := by
  have hz : z.1 ∈ softRestDomain 0 := by
    simp [softRestDomain, AnnularFrame.tripleLastLegDomain]
  rw [softRestDensity, ite_eq_left hz]

private theorem lintegral_softRestBase_order {C : SoftRestBase × ℝ → ℝ≥0∞} (hC : Measurable C) :
    (∫⁻ z, C z ∂softRestBaseMeasure.prod (volume : Measure ℝ)) =
      ∫⁻ v : Space3, ∫⁻ y : ℝ, ∫⁻ u : Angle, ∫⁻ k : Space3,
        C ((v, k, u), y) ∂occupationLegMeasure ∂phaseTwo := by
  have hC' : Measurable (fun b : SoftRestBase => ∫⁻ y : ℝ, C (b, y)) := hC.lintegral_prod_right'
  rw [softRestBaseMeasure, lintegral_prod _ hC.aemeasurable, lintegral_prod _ hC'.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hCv : Measurable (fun r : (Space3 × Angle) × ℝ => C ((v, r.1), r.2)) :=
    hC.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [← lintegral_prod _ hCv.aemeasurable, lintegral_prod_symm' _ hCv]
  refine lintegral_congr fun y => ?_
  have hCvy : Measurable (fun r : Space3 × Angle => C ((v, r), y)) :=
    hC.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  rw [lintegral_prod_symm' _ hCvy]

private theorem lintegral_softRestLab_zero_leg (ϑ : Cutoff) (v : Space3) (y : ℝ) (u : Angle)
    {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k : Space3, ENNReal.ofReal (softRestDensity ϑ 0 ((v, k, u), y) ^ 2) *
        F (softRestLab ϑ 0 ((v, k, u), y)) ∂occupationLegMeasure) =
      ENNReal.ofReal (halfDensity 2 (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2) *
        ∫⁻ k, F (Fin.snoc
          (shellAt (boostedRestPair (1, 0) u) (massAt ϑ y) (momentumAt ϑ v y)) k)
          ∂occupationLegMeasure := by
  let m := massAt ϑ y
  let P := momentumAt ϑ v y
  let L := pairBoost P (momentumAt_future ϑ v y)
  let w := ENNReal.ofReal (halfDensity 2 m P.1 ^ 2)
  let J (k : Space3) := F (Fin.snoc (shellAt (boostedRestPair (1, 0) u) m P) k)
  have hJ : Measurable J :=
    (hF.comp (measurable_shell_snoc 2)).comp (measurable_const.prodMk measurable_id)
  have hJL : Measurable (fun k => J (momentumMap L k)) :=
    hJ.comp (continuous_momentumMap L).measurable
  have hJscale := (lintegral_radialLegMeasure_lorentz L hJ).trans
    (lintegral_radialLegMeasure_dilate (massAt_pos ϑ y) hJL)
  have hweight : ENNReal.ofReal (halfDensity 3 m P.1 ^ 2) = w * ENNReal.ofReal (m^2) := by
    have hh : halfDensity 3 m P.1 = m * halfDensity 2 m P.1 := by simp [halfDensity]
    rw [hh, mul_pow, ENNReal.ofReal_mul (sq_nonneg m), mul_comm]
  have hscaled : Measurable (fun k => J (momentumMap L (m • k))) :=
    hJL.comp (measurable_const_smul m)
  calc
    _ = ∫⁻ k, (w * ENNReal.ofReal (m^2)) * J (momentumMap L (m • k)) ∂occupationLegMeasure := by
      refine lintegral_congr fun k => ?_
      rw [softRestDensity_zero, softRestLab_zero_snoc]
      change ENNReal.ofReal (halfDensity 3 m P.1 ^ 2) * J (momentumMap L (m • k)) = _
      rw [hweight]
    _ = w * (ENNReal.ofReal (m^2) *
        ∫⁻ k, J (momentumMap L (m • k)) ∂occupationLegMeasure) := by
      rw [lintegral_const_mul'' _ hscaled.aemeasurable, mul_assoc]
    _ = _ := congrArg (w * ·) hJscale.symm

private theorem lintegral_softRest_unitPair {G : Shell 2 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ u : Angle, G (boostedRestPair (1, 0) u) ∂phaseTwo) =
      ∫⁻ q, G q ∂occupationRestMeasure 0 := by
  have hzero : (1, 0) ∈ futureCone := by simp [futureCone]
  rw [lintegral_occupationRestMeasure 0 hG]
  simp only [occupationFibreIntegral, hzero, ite_true]

private theorem lintegral_softRestLab_zero_fibre (ϑ : Cutoff) (v : Space3) (y : ℝ)
    {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u : Angle, ∫⁻ k : Space3, ENNReal.ofReal (softRestDensity ϑ 0 ((v, k, u), y) ^ 2) *
        F (softRestLab ϑ 0 ((v, k, u), y)) ∂occupationLegMeasure ∂phaseTwo) =
      ENNReal.ofReal (halfDensity 2 (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2) *
        ∫⁻ q : Shell 2, ∫⁻ k : Space3,
          F (Fin.snoc (shellAt q (massAt ϑ y) (momentumAt ϑ v y)) k)
          ∂occupationLegMeasure ∂occupationRestMeasure 0 := by
  let m := massAt ϑ y
  let P := momentumAt ϑ v y
  let w := ENNReal.ofReal (halfDensity 2 m P.1 ^ 2)
  let G (q : Shell 2) := ∫⁻ k, F (Fin.snoc (shellAt q m P) k) ∂occupationLegMeasure
  have hqp : Measurable (fun z : Shell 2 × Space3 => (shellAt z.1 m P, z.2)) :=
    ((measurable_shellAt_fixed m P).comp measurable_fst).prodMk measurable_snd
  have htest : Measurable (fun z : Shell 2 × Space3 => F (Fin.snoc (shellAt z.1 m P) z.2)) :=
    (hF.comp (measurable_shell_snoc 2)).comp hqp
  have hG : Measurable G := htest.lintegral_prod_right'
  calc
    _ = ∫⁻ u : Angle, w * G (boostedRestPair (1, 0) u) ∂phaseTwo :=
      lintegral_congr fun u => lintegral_softRestLab_zero_leg ϑ v y u hF
    _ = w * ∫⁻ u : Angle, G (boostedRestPair (1, 0) u) ∂phaseTwo :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (w * ·) (lintegral_softRest_unitPair hG)

private theorem lintegral_softRestLab_zero (ϑ : Cutoff)
    {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (softRestDensity ϑ 0 z ^ 2) * F (softRestLab ϑ 0 z)
      ∂softRestBaseMeasure.prod (volume : Measure ℝ)) =
      ∫⁻ p, F p ∂occupationPacketMeasure 1 := by
  let C (z : SoftRestBase × ℝ) :=
    ENNReal.ofReal (softRestDensity ϑ 0 z ^ 2) * F (softRestLab ϑ 0 z)
  let G (q : Shell 2) := ∫⁻ k, F (Fin.snoc q k) ∂occupationLegMeasure
  have hw₀ : Measurable (fun z => ENNReal.ofReal (softRestDensity ϑ 0 z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_softRestDensity ϑ 0).pow_const 2)
  have hC : Measurable C := hw₀.mul (hF.comp (measurable_softRestLab ϑ 0))
  have hG : Measurable G := (hF.comp (measurable_shell_snoc 2)).lintegral_prod_right'
  calc
    _ = ∫⁻ v : Space3, ∫⁻ y : ℝ, ∫⁻ u : Angle, ∫⁻ k : Space3,
        C ((v, k, u), y) ∂occupationLegMeasure ∂phaseTwo := lintegral_softRestBase_order hC
    _ = ∫⁻ v : Space3, ∫⁻ y : ℝ, ENNReal.ofReal (halfDensity 2 (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2) *
        ∫⁻ q : Shell 2, G (shellAt q (massAt ϑ y) (momentumAt ϑ v y)) ∂occupationRestMeasure 0 :=
      lintegral_congr fun v => lintegral_congr fun y => lintegral_softRestLab_zero_fibre ϑ v y hF
    _ = ∫⁻ q, G q ∂occupationPacketMeasure 0 :=
      (lintegral_occupationPacketMeasure_logMass ϑ 0 hG).symm
    _ = _ := (lintegral_softRest_packet_snoc hF).symm

/-- The weighted zoom chart gives the physical occupation-packet measure at every nonnegative zoom. -/
theorem softRestLab_preserving (ϑ : Cutoff) {a : ℝ} (ha : 0 ≤ a) :
    MeasurePreserving (softRestLab ϑ a)
      ((softRestBaseMeasure.prod (volume : Measure ℝ)).withDensity
        (fun z => ENNReal.ofReal (softRestDensity ϑ a z ^ 2)))
      (occupationPacketMeasure 1) := by
  have hm := measurable_softRestLab ϑ a
  have hw : Measurable (fun z => ENNReal.ofReal (softRestDensity ϑ a z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_softRestDensity ϑ a).pow_const 2)
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have hFm : Measurable (fun z => F (softRestLab ϑ a z)) := hF.comp hm
  rw [lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ hw hFm]
  rcases ha.eq_or_lt with rfl | hpos
  · exact lintegral_softRestLab_zero ϑ hF
  · exact lintegral_softRestLab_pos ϑ hpos hF

end QG.Scalar.Scattering
