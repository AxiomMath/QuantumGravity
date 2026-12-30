import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkColumn
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSpin
import QG.Scalar.Scattering.Shifts.HardShiftComplexEntry

/-! The one-spectator marked column in fixed Cartesian spin coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift Boson.TensorTests

open private measurable_shiftIncoming measurable_shiftGuard from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private measurable_hardShiftMarkedFactor measurable_hardShiftSoft from QG.Scalar.Scattering.Shifts.HardShiftMarkedLimit
open private measurableSet_hardShiftCut from QG.Scalar.Scattering.Shifts.HardShiftMarkedBound
open private hardShiftRowMeasure_eq_withDensity from QG.Scalar.Scattering.Shifts.HardShiftSampleBound
open private spinProduct_fix from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private fieldJoinAppend from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

local instance softMarkColumnOneAngleFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance softMarkColumnOneSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

def softMarkSlot (c : Constants) (y : Shell 4) : Shell 3 :=
  c.hbar • (![y 0,y 1,y 2] : Shell 3)

def softMarkLegs (c : Constants) (y : Shell 4) (i : Fin 2) (z : Sample) : Shell 3 :=
  Fin.snoc (c.hbar⁻¹ • incoming c (softMarkSlot c y) i z.1 z.2) (y 3)

def softMarkEntryFactor (c : Constants) (B t : ℝ) (k : Shell 3)
    (i : Fin 2) (l : Spins 4) (h : Spins 2) (z : Sample) : ℂ :=
  if massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k z ∧ future (shifted c k i z.1) then
    ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ) *
      (soft k i (l 2) : ℂ) / (jac c k : ℂ) *
        (hardShiftFreePhase c t k i z * (softMarkSpin c k i (![l 0,l 1]) h z *
          (jac c (incoming c k i z.1 z.2) : ℂ)))
  else 0

theorem measurable_softMarkEntryFactor (c : Constants) (B t : ℝ) (i : Fin 2) (l : Spins 4)
    (h : Spins 2) : Measurable (fun v : Shell 3 × Sample =>
      softMarkEntryFactor c B t v.1 i l h v.2) := by
  have hj {n : ℕ} : Measurable (fun p : Shell n => (jac c p : ℂ)) := by
    unfold jac
    fun_prop
  have hGuard : MeasurableSet {z : Shell 3 × Sample |
      massShell z.1 ∧ hardShiftMask c B (arguments z.1) ≠ 0 ∧ energy z.1 ≤ c.mass ∧
        activeSample z.1 z.2 ∧ future (shifted c z.1 i z.2.1)} := by
    have h := ((measurableSet_hardShiftCut c B c.mass).preimage measurable_fst).inter
      (measurable_shiftGuard c i)
    convert h using 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
  have hSoft := Complex.continuous_ofReal.measurable.comp ((measurable_hardShiftSoft i (l 2)).comp
    (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3)))
  have hOut := (((measurable_hardShiftMarkedFactor c B).comp measurable_fst).mul hSoft).div
    (hj.comp measurable_fst)
  have hIn := (measurable_hardShiftFreePhase c t i).mul
    ((measurable_softMarkSpin c i (![l 0,l 1]) h).mul (hj.comp (measurable_shiftIncoming c i)))
  exact (hOut.mul hIn).piecewise hGuard measurable_const

private def softMarkColumnOneProjection (c : Constants) (V : Sector 3) (b : Spins 1)
    (k : Shell 1) (p : Shell 2) : Spins 2 → ℂ :=
  spinProduct (fun m a d => screenCoordinate a (p m) d)
    (fun h => (jac c p : ℂ) * V (Fin.append (c.hbar⁻¹ • p) k) (Fin.append h b))

private theorem softMarkColumnOneProjection_measurable (c : Constants) {V : Sector 3}
    (hV : ∀ a, Measurable (fun y => V y a)) (b : Spins 1) (s : Spins 2) :
    Measurable (fun z : Shell 1 × Shell 2 => softMarkColumnOneProjection c V b z.1 z.2 s) := by
  have hA : Measurable (fun z : Shell 1 × Shell 2 => Fin.append (c.hbar⁻¹ • z.2) z.1) :=
    (append_swap_volume_preserving 2 1).measurable.comp
      (measurable_fst.prodMk ((measurable_const_smul c.hbar⁻¹).comp measurable_snd))
  have hJ : Measurable (fun z : Shell 1 × Shell 2 => (jac c z.2 : ℂ)) := by
    unfold jac
    fun_prop
  unfold softMarkColumnOneProjection spinProduct
  exact Finset.measurable_sum _ fun h _ =>
    (Finset.measurable_prod _ fun m _ => (measurable_screenCoordinate (h m) (s m)).comp
      ((measurable_pi_apply m).comp measurable_snd)).mul
        (hJ.mul ((hV (Fin.append h b)).comp hA))

private theorem softMarkColumnOneProjection_ae {c : Constants} {x : Realized c}
    (u : x.H.E) {V : Sector 3} (hV : x.F.wave 3 u =ᵐ[volume] V) (b : Spins 1) :
    ∀ᵐ k : Shell 1 ∂volume,
      spectator (r := 2) x u k b =ᵐ[volume] softMarkColumnOneProjection c V b k := by
  obtain ⟨U, _, hU, hEU⟩ := exists_hardShiftSpectator_representative 1 u b
  filter_upwards [hEU, ae_wave_append_dilate c (r := 2) (n := 1) hV] with k hk hV'
  filter_upwards [hk, hV', ae_shell_massShell c (by decide : 2 ≤ 2)] with p hp hVp hn
  have hraw : (fun h : Spins 2 => (jac c p : ℂ) * V (Fin.append (c.hbar⁻¹ • p) k)
      (Fin.append h b)) = spectator (r := 2) x u k b p := by
    funext h
    change _ = (jac c p : ℂ) * x.F.wave 3 u (Fin.append (c.hbar⁻¹ • p) k) (Fin.append h b)
    rw [hVp]
  unfold softMarkColumnOneProjection
  rw [hraw, hp]
  symm
  apply spinProduct_fix _ (hU k p)
  intro m f hf
  funext d
  have h := congrFun (Geometry.radialMeshFibreProjection_eq_of_screen (hn.1 m) hf) d
  simpa only [spinAction, Geometry.radialMeshFibreProjection, mul_comm] using h

private theorem softMarkSlot_append (c : Constants) (p : Shell 3) (k : Shell 1) :
    softMarkSlot c (Fin.append p k) = c.hbar • p := by
  unfold softMarkSlot
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem softMarkLegs_append (c : Constants) (p : Shell 3) (k : Shell 1)
    (i : Fin 2) (z : Sample) :
    softMarkLegs c (Fin.append p k) i z =
      Fin.append (c.hbar⁻¹ • incoming c (c.hbar • p) i z.1 z.2) k := by
  rw [softMarkLegs, softMarkSlot_append]
  funext j
  fin_cases j <;> rfl

private def softMarkColumnOneTerm (c : Constants) (B t : ℝ) (V : Sector 3)
    (y : Shell 4) (l : Spins 4) (w : ℂ) (i : Fin 2) (h : Spins 2) (z : Sample) : ℂ :=
  w * (softMarkEntryFactor c B t (softMarkSlot c y) i l h z *
    V (softMarkLegs c y i z) ![h 0,h 1,l 3])

private theorem softMarkColumnOne_row (c : Constants) (t : ℝ) (k : Shell 3)
    (i : Fin 2) (a : Spins 2) (U : Sector 2) :
    (∫ z, hardShiftFreePhase c t k i z * sample c k i a U z ∂sampleMeasure) =
      ∫ z, hardShiftFreePhase c t k i z * hardShiftBareSample c k i a U z ∂hardShiftRowMeasure k := by
  have hW : Measurable (fun z => (hardShiftRowWeight k z).toNNReal) :=
    (measurable_hardShiftRowWeight k).real_toNNReal
  rw [hardShiftRowMeasure_eq_withDensity, integral_withDensity_eq_integral_smul hW]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [NNReal.smul_def, Complex.real_smul,
    Real.coe_toNNReal _ (hardShiftRowWeight_nonneg k z), hardShiftSample_eq_bare, mul_left_comm]

set_option maxHeartbeats 900000 in
private theorem softMarkColumnOne_pointwise (c : Constants) (B t : ℝ) (V : Sector 3)
    (p : Shell 3) (r : Shell 1) (l : Spins 4) (w : ℂ) :
    let y := Fin.append p r
    let F := softMarkColumnOneTerm c B t V y l w
    (∀ i h, Integrable (F i h) (hardShiftRowMeasure (softMarkSlot c y))) →
    w * cartesian c (hardShiftFreeMarked c B c.mass t
      (softMarkColumnOneProjection c V ![l 3] r)) p ![l 0,l 1,l 2] =
      ∑ i : Fin 2, ∑ h : Spins 2, ∫ z, F i h z ∂hardShiftRowMeasure (softMarkSlot c y) := by
  intro y F hF
  let k := c.hbar • p
  have hk : softMarkSlot c y = k := softMarkSlot_append c p r
  rw [hk] at hF ⊢
  let a : Spins 2 := ![l 0,l 1]
  let U := softMarkColumnOneProjection c V (![l 3] : Spins 1) r
  have ha : (fun m : Fin 2 => (![l 0,l 1,l 2] : Spins 3) m.castSucc) = a := by
    funext m
    fin_cases m <;> rfl
  let C : ℂ := ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ)
  let D (i : Fin 2) : ℂ := w * (C * (soft k i (l 2) : ℂ) / (jac c k : ℂ))
  let L (i : Fin 2) (z : Sample) := hardShiftFreePhase c t k i z * hardShiftBareSample c k i a U z
  by_cases hc : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass
  · have hTerm (i : Fin 2) (z : Sample) : D i * L i z = ∑ h, F i h z := by
      by_cases hz : activeSample k z ∧ future (shifted c k i z.1)
      · have hz' : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
            activeSample k z ∧ future (shifted c k i z.1) := ⟨hc.1,hc.2.1,hc.2.2,hz.1,hz.2⟩
        let q := incoming c k i z.1 z.2
        have hSpin :
            (∑ s : Spins 2, ((∏ m : Fin 2, spinEntry c k i m z.1 z.2 (s m) (a m) : ℝ) : ℂ) *
              U q s) = ∑ h : Spins 2, softMarkSpin c k i a h z *
                ((jac c q : ℂ) * V (Fin.append (c.hbar⁻¹ • q) r) ![h 0,h 1,l 3]) := by
          simp only [U, softMarkColumnOneProjection, spinProduct, softMarkSpin,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro h _
          apply Finset.sum_congr rfl
          intro s _
          have hh : Fin.append h (![l 3] : Spins 1) = (![h 0,h 1,l 3] : Spins 3) := by
            funext m; fin_cases m <;> rfl
          rw [hh]
        have hL : L i z = hardShiftFreePhase c t k i z *
            ∑ h : Spins 2, softMarkSpin c k i a h z *
              ((jac c q : ℂ) * V (Fin.append (c.hbar⁻¹ • q) r) ![h 0,h 1,l 3]) := by
          dsimp only [L]
          rw [hardShiftBareSample, ite_eq_left hz]
          exact congrArg (hardShiftFreePhase c t k i z * ·) hSpin
        rw [hL]
        simp only [F, softMarkColumnOneTerm, hk, softMarkEntryFactor, ite_eq_left hz',
          y, softMarkLegs_append, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        change _ = w * (C * (soft k i (l 2) : ℂ) / (jac c k : ℂ) *
          (hardShiftFreePhase c t k i z * (softMarkSpin c k i a h z * (jac c q : ℂ))) *
            V (Fin.append (c.hbar⁻¹ • q) r) ![h 0,h 1,l 3])
        unfold D
        ring
      · have hz' : ¬ (massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
            activeSample k z ∧ future (shifted c k i z.1)) := fun h => hz h.2.2.2
        simp only [L, hardShiftBareSample, ite_eq_right hz, mul_zero, F, softMarkColumnOneTerm, hk,
          softMarkEntryFactor, ite_eq_right hz', zero_mul, Finset.sum_const_zero]
    have hSum (i : Fin 2) : D i * (∫ z, L i z ∂hardShiftRowMeasure k) =
        ∑ h : Spins 2, ∫ z, F i h z ∂hardShiftRowMeasure k := by
      rw [← integral_const_mul, ← integral_finsetSum _ (fun h _ => hF i h)]
      exact integral_congr_ae (.of_forall (hTerm i))
    calc
      _ = ∑ i : Fin 2, D i * ∫ z, L i z ∂hardShiftRowMeasure k := by
        change w * (hardShiftFreeMarked c B c.mass t U k ![l 0,l 1,l 2] / (jac c k : ℂ)) = _
        simp only [hardShiftFreeMarked, ite_eq_left hc, ha, softMarkColumnOne_row]
        change w * (C * (∑ i : Fin 2, (soft k i (l 2) : ℂ) *
          ∫ z, L i z ∂hardShiftRowMeasure k) / (jac c k : ℂ)) = _
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change w * (C * ((soft k i (l 2) : ℂ) * (∫ z, L i z ∂hardShiftRowMeasure k)) /
          (jac c k : ℂ)) = _
        unfold D
        ring
      _ = _ := Finset.sum_congr rfl fun i _ => hSum i
  · have hf0 (i : Fin 2) (h : Spins 2) (z : Sample) : F i h z = 0 := by
      have hc' : ¬ (massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
            activeSample k z ∧ future (shifted c k i z.1)) := fun H => hc ⟨H.1,H.2.1,H.2.2.1⟩
      simp only [F, softMarkColumnOneTerm, hk, softMarkEntryFactor, ite_eq_right hc', zero_mul, mul_zero]
    change w * (hardShiftFreeMarked c B c.mass t U k ![l 0,l 1,l 2] / (jac c k : ℂ)) = _
    simp only [hardShiftFreeMarked, ite_eq_right hc, zero_div, mul_zero, hf0, integral_zero,
      Finset.sum_const_zero]

set_option maxHeartbeats 900000 in
/-- A measurable Cartesian null set is avoided by the guarded samples for
jointly almost every spectator and outgoing shell. -/
private theorem softMarkColumnOne_avoid {c : Constants} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {E : Set (Shell 3)} (hE : MeasurableSet E) (hE₀ : volume E = 0) :
    ∀ᵐ y : Shell 1 × Shell 3 ∂volume, ∀ i : Fin 2, ∀ᵐ z ∂sampleMeasure,
      (massShell (c.hbar • y.2) ∧ hardShiftMask c B (arguments (c.hbar • y.2)) ≠ 0 ∧
        energy (c.hbar • y.2) ≤ c.mass) →
      (activeSample (c.hbar • y.2) z ∧ future (shifted c (c.hbar • y.2) i z.1)) →
      Fin.append (c.hbar⁻¹ • incoming c (c.hbar • y.2) i z.1 z.2) y.1 ∉ E := by
  have hNo : ∀ᵐ x : Shell 3 ∂volume, x ∉ E := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hE₀
  have hOut := (append_swap_volume_preserving 2 1).quasiMeasurePreserving.ae hNo
  have hSec : ∀ᵐ r : Shell 1 ∂volume,
      sectorMeasure 2 {p : Shell 2 | Fin.append (c.hbar⁻¹ • p) r ∈ E} = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hOut] with r hr
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
      (inv_ne_zero c.quantum.ne')).ae hr
    have he' : ∀ᵐ p ∂sectorMeasure 2, Fin.append (c.hbar⁻¹ • p) r ∉ E :=
      (withDensity_absolutelyContinuous _ _).ae_le h
    simpa only [ae_iff, not_not] using he'
  rw [ae_all_iff]
  intro i
  let P := Shell 1 × Shell 3
  let k (y : P) := c.hbar • y.2
  let chart (v : P × Sample) := (k v.1, v.2)
  have hChart : Measurable chart :=
    (((measurable_const_smul c.hbar).comp measurable_snd).comp measurable_fst).prodMk measurable_snd
  let A (v : P × Sample) :=
    Fin.append (c.hbar⁻¹ • incoming c (k v.1) i v.2.1 v.2.2) v.1.1
  have hA : Measurable A := (append_swap_volume_preserving 2 1).measurable.comp
    (measurable_fst.fst.prodMk ((measurable_const_smul c.hbar⁻¹).comp
      ((measurable_shiftIncoming c i).comp hChart)))
  let bad : Set (P × Sample) := {v |
    (massShell (k v.1) ∧ hardShiftMask c B (arguments (k v.1)) ≠ 0 ∧ energy (k v.1) ≤ c.mass) ∧
      (activeSample (k v.1) v.2 ∧ future (shifted c (k v.1) i v.2.1)) ∧ A v ∈ E}
  have hbad : MeasurableSet bad :=
    ((measurableSet_hardShiftCut c B c.mass).preimage hChart.fst).inter
      (((measurable_shiftGuard c i).preimage hChart).inter (hE.preimage hA))
  have hM : MeasurableSet {y : P | sampleMeasure (Prod.mk y ⁻¹' bad) = 0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hbad) measurable_const
  have hNull : ∀ᵐ y : P ∂volume, sampleMeasure (Prod.mk y ⁻¹' bad) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    filter_upwards [hSec] with r hr
    have hPull := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3))
      c.quantum.ne').ae (hardShiftMask_pullNull c hB hb _ hr i)
    filter_upwards [hPull] with p hp
    have havoid : ∀ᵐ z ∂sampleMeasure, z ∉ Prod.mk (r,p) ⁻¹' bad := by
      by_cases hc : massShell (k (r,p)) ∧
          hardShiftMask c B (arguments (k (r,p))) ≠ 0 ∧ energy (k (r,p)) ≤ c.mass
      · filter_upwards [hp hc.1 hc.2.1] with z hz
        intro h
        exact hz h.2.1.1 h.2.2
      · exact .of_forall fun _ h => hc h.1
    simpa only [ae_iff, not_not, ofPred_mem_eq] using havoid
  filter_upwards [hNull] with y hy
  change sampleMeasure (Prod.mk y ⁻¹' bad) = 0 at hy
  have havoid : ∀ᵐ z ∂sampleMeasure, z ∉ Prod.mk y ⁻¹' bad := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hy
  exact havoid.mono fun z h hc hz hE' => h ⟨hc,hz,hE'⟩

set_option maxHeartbeats 1300000 in
/-- The one-spectator column is a sum of the fixed-spin row integrals whenever
the fully weighted entries are integrable. -/
theorem softMark_column_one {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (t : ℝ) (u : x.H.E)
    (V : Sector 3) (hv : x.F.wave 3 u =ᵐ[volume] V) :
    ∃ Y : Sector 4, FastTreeL2 Y ∧
      (∀ v, softMarkRaised x B t 1 u v = (Canonical.RadialForms.coefficient 2 3 1 : ℂ) *
        ((Real.sqrt 3 : ℂ) * sectorInner (x.F.wave 4 v) Y)) ∧
      ∀ l : Spins 4, ∀ᵐ y : Shell 4 ∂volume, ∀ w : ℂ,
        let k := softMarkSlot c y
        let F (i : Fin 2) (h : Spins 2) (z : Sample) :=
          w * (softMarkEntryFactor c B t k i l h z *
            V (softMarkLegs c y i z) ![h 0,h 1,l 3])
        (∀ i h, Integrable (F i h) (hardShiftRowMeasure k)) →
        w * Y y l = ∑ i : Fin 2, ∑ h : Spins 2, ∫ z, F i h z ∂hardShiftRowMeasure k := by
  obtain ⟨Y, hY, hForm, hSection⟩ := softMark_column hB hb t 1 u
  obtain ⟨V₀, hV₀, _, hWV₀⟩ := exists_measurable_symmetric_representative (x.F.valid 3 u)
  obtain ⟨E, hE, hEm, hE₀⟩ := exists_measurable_superset_of_null (ae_iff.mp (hv.symm.trans hWV₀))
  refine ⟨Y,hY,hForm,fun l => ?_⟩
  let b : Spins 1 := ![l 3]
  let a : Spins 3 := ![l 0,l 1,l 2]
  have hl : Fin.append a b = l := by
    funext j
    fin_cases j <;> rfl
  let e : (Shell 1 × Shell 3) ≃ᵐ Shell 4 :=
    MeasurableEquiv.prodComm.trans (fieldJoinAppend 3 1)
  have he : MeasurePreserving e volume volume := append_swap_volume_preserving 3 1
  let U := softMarkColumnOneProjection c V₀ b
  let R (z : Shell 1 × Shell 3) :=
    cartesian c (hardShiftFreeMarked c B c.mass t (U z.1)) z.2 a
  have hR : Measurable R := by
    have hmk : Measurable (fun z : Shell 1 × Shell 3 => (z.1,c.hbar • z.2)) :=
      measurable_fst.prodMk ((measurable_const_smul c.hbar).comp measurable_snd)
    have hJ : Measurable (fun k : Shell 3 => (jac c k : ℂ)) := by
      unfold jac
      fun_prop
    have h := measurable_hardShiftFreeMarked_joint c B c.mass t
      (u := U) (softMarkColumnOneProjection_measurable c hV₀ b) a
    exact (h.comp hmk).div (hJ.comp hmk.snd)
  have hSlice : ∀ᵐ r : Shell 1 ∂volume, ∀ᵐ p : Shell 3 ∂volume,
      Y (e (r,p)) l = R (r,p) := by
    filter_upwards [hSection b U (softMarkColumnOneProjection_ae u hWV₀ b)] with r hr
    filter_upwards [hr] with p hp
    exact hl ▸ hp a
  have hYMeas := (hY l).aestronglyMeasurable
  let g := hYMeas.mk (fun y => Y y l)
  have hMg : Measurable g := hYMeas.measurable_mk
  have hg : ∀ᵐ z : Shell 1 × Shell 3 ∂volume, Y (e z) l = g (e z) :=
    he.quasiMeasurePreserving.ae hYMeas.ae_eq_mk
  have hgr : ∀ᵐ z : Shell 1 × Shell 3 ∂volume, g (e z) = R z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hMg.comp he.measurable) hR)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hg, hSlice] with r hrg hr
    filter_upwards [hrg, hr] with p hpg hp
    exact hpg.symm.trans hp
  let P (y : Shell 4) : Prop :=
    ∀ w : ℂ,
      let k := softMarkSlot c y
      let F := softMarkColumnOneTerm c B t V y l w
      (∀ i h, Integrable (F i h) (hardShiftRowMeasure k)) →
      w * Y y l = ∑ i : Fin 2, ∑ h : Spins 2, ∫ z, F i h z ∂hardShiftRowMeasure k
  have hP : ∀ᵐ z : Shell 1 × Shell 3 ∂volume, P (e z) := by
    filter_upwards [hg, hgr, softMarkColumnOne_avoid hB hb hEm hE₀] with z hz hzr hAvoid
    intro w Fk F hF
    let F₀ := softMarkColumnOneTerm c B t V₀ (e z) l w
    have hk : Fk = c.hbar • z.2 := softMarkSlot_append c z.2 z.1
    have hEq (i : Fin 2) (h : Spins 2) : F i h =ᵐ[hardShiftRowMeasure Fk] F₀ i h := by
      have hAC : hardShiftRowMeasure Fk ≪ sampleMeasure := by
        rw [hardShiftRowMeasure_eq_withDensity]
        exact withDensity_absolutelyContinuous _ _
      filter_upwards [hAC.ae_le (hAvoid i)] with s hs
      by_cases hgood : massShell Fk ∧ hardShiftMask c B (arguments Fk) ≠ 0 ∧
          energy Fk ≤ c.mass ∧ activeSample Fk s ∧ future (shifted c Fk i s.1)
      · have hout : softMarkLegs c (e z) i s ∉ E := by
          rw [show e z = Fin.append z.2 z.1 from rfl, softMarkLegs_append]
          rw [← hk] at hs ⊢
          exact hs ⟨hgood.1,hgood.2.1,hgood.2.2.1⟩ hgood.2.2.2
        have hVV : V (softMarkLegs c (e z) i s) = V₀ (softMarkLegs c (e z) i s) :=
          not_ne_iff.mp fun hn => hout (hE hn)
        change _ * (_ * V _ _) = _ * (_ * V₀ _ _)
        rw [hVV]
      · change w * (softMarkEntryFactor c B t Fk i l h s * V _ _) =
          w * (softMarkEntryFactor c B t Fk i l h s * V₀ _ _)
        simp only [softMarkEntryFactor, ite_eq_right hgood, zero_mul, mul_zero]
    have hF₀ (i : Fin 2) (h : Spins 2) : Integrable (F₀ i h) (hardShiftRowMeasure Fk) :=
      (hF i h).congr (hEq i h)
    rw [hz.trans hzr]
    refine (softMarkColumnOne_pointwise c B t V₀ z.2 z.1 l w hF₀).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro h _
    exact (integral_congr_ae (hEq i h)).symm
  change ∀ᵐ y ∂volume, P y
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hP] with y hy
  rw [MeasurableEquiv.apply_symm_apply] at hy
  exact hy

end QG.Scalar.Scattering
