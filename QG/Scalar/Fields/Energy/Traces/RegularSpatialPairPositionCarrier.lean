import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
import QG.Scalar.Fields.Energy.Traces.RegularCoherentPhysical
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The translated physical column is continuous before taking its spatial square norm. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped Topology ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal Recognition

open private regularPairCutWave regularPairWide regularSector_tail regularSector_mass_sum
  regularSector_mass_nonneg
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private regularCutPairSector_eq from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
open private regularPairContract_rows regularPairContract_ae
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

private def regularPairPhase (y : Space3) (a : Modes 2) : ℂ :=
  cis (-⟪a.1 0 + a.1 1, y⟫_ℝ)

private theorem regularPairPhase_norm (y : Space3) (a : Modes 2) :
    ‖regularPairPhase y a‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem regularPairPhase_meas (y : Space3) : Measurable (regularPairPhase y) := by
  have h (i : Fin 2) : Measurable (fun a : Modes 2 => a.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hm : Measurable (fun a : Modes 2 => -⟪a.1 0 + a.1 1, y⟫_ℝ) :=
    (((h 0).add (h 1)).inner measurable_const).neg
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm))

private theorem regularPairPhase_cont (a : Modes 2) : Continuous fun y => regularPairPhase y a :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).neg)))

private theorem regularPairPhase_memLp {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) (y : Space3) :
    MemLp (fun a => regularPairPhase y a * K a) 2 (dm 2) := by
  refine hK.norm.mono' ((regularPairPhase_meas y).aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
  exact ae_of_all _ fun a => by
    change ‖regularPairPhase y a * K a‖ ≤ ‖K a‖
    rw [norm_mul, regularPairPhase_norm, one_mul]

private def regularPairPhaseLp {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) (y : Space3) :
    RegularRemovedKernel :=
  (regularPairPhase_memLp hK y).toLp _

private theorem regularPairPhaseLp_cont {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) :
    Continuous (regularPairPhaseLp hK) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let F (y : Space3) (a : Modes 2) :=
    ‖regularPairPhase y a * K a - regularPairPhase z a * K a‖ ^ 2
  have hnorm (y : Space3) : ‖regularPairPhaseLp hK y - regularPairPhaseLp hK z‖ ^ 2 =
      ∫ a, F y a ∂dm 2 := by
    let w := regularPairPhaseLp hK y - regularPairPhaseLp hK z
    have hw := sqNorm (Lp.memLp w)
    rw [sqRepEq (Lp.memLp w), Lp.toLp_coeFn] at hw
    rw [hw]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (regularPairPhaseLp hK y) (regularPairPhaseLp hK z),
      (regularPairPhase_memLp hK y).coeFn_toLp, (regularPairPhase_memLp hK z).coeFn_toLp]
      with a ha hy hz
    rw [show w a = _ from ha, Pi.sub_apply,
      show regularPairPhaseLp hK y a = _ from hy,
      show regularPairPhaseLp hK z a = _ from hz]
  have hh : Tendsto (fun y => ∫ a, F y a ∂dm 2) (𝓝 z) (𝓝 (∫ a, F z a ∂dm 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => 4 * ‖K a‖ ^ 2)
      (Eventually.of_forall (fun y => ((regularPairPhase_memLp hK y).aestronglyMeasurable.sub
        (regularPairPhase_memLp hK z).aestronglyMeasurable).norm.pow 2))
      (Eventually.of_forall fun y => ae_of_all _ fun a => ?_)
      ((hK.integrable_norm_pow (by decide)).const_mul _) (ae_of_all _ fun a => ?_)
    · have h := norm_sub_le (regularPairPhase y a * K a) (regularPairPhase z a * K a)
      simp only [norm_mul, regularPairPhase_norm, one_mul] at h
      rw [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · exact ((((regularPairPhase_cont a).mul continuous_const).sub continuous_const).norm.pow 2).continuousAt
  have hz : (∫ a, F z a ∂dm 2) = 0 := by simp [F]
  rw [hz] at hh
  have h := (Real.continuous_sqrt.tendsto 0).comp hh
  change Tendsto (fun y => Real.sqrt (∫ a, F y a ∂dm 2)) (𝓝 z) (𝓝 (Real.sqrt 0)) at h
  simpa only [Real.sqrt_zero, ← hnorm, Real.sqrt_sq (norm_nonneg _)] using h

variable {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
  (j : ℕ) (wide : Plateau) {L : ℝ} (hL : 0 < L)

private def regularPairAtSpatial {f g : Amp} (hK : MemLp (regularPairProbe f g) 2 (dm 2))
    (v : H.E) (y : Space3) : H.E :=
  (((r j : ℂ) ^ 2)⁻¹) •
    regularPairPoint S c s j wide hL (regularPairPhaseLp hK y) v

private theorem regularPairAtSpatial_cont {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) (v : H.E) :
    Continuous (regularPairAtSpatial S c s j wide hL hK v) := by
  exact continuous_const.smul
    ((regularPairPointKernel S c s j wide hL v).continuous.comp (regularPairPhaseLp_cont hK))

private theorem regularPairAtSpatial_wave {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2))
    (hf : ∀ k a, k ∉ regularRemovalAnnulus c s j L → f k a = 0)
    (hg : ∀ k a, k ∉ regularRemovalAnnulus c s j L → g k a = 0)
    (v : H.E) (y : Space3) (n : ℕ) :
    S.wave n (regularPairAtSpatial S c s j wide hL hK v y) =ᵐ[volume]
      regularCutPairSector S c s j n wide f g v y := by
  let K := regularPairPhaseLp hK y
  let W := regularPairPoint S c s j wide hL K v
  filter_upwards [S.wave_smul n (((r j : ℂ) ^ 2)⁻¹) W,
    regularPairPoint_wave S c s j wide hL K v n] with q h₁ h₂
  change S.wave n ((((r j : ℂ) ^ 2)⁻¹) • W) q = _
  rw [h₁, Pi.smul_apply, show S.wave n W q = _ from h₂]
  funext p
  rw [regularCutPairSector_eq S c s j n wide f g v L hf hg y (q, p)]
  simp only [regularPairCutWave, regularPairContract, regularPairPosition,
    Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [(regularPairPhase_memLp hK y).coeFn_toLp] with a ha
  rw [show K a = _ from ha, regularPairPhase, mul_assoc]
  rfl

private theorem regularSpatialSeries {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {F : Y → E} (hF : AEStronglyMeasurable F μ)
    {b : ℕ → Y → ℝ} (hb : ∀ n, Integrable (b n) μ)
    (hb₀ : ∀ n y, 0 ≤ b n y) (hseries : ∀ y, HasSum (fun n => b n y) (‖F y‖ ^ 2))
    (hI : Summable fun n => ∫ y, b n y ∂μ) :
    MemLp F 2 μ ∧ (∫ y, ‖F y‖ ^ 2 ∂μ) = ∑' n, ∫ y, b n y ∂μ := by
  have hpos (n : ℕ) : 0 ≤ ∫ y, b n y ∂μ := integral_nonneg (hb₀ n)
  have hE : (∫⁻ y, ENNReal.ofReal (‖F y‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑' n, ∫ y, b n y ∂μ) := by
    simp_rw [← fun y => (hseries y).tsum_eq,
       ENNReal.ofReal_tsum_of_nonneg (fun n => hb₀ n _) (hseries _).summable]
    rw [lintegral_tsum (fun n => (hb n).aemeasurable.ennreal_ofReal),
      ENNReal.ofReal_tsum_of_nonneg hpos hI]
    exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hb n) (ae_of_all _ (hb₀ n))).symm
  have hi : Integrable (fun y => ‖F y‖ ^ 2) μ :=
    ⟨hF.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr
      (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hF).mpr hi, ?_⟩
  have he := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).trans hE
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg hpos)).mp he

private theorem regularPairAtSpatial_sq {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2))
    (hf : ∀ k a, k ∉ regularRemovalAnnulus c s j L → f k a = 0)
    (hg : ∀ k a, k ∉ regularRemovalAnnulus c s j L → g k a = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => regularPairProbe f g (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖regularPairProbe f g (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2)
    (v : H.E) :
    let A := regularPairAtSpatial S c s j wide hL hK v
    MemLp A 2 (volume : Measure Space3) ∧
      (∫ y, ‖A y‖ ^ 2) ≤ ((2 * Real.pi) ^ 3 * C ^ 2 * (2 * wide.edge j / L) ^ 2) * ‖v‖ ^ 2 := by
  let A := regularPairAtSpatial S c s j wide hL hK v
  let η := regularPairWide S c s j wide
  let D := (2 * Real.pi) ^ 3 * C ^ 2 * (2 * wide.edge j / L) ^ 2
  let e (n : ℕ) (y : Space3) := (sectorInner (S.wave n (A y)) (S.wave n (A y))).re
  let F (n : ℕ) (p : Modes n × Space3) :=
    ‖regularCutPairSector S c s j n wide f g v p.2 p.1.1 p.1.2‖ ^ 2
  have he (n : ℕ) (y : Space3) : e n y = ∫ x, F n (x, y) ∂dm n := by
    change (sectorInner (S.wave n (A y)) (S.wave n (A y))).re = _
    rw [← sector_integral_sq (S.valid n (A y))]
    apply integral_congr_ae
    have h := regularPairAtSpatial_wave S c s j wide hL hK hf hg v y n
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))).ae h] with x hx
    change ‖S.wave n (A y) x.1 x.2‖ ^ 2 =
      ‖regularCutPairSector S c s j n wide f g v y x.1 x.2‖ ^ 2
    rw [hx]
  have hF (n : ℕ) := regularCutPairSector_spatial_sq S c s j n wide f g v hL hf hg hK hC hKrow
  have hi (n : ℕ) : Integrable (F n) ((dm n).prod volume) :=
    (hF n).1.integrable_norm_pow (by decide)
  have heFun (n : ℕ) : e n = fun y => ∫ x, F n (x, y) ∂dm n := funext (he n)
  have heI (n : ℕ) : Integrable (e n) := by
    rw [heFun n]
    exact (hi n).integral_prod_right
  have he₀ (n : ℕ) (y : Space3) : 0 ≤ e n y := regularSector_mass_nonneg (S.valid n (A y))
  have hbound (n : ℕ) :
      (∫ y, e n y) ≤ D * (sectorInner (S.wave (2 + n) (η v)) (S.wave (2 + n) (η v))).re := by
    rw [heFun n, ← integral_prod_symm _ (hi n)]
    exact (hF n).2
  have ht := regularSector_tail S (η v)
  have hsum := (ht.1.mul_left D).of_nonneg_of_le
    (fun n => integral_nonneg (he₀ n)) hbound
  have hs := regularSpatialSeries (regularPairAtSpatial_cont S c s j wide hL hK v).aestronglyMeasurable
    heI he₀ (fun y => regularSector_mass_sum S (A y)) hsum
  refine ⟨hs.1, ?_⟩
  have hη : ‖η‖ ≤ 1 :=
    (plateauWindow_spec wide ((activeObservable c (s.band j) (r j)).spectral S) j 1).2.2.1
  have hv : ‖η v‖ ≤ ‖v‖ := η.le_of_opNorm_le hη v |>.trans_eq (one_mul _)
  calc
    _ = _ := hs.2
    _ ≤ ∑' n, D * (sectorInner (S.wave (2 + n) (η v)) (S.wave (2 + n) (η v))).re :=
      hsum.tsum_le_tsum hbound (ht.1.mul_left D)
    _ ≤ D * ‖η v‖ ^ 2 := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ ≤ D * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)

private theorem regularPairContract_add_ae {n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) {u v w : Sector (2 + n)} (hu : SymmetricSector u)
    (hv : SymmetricSector v) {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2))
    (h : w =ᵐ[volume] u + v) :
    regularPairContract K ann w =ᵐ[volume] regularPairContract K ann u + regularPairContract K ann v := by
  have hj := Removal.ae_join h
  have he : ∀ᵐ z ∂(dm 2).prod (dm n), regularAnnularRaw ann w z.1 z.2 =
      regularAnnularRaw ann u z.1 z.2 + regularAnnularRaw ann v z.1 z.2 := by
    filter_upwards [hj] with z hz
    by_cases hz' : ∀ i : Fin 2, z.1.1 i ∈ ann
    · simp only [regularAnnularRaw, ite_eq_left hz', Removal.raw, hz, Pi.add_apply, mul_add]
    · simp only [regularAnnularRaw, ite_eq_right hz', add_zero]
  filter_upwards [regularPairContract_ae (P := fun a x =>
      regularAnnularRaw ann w a x = regularAnnularRaw ann u a x + regularAnnularRaw ann v a x) he,
    regularPairContract_rows ha hu, regularPairContract_rows ha hv] with q hq hqu hqv
  funext p
  change (∫ a, K a * regularAnnularRaw ann w a (q, p) ∂dm 2) =
    (∫ a, K a * regularAnnularRaw ann u a (q, p) ∂dm 2) +
      (∫ a, K a * regularAnnularRaw ann v a (q, p) ∂dm 2)
  have hiu : Integrable (fun a => K a * regularAnnularRaw ann u a (q, p)) (dm 2) :=
    hK.integrable_mul (hqu p)
  have hiv : Integrable (fun a => K a * regularAnnularRaw ann v a (q, p)) (dm 2) :=
    hK.integrable_mul (hqv p)
  rw [← integral_add hiu hiv]
  apply integral_congr_ae
  filter_upwards [hq p] with a ha'
  rw [ha', mul_add]

private theorem regularPairContract_smul_ae {n : ℕ} {ann : Set Space3}
    {u w : Sector (2 + n)} {K : Modes 2 → ℂ} (t : ℂ) (h : w =ᵐ[volume] t • u) :
    regularPairContract K ann w =ᵐ[volume] t • regularPairContract K ann u := by
  have hj := Removal.ae_join h
  have he : ∀ᵐ z ∂(dm 2).prod (dm n), regularAnnularRaw ann w z.1 z.2 =
      t * regularAnnularRaw ann u z.1 z.2 := by
    filter_upwards [hj] with z hz
    by_cases hz' : ∀ i : Fin 2, z.1.1 i ∈ ann
    · simp only [regularAnnularRaw, ite_eq_left hz', Removal.raw, hz, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [regularAnnularRaw, ite_eq_right hz', mul_zero]
  filter_upwards [regularPairContract_ae (P := fun a x =>
    regularAnnularRaw ann w a x = t * regularAnnularRaw ann u a x) he] with q hq
  funext p
  simp only [regularPairContract, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq p] with a ha'
  rw [ha']
  ring

private theorem regularPairAtSpatial_add {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) (v w : H.E) (y : Space3) :
    regularPairAtSpatial S c s j wide hL hK (v + w) y =
      regularPairAtSpatial S c s j wide hL hK v y + regularPairAtSpatial S c s j wide hL hK w y := by
  let K := regularPairPhaseLp hK y
  simp only [regularPairAtSpatial, ← smul_add]
  congr 1
  apply S.ext
  intro n
  let η := regularPairWide S c s j wide
  let ann := regularRemovalAnnulus c s j L
  have hadd : S.wave (2 + n) (η (v + w)) =ᵐ[volume]
      S.wave (2 + n) (η v) + S.wave (2 + n) (η w) := by
    rw [map_add]
    exact S.wave_add (2 + n) (η v) (η w)
  have he := regularPairContract_add_ae (regularRemovalAnnulus_measurable c s j L)
    (S.valid _ (η v)) (S.valid _ (η w)) (Lp.memLp K) hadd
  filter_upwards [regularPairPoint_wave S c s j wide hL K (v + w) n,
    S.wave_add n (regularPairPoint S c s j wide hL K v) (regularPairPoint S c s j wide hL K w),
    regularPairPoint_wave S c s j wide hL K v n, regularPairPoint_wave S c s j wide hL K w n, he]
    with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, Pi.add_apply, h₃, h₄]
  exact h₅

private theorem regularPairAtSpatial_smul {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) (a : ℂ) (v : H.E) (y : Space3) :
    regularPairAtSpatial S c s j wide hL hK (a • v) y =
      a • regularPairAtSpatial S c s j wide hL hK v y := by
  let K := regularPairPhaseLp hK y
  simp only [regularPairAtSpatial]
  rw [smul_comm a (((r j : ℂ) ^ 2)⁻¹)]
  congr 1
  apply S.ext
  intro n
  let η := regularPairWide S c s j wide
  let ann := regularRemovalAnnulus c s j L
  have hsmul : S.wave (2 + n) (η (a • v)) =ᵐ[volume] a • S.wave (2 + n) (η v) := by
    rw [map_smul]
    exact S.wave_smul (2 + n) a (η v)
  have he := regularPairContract_smul_ae (ann := ann) (K := K) a hsmul
  filter_upwards [regularPairPoint_wave S c s j wide hL K (a • v) n,
    S.wave_smul n a (regularPairPoint S c s j wide hL K v),
    regularPairPoint_wave S c s j wide hL K v n, he] with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  exact h₄

/-- The wide-cut spatial analysis map from the original completed, screened
Fock carrier to Hilbert-valued spatial L². Its cut only charges removed annular
legs, so this is defined on every Fock input. -/
theorem regularCutPairAnalysis_exists (hL : 0 < L) {ι : Type*} (probe : ι → Amp) (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hBound : ∀ i k p, ‖probe i k p‖ ≤ B i)
    (hMeas : ∀ i p, Measurable fun k => probe i k p)
    (hProbe : ∀ i p, MemLp (fun k => probe i k p) 2 volume)
    (hSupport : ∀ i k p, k ∉ regularRemovalAnnulus c s j L → probe i k p = 0) :
    ∃ A : RegularCutPairAnalysis H ι, RegularCutPairRealizes S c s j wide probe A ∧
      ∀ i k, ‖A i k‖ ≤ Real.sqrt ((2 * Real.pi) ^ 3 * (B i *
        Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)) ^ 2 *
        (2 * wide.edge j / L) ^ 2) := by
  let C (i k : ι) := B i * Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)
  let D (i k : ι) := (2 * Real.pi) ^ 3 * C i k ^ 2 * (2 * wide.edge j / L) ^ 2
  have hK (i k : ι) := regularPairProbe_memLp (probe i) (probe k) (hMeas i) (hMeas k)
    (hProbe i) (hProbe k)
  let F (i k : ι) (v : H.E) := regularPairAtSpatial S c s j wide hL (hK i k) v
  have hs (i k : ι) (v : H.E) :=
    regularPairAtSpatial_sq S c s j wide hL (hK i k) (hSupport i) (hSupport k)
      (mul_nonneg (hB i) (Real.sqrt_nonneg _))
      (ae_of_all _ (regularPairProbe_fibreSq (probe i) (probe k) (hMeas i) (hMeas k)
        (hProbe k) (hBound i))) v
  let P (i k : ι) (v : H.E) := (hs i k v).1.toLp (F i k v)
  have hp (i k : ι) (v : H.E) : P i k v =ᵐ[volume] F i k v := (hs i k v).1.coeFn_toLp
  let A₀ (i k : ι) : H.E →ₗ[ℂ] Lp H.E 2 (volume : Measure Space3) :=
    { toFun := P i k
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [hp i k (v + w), Lp.coeFn_add (P i k v) (P i k w), hp i k v, hp i k w]
          with y h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.add_apply, h₃, h₄]
        exact regularPairAtSpatial_add S c s j wide hL (hK i k) v w y
      map_smul' := fun a v => by
        apply Lp.ext
        filter_upwards [hp i k (a • v), Lp.coeFn_smul a (P i k v), hp i k v] with y h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
        exact regularPairAtSpatial_smul S c s j wide hL (hK i k) a v y }
  have hn (i k : ι) (v : H.E) : ‖A₀ i k v‖ ≤ Real.sqrt (D i k) * ‖v‖ := by
    have hnsq : ‖P i k v‖ ^ 2 = ∫ y, ‖F i k v y‖ ^ 2 := by
      change ‖(hs i k v).1.toLp (F i k v)‖ ^ 2 = _
      rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
        (by norm_num) (hs i k v).1.aestronglyMeasurable]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    change ‖P i k v‖ ^ 2 ≤ _
    rw [hnsq, mul_pow, Real.sq_sqrt (by dsimp [D]; positivity)]
    exact (hs i k v).2
  let A (i k : ι) := (A₀ i k).mkContinuous (Real.sqrt (D i k)) (hn i k)
  refine ⟨A, ?_, fun i k => LinearMap.mkContinuous_norm_le (A₀ i k)
    (Real.sqrt_nonneg (D i k)) (hn i k)⟩
  intro i k v
  filter_upwards [hp i k v] with y hy
  change ∀ n, ∀ᵐ q : Shell n ∂volume, ∀ p : Spins n,
    S.wave n (P i k v y) q p = _
  rw [hy]
  intro n
  filter_upwards [regularPairAtSpatial_wave S c s j wide hL (hK i k)
    (hSupport i) (hSupport k) v y n] with q hq
  exact congrFun hq

end QG.Scalar.Fields
