import QG.Scalar.Geometry.CalibrationNative.NativeCountPair
import QG.Scalar.Geometry.CalibrationNative.NativePairCoherent
import QG.Boson.WhiteActions

/-! The two removed legs give a bounded spatial analysis map on the total-count cap. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.NativeCountPair

open ScalarModel BH Boson Removal Recognition QG.Scalar.Fields
open private regularSector_tail regularSector_mass_sum regularSector_mass_nonneg
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private regularPairPhase regularPairPhaseLp regularPairPhaseLp_cont regularPairPhase_memLp
  regularSpatialSeries regularPairContract_add_ae regularPairContract_smul_ae
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairPositionCarrier
open private regularPairProbe_translate from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
open private countPairWave countRaw_sq from QG.Scalar.Geometry.CalibrationNative.NativeCountPair

variable {H : Hilbert} (S : Sectors H) (T : Op H) (cap : ℝ)
    (hCap : ∀ v (m : ℕ), cap < (m : ℝ) → S.wave m (T v) =ᵐ[volume] 0)
    (hcap : 0 ≤ cap) (r : ℝ)

private def spatialPair {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) (v : H.E) (y : Space3) :
    H.E :=
  (((r : ℂ) ^ 2)⁻¹) • countPairPoint S T cap hCap (regularPairPhaseLp hK y) v

include hcap in
private theorem spatialPair_continuous {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2)) (v : H.E) :
    Continuous (spatialPair S T cap hCap r hK v) :=
  continuous_const.smul
    ((countPairPointKernel S T cap hCap hcap v).continuous.comp (regularPairPhaseLp_cont hK))

private theorem spatialPair_wave {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2))
    (v : H.E) (y : Space3) (n : ℕ) :
    S.wave n (spatialPair S T cap hCap r hK v y) =ᵐ[volume]
      fun q p => regularPairPosition K (fun a => raw (S.wave (2 + n) (T v)) a (q, p)) y /
        ((r : ℂ) ^ 2) := by
  let D := regularPairPhaseLp hK y
  let W := countPairPoint S T cap hCap D v
  filter_upwards [S.wave_smul n (((r : ℂ) ^ 2)⁻¹) W,
    countPairPoint_wave S T cap hCap D v n] with q h₁ h₂
  change S.wave n ((((r : ℂ) ^ 2)⁻¹) • W) q = _
  rw [h₁, Pi.smul_apply, show S.wave n W q = _ from h₂]
  funext p
  simp only [countPairWave, regularPairContract, regularPairPosition, regularAnnularRaw,
    Set.mem_univ, implies_true, ite_true, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [(regularPairPhase_memLp hK y).coeFn_toLp] with a ha
  rw [show D a = _ from ha, regularPairPhase, mul_assoc]

include hCap in
private theorem spatialPairSector_sq (hr : 0 < r) {K : Modes 2 → ℂ} (hK : MemLp K 2 (dm 2))
    {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => K (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖K (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2)
    (v : H.E) (n : ℕ) :
    let u := S.wave (2 + n) (T v)
    let F (p : Modes n × Space3) := regularPairPosition K (fun a => raw u a p.1) p.2 /
      ((r : ℂ) ^ 2)
    MemLp F 2 ((dm n).prod volume) ∧
      (∫ p, ‖F p‖ ^ 2 ∂(dm n).prod volume) ≤
        ((2 * Real.pi) ^ 3 * C ^ 2 * (cap / r ^ 2) ^ 2) * (sectorInner u u).re := by
  dsimp only
  let u := S.wave (2 + n) (T v)
  let F (p : Modes n × Space3) := regularPairPosition K (fun a => raw u a p.1) p.2
  have hraw : MemLp (fun p : Modes 2 × Modes n => raw u p.1 p.2) 2 ((dm 2).prod (dm n)) := by
    simpa only [Function.uncurry_def, regularAnnularRaw, Set.mem_univ, implies_true, ite_true] using
      regularAnnularRaw_memLp (ann := Set.univ) MeasurableSet.univ (S.valid (2 + n) (T v))
  have hspatial := regularPairPosition_spectators_sq hK hraw hC hKrow
  have hcount := countRaw_sq S T cap hCap v n
  dsimp only at hcount
  simp only [regularAnnularRaw, Set.mem_univ, implies_true, ite_true] at hcount
  change MemLp (fun p => F p / ((r : ℂ) ^ 2)) 2 ((dm n).prod volume) ∧
    (∫ p, ‖F p / ((r : ℂ) ^ 2)‖ ^ 2 ∂(dm n).prod volume) ≤
      ((2 * Real.pi) ^ 3 * C ^ 2 * (cap / r ^ 2) ^ 2) * (sectorInner u u).re
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hspatial.1.mul_const _
  simp only [norm_div, div_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [integral_div]
  apply (div_le_iff₀ (by positivity : 0 < (r ^ 2) ^ 2)).mpr
  calc
    _ ≤ (2 * Real.pi) ^ 3 * C ^ 2 * ∫ a, ‖raw u a.1 a.2‖ ^ 2
        ∂(dm 2).prod (dm n) := hspatial.2
    _ ≤ (2 * Real.pi) ^ 3 * C ^ 2 * (cap ^ 2 * (sectorInner u u).re) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by field_simp

include hcap in
private theorem spatialPair_sq (hr : 0 < r) (hT : ‖T‖ ≤ 1) {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2))
    {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => regularPairProbe f g (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖regularPairProbe f g (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2)
    (v : H.E) :
    let A := spatialPair S T cap hCap r hK v
    MemLp A 2 (volume : Measure Space3) ∧
      (∫ y, ‖A y‖ ^ 2) ≤ ((2 * Real.pi) ^ 3 * C ^ 2 * (cap / r ^ 2) ^ 2) * ‖v‖ ^ 2 := by
  let A := spatialPair S T cap hCap r hK v
  let η := T
  let D := (2 * Real.pi) ^ 3 * C ^ 2 * (cap / r ^ 2) ^ 2
  let e (n : ℕ) (y : Space3) := (sectorInner (S.wave n (A y)) (S.wave n (A y))).re
  let F (n : ℕ) (p : Modes n × Space3) :=
    ‖regularPairPosition (regularPairProbe f g)
      (fun a => raw (S.wave (2 + n) (T v)) a p.1) p.2 / ((r : ℂ) ^ 2)‖ ^ 2
  have he (n : ℕ) (y : Space3) : e n y = ∫ x, F n (x, y) ∂dm n := by
    change (sectorInner (S.wave n (A y)) (S.wave n (A y))).re = _
    rw [← sector_integral_sq (S.valid n (A y))]
    apply integral_congr_ae
    have h := spatialPair_wave S T cap hCap r hK v y n
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))).ae h] with x hx
    change ‖S.wave n (A y) x.1 x.2‖ ^ 2 =
      ‖regularPairPosition (regularPairProbe f g)
        (fun a => raw (S.wave (2 + n) (T v)) a x) y / ((r : ℂ) ^ 2)‖ ^ 2
    rw [hx]
  have hF (n : ℕ) := spatialPairSector_sq S T cap hCap r hr hK hC hKrow v n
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
  have hs := regularSpatialSeries (spatialPair_continuous S T cap hCap hcap r hK v).aestronglyMeasurable
    heI he₀ (fun y => regularSector_mass_sum S (A y)) hsum
  refine ⟨hs.1, ?_⟩
  have hv : ‖η v‖ ≤ ‖v‖ := T.le_of_opNorm_le hT v |>.trans_eq (one_mul _)
  calc
    _ = _ := hs.2
    _ ≤ ∑' n, D * (sectorInner (S.wave (2 + n) (η v)) (S.wave (2 + n) (η v))).re :=
      hsum.tsum_le_tsum hbound (ht.1.mul_left D)
    _ ≤ D * ‖η v‖ ^ 2 := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ ≤ D * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)

private theorem spatialPair_add {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) (v w : H.E) (y : Space3) :
    spatialPair S T cap hCap r hK (v + w) y =
      spatialPair S T cap hCap r hK v y + spatialPair S T cap hCap r hK w y := by
  let K := regularPairPhaseLp hK y
  simp only [spatialPair, ← smul_add]
  congr 1
  apply S.ext
  intro n
  let η := T
  let ann : Set Space3 := Set.univ
  have hadd : S.wave (2 + n) (η (v + w)) =ᵐ[volume]
      S.wave (2 + n) (η v) + S.wave (2 + n) (η w) := by
    rw [map_add]
    exact S.wave_add (2 + n) (η v) (η w)
  have he := regularPairContract_add_ae (MeasurableSet.univ)
    (S.valid _ (η v)) (S.valid _ (η w)) (Lp.memLp K) hadd
  filter_upwards [countPairPoint_wave S T cap hCap K (v + w) n,
    S.wave_add n (countPairPoint S T cap hCap K v) (countPairPoint S T cap hCap K w),
    countPairPoint_wave S T cap hCap K v n, countPairPoint_wave S T cap hCap K w n, he]
    with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, Pi.add_apply, h₃, h₄]
  exact h₅

private theorem spatialPair_smul {f g : Amp}
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) (a : ℂ) (v : H.E) (y : Space3) :
    spatialPair S T cap hCap r hK (a • v) y =
      a • spatialPair S T cap hCap r hK v y := by
  let K := regularPairPhaseLp hK y
  simp only [spatialPair]
  rw [smul_comm a (((r : ℂ) ^ 2)⁻¹)]
  congr 1
  apply S.ext
  intro n
  let η := T
  let ann : Set Space3 := Set.univ
  have hsmul : S.wave (2 + n) (η (a • v)) =ᵐ[volume] a • S.wave (2 + n) (η v) := by
    rw [map_smul]
    exact S.wave_smul (2 + n) a (η v)
  have he := regularPairContract_smul_ae (ann := ann) (K := K) a hsmul
  filter_upwards [countPairPoint_wave S T cap hCap K (a • v) n,
    S.wave_smul n a (countPairPoint S T cap hCap K v),
    countPairPoint_wave S T cap hCap K v n, he] with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  exact h₄

/-- The cap applies to the full incoming occupation on the original Fock space. -/
def CountPairRealizes (S : Sectors H) (T : Op H) (r : ℝ) {ι : Type*}
    (probe : ι → Amp) (A : RegularCutPairAnalysis H ι) : Prop :=
  ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
    S.wave n (A i k v y) =ᵐ[volume] fun q p =>
      (∫ a : Modes 2, regularPairProbe (DS.translate (-y) (probe i))
        (DS.translate (-y) (probe k)) a * raw (S.wave (2 + n) (T v)) a (q,p) ∂dm 2) /
        ((r : ℂ) ^ 2)

include hCap hcap in
/-- Spatial L² analysis of the divided pair with its exact full-carrier wave. -/
theorem countPairAnalysis_exists (hr : 0 < r) (hT : ‖T‖ ≤ 1) {ι : Type*} (probe : ι → Amp) (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hBound : ∀ i k p, ‖probe i k p‖ ≤ B i)
    (hMeas : ∀ i p, Measurable fun k => probe i k p)
    (hProbe : ∀ i p, MemLp (fun k => probe i k p) 2 volume) :
    ∃ A : RegularCutPairAnalysis H ι, CountPairRealizes S T r probe A ∧
      ∀ i k, ‖A i k‖ ≤ Real.sqrt ((2 * Real.pi) ^ 3 * (B i *
        Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)) ^ 2 *
        (cap / r ^ 2) ^ 2) := by
  let C (i k : ι) := B i * Real.sqrt (∑ p : Spins 2, ∫ q, ‖probe k q (p 1)‖ ^ 2)
  let D (i k : ι) := (2 * Real.pi) ^ 3 * C i k ^ 2 * (cap / r ^ 2) ^ 2
  have hK (i k : ι) := regularPairProbe_memLp (probe i) (probe k) (hMeas i) (hMeas k)
    (hProbe i) (hProbe k)
  let F (i k : ι) (v : H.E) := spatialPair S T cap hCap r (hK i k) v
  have hs (i k : ι) (v : H.E) :=
    spatialPair_sq S T cap hCap hcap r hr hT (hK i k)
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
        exact spatialPair_add S T cap hCap r (hK i k) v w y
      map_smul' := fun a v => by
        apply Lp.ext
        filter_upwards [hp i k (a • v), Lp.coeFn_smul a (P i k v), hp i k v] with y h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
        exact spatialPair_smul S T cap hCap r (hK i k) a v y }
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
  change ∀ n, S.wave n (P i k v y) =ᵐ[volume] _
  rw [hy]
  intro n
  filter_upwards [spatialPair_wave S T cap hCap r (hK i k) v y n] with q hq
  rw [hq]
  funext p
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    dsimp only
    rw [regularPairProbe_translate, mul_assoc]

end QG.Scalar.Geometry.NativeCountPair
