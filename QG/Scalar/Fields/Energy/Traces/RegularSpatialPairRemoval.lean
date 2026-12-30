import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairSpectators
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCount
import QG.Cosmology.Model.Parity

/-! The original sector formula, with both removed legs charged to the annular count. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal

/-- The two probes contracted against the removed modes. -/
def regularPairProbe (f g : Amp) (a : Modes 2) : ℂ :=
  conj (f (a.1 0) (a.2 0) * g (a.1 1) (a.2 1))

private theorem regularSpins_measurable {X : Type*} [MeasurableSpace X]
    {F : X × Spins 2 → ℂ} (hF : ∀ p, Measurable fun x => F (x, p)) :
    Measurable F := by
  classical
  have he (z : X × Spins 2) : F z =
      ∑ p : Spins 2, (Prod.snd ⁻¹' {p}).indicator (fun x => F (x.1, p)) z := by
    rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
    · simp
    · intro p _ hp
      simp [Ne.symm hp]
  rw [funext he]
  exact Finset.measurable_sum _ fun p _ =>
    ((hF p).comp measurable_fst).indicator (measurable_snd (measurableSet_singleton p))

/-- The two-probe contraction has the correct square-integrable product
kernel for arbitrary spin components. -/
theorem regularPairProbe_memLp (f g : Amp)
    (hf : ∀ p, Measurable fun k => f k p) (hg : ∀ p, Measurable fun k => g k p)
    (hf₂ : ∀ p, MemLp (fun k => f k p) 2 volume)
    (hg₂ : ∀ p, MemLp (fun k => g k p) 2 volume) :
    MemLp (regularPairProbe f g) 2 (dm 2) := by
  have hm : Measurable (regularPairProbe f g) := by
    apply regularSpins_measurable
    intro p
    change Measurable (fun k : Shell 2 => conj (f (k 0) (p 0) * g (k 1) (p 1)))
    exact Complex.continuous_conj.measurable.comp
      (((hf (p 0)).comp (measurable_pi_apply (0 : Fin 2))).mul
        ((hg (p 1)).comp (measurable_pi_apply (1 : Fin 2))))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  have hi (p : Spins 2) : Integrable (fun k : Shell 2 => ‖regularPairProbe f g (k, p)‖ ^ 2) := by
    have h := ((hf₂ (p 0)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      ((hg₂ (p 1)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    simp only [regularPairProbe, Complex.norm_conj, norm_mul, mul_pow]
    exact (volume_preserving_finTwoArrow Space3).integrable_comp_of_integrable h
  apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
  refine ⟨ae_of_all _ (fun k => integrable_count_iff.mpr (hasSum_fintype _).summable), ?_⟩
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg (_ : ℝ)), integral_count]
  exact integrable_finsetSum _ fun p _ => hi p

/-- A bounded first probe and a square-integrable second probe give a uniform
Hilbert–Schmidt price in the fixed-total-momentum fibre. -/
theorem regularPairProbe_fibreSq (f g : Amp)
    (hf : ∀ p, Measurable fun k => f k p) (hg : ∀ p, Measurable fun k => g k p)
    (hg₂ : ∀ p, MemLp (fun k => g k p) 2 volume) {B : ℝ}
    (hBound : ∀ k p, ‖f k p‖ ≤ B) (P : Space3) :
    let C := B * Real.sqrt (∑ p : Spins 2, ∫ k, ‖g k (p 1)‖ ^ 2)
    MemLp (fun z => regularPairProbe f g (regularPairChart (P, z))) 2 regularPairFibreMeasure ∧
      (∫ z, ‖regularPairProbe f g (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2 := by
  let F (z : RegularPairFibre) := regularPairProbe f g (regularPairChart (P, z))
  let G (z : RegularPairFibre) := B ^ 2 * ‖g (P - z.1) (z.2 1)‖ ^ 2
  have hm : Measurable F := by
    apply regularSpins_measurable
    intro p
    change Measurable (fun k => conj (f k (p 0) * g (P - k) (p 1)))
    exact Complex.continuous_conj.measurable.comp
      ((hf (p 0)).mul ((hg (p 1)).comp (measurable_const.sub measurable_id)))
  have hgi (p : Spins 2) : Integrable (fun k => ‖g (P - k) (p 1)‖ ^ 2) :=
    (volume.measurePreserving_sub_left P).integrable_comp_of_integrable
      ((hg₂ (p 1)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hGm : Measurable (fun z : RegularPairFibre => g (P - z.1) (z.2 1)) := by
    apply regularSpins_measurable
    intro p
    exact (hg (p 1)).comp (measurable_const.sub measurable_id)
  have hG : Integrable G regularPairFibreMeasure := by
    apply (integrable_prod_iff (hGm.aestronglyMeasurable.norm.pow 2 |>.const_mul (B ^ 2))).mpr
    refine ⟨ae_of_all _ (fun k => integrable_count_iff.mpr (hasSum_fintype _).summable), ?_⟩
    simp only [Pi.pow_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg (_ : ℝ))), integral_count]
    exact integrable_finsetSum _ fun p _ => (hgi p).const_mul _
  have hle (z : RegularPairFibre) : ‖F z‖ ^ 2 ≤ G z := by
    dsimp only [F]
    rw [regularPairChart_apply]
    change ‖conj (f z.1 (z.2 0) * g (P - z.1) (z.2 1))‖ ^ 2 ≤ _
    simp only [Complex.norm_conj, norm_mul, mul_pow, G]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hBound _ _) 2) (sq_nonneg _)
  have hF := hG.mono' (hm.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun z => by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg (_ : ℝ))] using hle z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hF,
    (integral_mono hF hG hle).trans_eq ?_⟩
  rw [regularPairFibreMeasure, integral_prod _ hG]
  simp only [integral_count, G, Finset.mul_sum, integral_finsetSum _ (fun p _ => (hgi p).const_mul (B ^ 2)), integral_const_mul, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun p _ =>
    congrArg (B ^ 2 * ·) (integral_sub_left_eq_self (fun k => ‖g k (p 1)‖ ^ 2) volume P)

private theorem regularPairProbe_translate (f g : Amp) (a : Modes 2) (y : Space3) :
    regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a =
      cis (-⟪a.1 0 + a.1 1, y⟫_ℝ) * regularPairProbe f g a := by
  simp only [regularPairProbe, DS.translate, inner_neg_right, neg_neg, Pi.smul_apply,
    smul_eq_mul, map_mul, inner_add_left]
  have hconj (t : ℝ) : conj (cis t) = cis (-t) := by
    rw [cis, ← Complex.exp_conj, cis]
    simp [map_mul, mul_comm]
  simp only [hconj, neg_add]
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- The prescribed spatial pair-removal sector, normalized by the two divided
ladders. This is the sector appearing in RegularCutPairRealizes. -/
def regularCutPairSector {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
    (j n : ℕ) (wide : Plateau) (f g : Amp) (v : H.E) (y : Space3) : Sector n :=
  fun q p =>
    let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    (∫ a, regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a *
      raw (S.wave (2 + n) (η v)) a (q, p) ∂dm 2) / ((r j : ℂ) ^ 2)

private theorem regularCutPairSector_eq {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
    (j n : ℕ) (wide : Plateau) (f g : Amp) (v : H.E) (L : ℝ)
    (hf : ∀ k a, k ∉ regularRemovalAnnulus c s j L → f k a = 0)
    (hg : ∀ k a, k ∉ regularRemovalAnnulus c s j L → g k a = 0)
    (y : Space3) (x : Modes n) :
    regularCutPairSector S c s j n wide f g v y x.1 x.2 =
      let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
      let u := S.wave (2 + n) (η v)
      let ann := regularRemovalAnnulus c s j L
      regularPairPosition (regularPairProbe f g) (fun a => regularAnnularRaw ann u a x) y /
        ((r j : ℂ) ^ 2) := by
  dsimp only [regularCutPairSector, regularPairPosition]
  apply congrArg (fun z : ℂ => z / ((r j : ℂ) ^ 2))
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  dsimp only
  rw [regularPairProbe_translate]
  by_cases ha : ∀ i : Fin 2, a.1 i ∈ regularRemovalAnnulus c s j L
  · rw [regularAnnularRaw, ite_eq_left ha, mul_assoc]
  · have hz : regularPairProbe f g a = 0 := by
      by_cases h₀ : a.1 0 ∈ regularRemovalAnnulus c s j L
      · have h₁ : a.1 1 ∉ regularRemovalAnnulus c s j L := by
          intro h₁
          apply ha
          intro i
          fin_cases i
          · exact h₀
          · exact h₁
        rw [regularPairProbe, hg _ _ h₁, mul_zero, map_zero]
      · rw [regularPairProbe, hf _ _ h₀, zero_mul, map_zero]
    simp [hz]

/-- Native Lebesgue/counting sector estimate for the physical divided pair.
Its constant is independent of both the number and the frequencies of the
untouched legs. -/
theorem regularCutPairSector_spatial_sq {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
    (j n : ℕ) (wide : Plateau) (f g : Amp) (v : H.E) {L : ℝ} (hL : 0 < L)
    (hf : ∀ k a, k ∉ regularRemovalAnnulus c s j L → f k a = 0)
    (hg : ∀ k a, k ∉ regularRemovalAnnulus c s j L → g k a = 0)
    (hK : MemLp (regularPairProbe f g) 2 (dm 2)) {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => regularPairProbe f g (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖regularPairProbe f g (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2) :
    let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    let u := S.wave (2 + n) (η v)
    let F (p : Modes n × Space3) := regularCutPairSector S c s j n wide f g v p.2 p.1.1 p.1.2
    MemLp F 2 ((dm n).prod volume) ∧
      (∫ p, ‖F p‖ ^ 2 ∂(dm n).prod volume) ≤
        ((2 * Real.pi) ^ 3 * C ^ 2 * (2 * wide.edge j / L) ^ 2) * (sectorInner u u).re := by
  let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
  let u := S.wave (2 + n) (η v)
  let ann := regularRemovalAnnulus c s j L
  let K := regularPairProbe f g
  let F (p : Modes n × Space3) :=
    regularPairPosition K (fun a => regularAnnularRaw ann u a p.1) p.2
  have hraw := regularAnnularRaw_memLp (regularRemovalAnnulus_measurable c s j L) (S.valid (2 + n) (η v))
  have hspatial := regularPairPosition_spectators_sq hK hraw hC hKrow
  have hcount := regularCutAnnularRaw_integral_sq S c s j n wide v hL
  have hr : 0 < r j := by unfold r; positivity
  have heq : (fun p : Modes n × Space3 => regularCutPairSector S c s j n wide f g v p.2 p.1.1 p.1.2) =
      fun p => F p / ((r j : ℂ) ^ 2) :=
    funext fun p => regularCutPairSector_eq S c s j n wide f g v L hf hg p.2 p.1
  change MemLp (fun p : Modes n × Space3 => regularCutPairSector S c s j n wide f g v p.2 p.1.1 p.1.2)
      2 ((dm n).prod volume) ∧
    (∫ p : Modes n × Space3, ‖regularCutPairSector S c s j n wide f g v p.2 p.1.1 p.1.2‖ ^ 2
      ∂(dm n).prod volume) ≤
      ((2 * Real.pi) ^ 3 * C ^ 2 * (2 * wide.edge j / L) ^ 2) * (sectorInner u u).re
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hspatial.1.mul_const _
  simp only [congrFun heq, norm_div, div_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [integral_div]
  apply (div_le_iff₀ (by positivity : 0 < ((r j) ^ 2) ^ 2)).mpr
  calc
    _ ≤ (2 * Real.pi) ^ 3 * C ^ 2 * ∫ a, ‖regularAnnularRaw ann u a.1 a.2‖ ^ 2
        ∂(dm 2).prod (dm n) := hspatial.2
    _ ≤ (2 * Real.pi) ^ 3 * C ^ 2 * (((2 * wide.edge j / L) * (r j) ^ 2) ^ 2 *
          (sectorInner u u).re) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
