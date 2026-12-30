import QG.Boson.PlaneSquare

/-! Cauchy–Schwarz for a spin coefficient with a two-leg majorant. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Fields

open ScalarModel Boson

private abbrev Plane := Space3 × Space3

private def pairProduct (i j : Fin 3) (u v : Space3 → ℝ) (p : Plane) : ℝ :=
  u (planeTriple p i) * v (planeTriple p j)

private theorem pairProduct_mem {i j : Fin 3} (hij : i ≠ j) {u v : Space3 → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    MemLp (pairProduct i j u v) 2 volume := by
  let P (p : Plane) := u p.1 * v p.2
  have hm : AEStronglyMeasurable P volume :=
    (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hP : MemLp P 2 volume := (memLp_two_iff_integrable_sq hm).mpr (by
    simpa only [P, mul_pow, Measure.volume_eq_prod] using
      hu.integrable_sq.mul_prod hv.integrable_sq)
  exact hP.comp_measurePreserving (plane_pair i j hij)

private theorem pairProduct_sq {i j : Fin 3} (hij : i ≠ j) {u v : Space3 → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ p, pairProduct i j u v p ^ 2) =
      (∫ x, u x ^ 2) * (∫ x, v x ^ 2) := by
  have hm : AEStronglyMeasurable (fun p : Plane => (u p.1 * v p.2) ^ 2) volume :=
    ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).pow 2
  calc
    _ = ∫ p : Plane, (u p.1 * v p.2) ^ 2 := plane_integral_comp (plane_pair i j hij) hm
    _ = _ := by
      simp only [mul_pow]
      exact integral_prod_mul (μ := (volume : Measure Space3)) (ν := volume)
        (fun x => u x ^ 2) (fun x => v x ^ 2)

private def planeMajorant (i : Fin 3) (M u v w : Space3 → ℝ) (p : Plane) : ℝ :=
  M (planeTriple p i) * u p.1 * v p.2 * w (-p.1 - p.2)

private theorem planeMajorant_bound {i : Fin 3} (hi : i ≠ 2) {M u v w : Space3 → ℝ}
    (hM : MemLp M 2 volume) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : MemLp w 2 volume) (hM₀ : ∀ x, 0 ≤ M x) (hu₀ : ∀ x, 0 ≤ u x)
    (hv₀ : ∀ x, 0 ≤ v x) (hw₀ : ∀ x, 0 ≤ w x) :
    Integrable (planeMajorant i M u v w) volume ∧
      (∫ p, planeMajorant i M u v w p) ≤
        Real.sqrt (∫ x, M x ^ 2) * Real.sqrt (∫ x, u x ^ 2) *
          Real.sqrt (∫ x, v x ^ 2) * Real.sqrt (∫ x, w x ^ 2) := by
  let P := pairProduct i 2 M w
  let Q := pairProduct 0 1 u v
  have hP₀ : 0 ≤ᵐ[(volume : Measure Plane)] P :=
    ae_of_all _ fun p => mul_nonneg (hM₀ _) (hw₀ (planeTriple p 2))
  have hQ₀ : 0 ≤ᵐ[(volume : Measure Plane)] Q :=
    ae_of_all _ fun _ => mul_nonneg (hu₀ _) (hv₀ _)
  have hP := pairProduct_mem hi hM hw
  have hQ := pairProduct_mem (by decide : (0 : Fin 3) ≠ 1) hu hv
  have hprod : planeMajorant i M u v w = P * Q := by
    funext p
    change M (planeTriple p i) * u p.1 * v p.2 * w (-p.1 - p.2) =
      (M (planeTriple p i) * w (-p.1 - p.2)) * (u p.1 * v p.2)
    ring
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hP₀ hQ₀ (htwo.symm ▸ hP) (htwo.symm ▸ hQ)
  have h' : (∫ p, (P * Q) p) ≤
      Real.sqrt (∫ p, P p ^ 2) * Real.sqrt (∫ p, Q p ^ 2) := by
    simpa only [← Pi.mul_def, Real.sqrt_eq_rpow, Real.rpow_two] using h
  rw [hprod]
  refine ⟨hP.integrable_mul hQ, h'.trans_eq ?_⟩
  change Real.sqrt (∫ p, pairProduct i 2 M w p ^ 2) *
    Real.sqrt (∫ p, pairProduct 0 1 u v p ^ 2) = _
  rw [pairProduct_sq hi hM hw, pairProduct_sq (by decide : (0 : Fin 3) ≠ 1) hu hv,
    Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
    Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  ring

private theorem component_root_le {f : Amp} (a : Component) (hf : Amplitude f) :
    Real.sqrt (∫ k, ‖f k a‖ ^ 2) ≤ normAmp f :=
  (Real.sqrt_le_sqrt (component_sq_le a hf)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))

theorem spin_bound_two (a b d : Component) {K : Shell 3 → ℂ} {M : Space3 → ℝ}
    {f g h : Amp} (hK : Measurable K) (hM : MemLp M 2 volume) (h0 : ∀ x, 0 ≤ M x)
    (hKM : ∀ p : Space3 × Space3, ‖K (planeTriple p)‖ ≤ M p.1 + M p.2)
    (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      2 * Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h := by
  let U (i : Fin 3) := planeMajorant i M (fun k => ‖f k a‖) (fun k => ‖g k b‖) (fun k => ‖h k d‖)
  let B := Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h
  have hU (i : Fin 3) (hi : i ≠ 2) : Integrable (U i) volume ∧ (∫ p, U i p) ≤ B := by
    obtain ⟨hint, hbound⟩ := planeMajorant_bound hi hM (hf.1 a).norm (hg.1 b).norm (hh.1 d).norm
      h0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ⟨hint, hbound.trans ?_⟩
    dsimp only [B]
    gcongr <;> first
      | exact component_root_le a hf
      | exact component_root_le b hg
      | exact component_root_le d hh
      | unfold normAmp; positivity
  obtain ⟨hU0, hB0⟩ := hU 0 (by decide)
  obtain ⟨hU1, hB1⟩ := hU 1 (by decide)
  have hm : Measurable (planeTriple : Plane → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.neg.sub measurable_snd
  have hZ : AEStronglyMeasurable (spinTriple a b d K f g h) volume :=
    ((hK.comp hm).aestronglyMeasurable.mul
      ((hf.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 0))
      |>.mul ((hg.1 b).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 1))
      |>.mul ((hh.1 d).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2)))
  have hle (p : Plane) : ‖spinTriple a b d K f g h p‖ ≤ U 0 p + U 1 p := by
    simp only [spinTriple, norm_mul]
    calc
      _ ≤ (M p.1 + M p.2) * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1 - p.2) d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hKM p) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        change _ = M p.1 * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1 - p.2) d‖ +
          M p.2 * ‖f p.1 a‖ * ‖g p.2 b‖ * ‖h (-p.1 - p.2) d‖
        ring
  have hsum := hU0.add hU1
  have hInt : Integrable (spinTriple a b d K f g h) volume :=
    hsum.mono' hZ (ae_of_all _ hle)
  calc
    _ ≤ ∫ p, ‖spinTriple a b d K f g h p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (U 0 + U 1) p := integral_mono hInt.norm hsum hle
    _ = (∫ p, U 0 p) + (∫ p, U 1 p) := integral_add hU0 hU1
    _ ≤ B + B := add_le_add hB0 hB1
    _ = _ := by dsimp only [B]; ring

end QG.Scalar.Fields
