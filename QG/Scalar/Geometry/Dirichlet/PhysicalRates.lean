import QG.Scalar.Geometry.Dirichlet.PerturbAction
import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Bounds on the physical coefficient coordinates of the canonical
first-order density in the strong energy and auxiliary norms. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.SmallBranch

set_option synthInstance.maxSize 1024

private theorem kr_norm_le_one (i j : Axis) : ‖kr i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [kr, h]

private theorem xNorm_nonneg' (y : Amp) : 0 ≤ xNorm 2 y := by
  unfold xNorm normAmp
  positivity

private theorem auxNorm_nonneg' (a : Aux) : 0 ≤ auxNorm a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The metric, lapse correction and shift are uniformly close to their
vacuum values at every spatial point. -/
theorem baseDensityValues_pointwise (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (y : Amp) (a : Aux) (R : ℝ),
      SmoothEnergy y → Energy.Stationary c y 0 a → smallAux R a →
      ∀ x, ‖(baseDensityValues c y a x).coords - ((fun i j => kr i j), 0, 0)‖ ≤
        C * (xNorm 2 y + auxNorm a) := by
  obtain ⟨M, hM, hpoint⟩ := pointwiseFields_xNorm_two
  obtain ⟨A, hA, haux⟩ := auxField_pointwise_l3_auxNorm
  let C := A + ‖c.kappa‖ * M
  have hC : 0 < C := add_pos_of_pos_of_nonneg hA (mul_nonneg (norm_nonneg _) hM.le)
  refine ⟨C, hC, fun y a R hy hs ha x => ?_⟩
  have hn := xNorm_nonneg' y
  have hna := auxNorm_nonneg' a
  have hB : 0 ≤ C * (xNorm 2 y + auxNorm a) := mul_nonneg hC.le (add_nonneg hn hna)
  have hpos (i j : Axis) : ‖position y (tt i j) x‖ ≤ M * xNorm 2 y := by
    have hg : 0 ≤ ∑ k, ‖partialD (position y (tt i j)) k x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hpoint y hy (tt i j) x, hg, norm_nonneg (velocity y (tt i j) x)]
  have hau := (haux hs ha _ (auxiliarySlot_mem a (false, none))).1 x
  have han := (haux hs ha _ (auxiliarySlot_mem a (true, none))).1 x
  have haV (i : Axis) := (haux hs ha _ (auxiliarySlot_mem a (true, some i))).1 x
  have hAC : A ≤ C := le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hM.le)
  have hauxB : A * auxNorm a ≤ C * (xNorm 2 y + auxNorm a) := by
    exact (mul_le_mul_of_nonneg_right hAC hna).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hC.le)
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
  refine max_le ?_ (max_le (han.trans hauxB) ?_)
  · apply (pi_norm_le_iff_of_nonneg hB).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).2
    intro j
    change ‖(1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x - kr i j‖ ≤ _
    rw [show (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x - kr i j =
      a.1.1 x * kr i j + c.kappa * position y (tt i j) x by ring]
    calc
      _ ≤ ‖a.1.1 x * kr i j‖ + ‖c.kappa * position y (tt i j) x‖ := norm_add_le _ _
      _ ≤ A * auxNorm a + ‖c.kappa‖ * (M * xNorm 2 y) := by
        rw [norm_mul, norm_mul]
        exact add_le_add ((mul_le_mul_of_nonneg_left (kr_norm_le_one i j) (norm_nonneg _)).trans
          (by rw [mul_one]; exact hau)) (mul_le_mul_of_nonneg_left (hpos i j) (norm_nonneg _))
      _ = A * auxNorm a + (‖c.kappa‖ * M) * xNorm 2 y := by rw [mul_assoc]
      _ ≤ A * (xNorm 2 y + auxNorm a) + (‖c.kappa‖ * M) * (xNorm 2 y + auxNorm a) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hA.le)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hna) (mul_nonneg (norm_nonneg _) hM.le))
      _ = C * (xNorm 2 y + auxNorm a) := by rw [← add_mul]
  · exact (pi_norm_le_iff_of_nonneg hB).2 fun i => (haV i).trans hauxB

private def Bound3 {E : Type*} [NormedAddCommGroup E] (f : Space3 → E) (B : ℝ) : Prop :=
  MemLp f 3 volume ∧ lpNorm f 3 volume ≤ B

private theorem Bound3.mono {E : Type*} [NormedAddCommGroup E] {f : Space3 → E} {B D : ℝ}
    (h : Bound3 f B) (hBD : B ≤ D) : Bound3 f D := ⟨h.1, h.2.trans hBD⟩

private theorem Bound3.add {f g : Function3} {B D : ℝ}
    (hf : Bound3 f B) (hg : Bound3 g D) : Bound3 (f + g) (B + D) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩

private theorem Bound3.sub {f g : Function3} {B D : ℝ}
    (hf : Bound3 f B) (hg : Bound3 g D) : Bound3 (f - g) (B + D) :=
  ⟨hf.1.sub hg.1, (lpNorm_sub_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩

private theorem Bound3.smul {f : Function3} {B : ℝ} (hf : Bound3 f B) (t : ℝ) :
    Bound3 (t • f) (‖t‖ * B) := by
  refine ⟨hf.1.const_smul t, ?_⟩
  rw [lpNorm_const_smul]
  exact mul_le_mul_of_nonneg_left hf.2 (norm_nonneg t)

private theorem Bound3.sum {ι : Type*} (s : Finset ι) {f : ι → Function3} {B : ι → ℝ}
    (h : ∀ i ∈ s, Bound3 (f i) (B i)) : Bound3 (∑ i ∈ s, f i) (∑ i ∈ s, B i) :=
  ⟨memLp_finsetSum' _ (fun i hi => (h i hi).1),
    (lpNorm_sum_le (fun i hi => (h i hi).1) (by norm_num)).trans
      (Finset.sum_le_sum fun i hi => (h i hi).2)⟩

private theorem Bound3.pi {E : Type*} [NormedAddCommGroup E] {f : Axis → Space3 → E} {B : ℝ}
    (h : ∀ i, Bound3 (f i) B) : Bound3 (fun x i => f i x) (3 * B) := by
  let g (i : Axis) (x : Space3) := ‖f i x‖
  have hg (i : Axis) : Bound3 (g i) B := by
    refine ⟨(h i).1.norm, ?_⟩
    exact (lpNorm_norm (h i).1.aestronglyMeasurable 3).trans_le (h i).2
  have hs := Bound3.sum Finset.univ (fun i _ => hg i)
  refine ⟨MemLp.of_eval fun i => (h i).1, ?_⟩
  calc
    _ ≤ lpNorm (∑ i, g i) 3 volume := by
      refine lpNorm_mono_real hs.1 fun x => ?_
      rw [Finset.sum_apply]
      exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (f i x))).2
        (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f j x)) (Finset.mem_univ i))
    _ ≤ 3 * B := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using hs.2

private theorem Bound3.prod {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space3 → E} {g : Space3 → F} {B D : ℝ} (hf : Bound3 f B) (hg : Bound3 g D) :
    Bound3 (fun x => (f x, g x)) (B + D) := by
  have hF : Bound3 (fun x => ‖f x‖) B :=
    ⟨hf.1.norm, (lpNorm_norm hf.1.aestronglyMeasurable 3).trans_le hf.2⟩
  have hG : Bound3 (fun x => ‖g x‖) D :=
    ⟨hg.1.norm, (lpNorm_norm hg.1.aestronglyMeasurable 3).trans_le hg.2⟩
  have h := hF.add hG
  exact ⟨MemLp.of_fst_snd ⟨hf.1, hg.1⟩, (lpNorm_mono_real h.1
    fun x => max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))).trans h.2⟩

private theorem metricGrad_eq {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hs : Energy.Stationary c y 0 a) (k i j : Axis) :
    (fun x => (baseDensityRates c y a x).metricGrad k i j) =
      kr i j • partialD a.1.1 k + c.kappa • partialD (position y (tt i j)) k := by
  have hu : Differentiable ℝ a.1.1 :=
    ((hs.regular _ (auxiliarySlot_mem a (false, none))).1 1).differentiable one_ne_zero
  have hp := (Energy.position_smooth hy (tt i j)).differentiable (by norm_num)
  funext x
  change partialD (fun p => (1 + a.1.1 p) * kr i j + c.kappa * position y (tt i j) p) k x = _
  unfold partialD
  rw [fderiv_fun_add ((hu.const_add 1).mul_const (kr i j) x) (hp.const_mul c.kappa x),
    fderiv_mul_const (hu.const_add 1 x) (kr i j), fderiv_const_add,
    fderiv_const_mul (hp x)]
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The physical first-order rates are in L³, with a uniform linear bound
for every stationary auxiliary satisfying the strong slot norms. -/
theorem baseDensityRates_lpNorm_three (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (y : Amp) (a : Aux) (R : ℝ),
      SmoothEnergy y → Energy.Stationary c y 0 a → smallAux R a →
      MemLp (fun x => (baseDensityRates c y a x).coords) 3 volume ∧
      lpNorm (fun x => (baseDensityRates c y a x).coords) 3 volume ≤
        C * (xNorm 2 y + auxNorm a) := by
  obtain ⟨M, hM, hfield⟩ := physicalFields_l3_xNorm_two
  obtain ⟨A, hA, haux⟩ := auxField_pointwise_l3_auxNorm
  let G := A + ‖c.kappa‖ * M
  let P := ‖c.kappa⁻¹‖ * M + 2 * A + (2 / 3) * (3 * A)
  refine ⟨27 * G + 9 * P + 4 * M + 12 * A, by dsimp [G, P]; positivity, ?_⟩
  intro y a R hy hs ha
  let S := xNorm 2 y + auxNorm a
  have hn := xNorm_nonneg' y
  have hna := auxNorm_nonneg' a
  have hS : 0 ≤ S := add_nonneg hn hna
  have hval (f : Function3) (hf : MemLp f 3 volume)
      (h : eLpNorm f 3 volume ≤ ENNReal.ofReal (M * xNorm 2 y)) : Bound3 f (M * S) := by
    refine ⟨hf, ?_⟩
    rw [← toReal_eLpNorm]
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (mul_nonneg hM.le hn)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hna) hM.le)
  have hv (i : Component) : Bound3 (velocity y i) (M * S) :=
    hval _ (hfield y hy i).1.1 (hfield y hy i).1.2
  have hq (i : Component) (k : Axis) : Bound3 (partialD (position y i) k) (M * S) :=
    hval _ ((hfield y hy i).2 k).1 ((hfield y hy i).2 k).2
  have hD (f : Function3) (hf : f ∈ auxFields a) (i : Axis) : Bound3 (partialD f i) (A * S) := by
    have h := (haux hs ha f hf).2 i
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hA.le)⟩
  have hu (i : Axis) : Bound3 (partialD a.1.1 i) (A * S) :=
    hD _ (auxiliarySlot_mem a (false, none)) i
  have hY (i j : Axis) : Bound3 (partialD (a.1.2 j) i) (A * S) :=
    hD _ (auxiliarySlot_mem a (false, some j)) i
  have hdiv : Bound3 (∑ k, partialD (a.1.2 k) k) (3 * (A * S)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Bound3.sum Finset.univ (fun k _ => hY k k)
  have hG (k i j : Axis) : Bound3 (fun x => (baseDensityRates c y a x).metricGrad k i j) (G * S) := by
    rw [metricGrad_eq hy hs]
    refine (((hu k).smul (kr i j)).add ((hq (tt i j) k).smul c.kappa)).mono ?_
    calc
      _ ≤ 1 * (A * S) + ‖c.kappa‖ * (M * S) :=
        add_le_add (mul_le_mul_of_nonneg_right (kr_norm_le_one i j) (mul_nonneg hA.le hS)) le_rfl
      _ = G * S := by dsimp [G]; ring
  have hP (i j : Axis) : Bound3 (fun x => (baseDensityRates c y a x).momentum i j) (P * S) := by
    have he : (fun x => (baseDensityRates c y a x).momentum i j) =
        c.kappa⁻¹ • velocity y (tt i j) + partialD (a.1.2 j) i + partialD (a.1.2 i) j -
          (2 / 3 * kr i j) • (∑ k, partialD (a.1.2 k) k) := by
      funext x
      simp only [baseDensityRates, densityRates, Fields.momentum, Energy.data, Energy.potentials,
        Matrix.of_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [div_eq_inv_mul]
    rw [he]
    refine (((((hv (tt i j)).smul c.kappa⁻¹).add (hY i j)).add (hY j i)).sub
      (hdiv.smul (2 / 3 * kr i j))).mono ?_
    have hkr : ‖(2 / 3 : ℝ) * kr i j‖ ≤ 2 / 3 := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact (mul_le_mul_of_nonneg_left (kr_norm_le_one i j) (by norm_num)).trans_eq (mul_one _)
    calc
      _ ≤ ‖c.kappa⁻¹‖ * (M * S) + A * S + A * S + (2 / 3) * (3 * (A * S)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hkr
          (mul_nonneg (by norm_num) (mul_nonneg hA.le hS)))
      _ = P * S := by dsimp [P]; ring
  have hN (i : Axis) : Bound3 (partialD a.2.1 i) (A * S) :=
    hD _ (auxiliarySlot_mem a (true, none)) i
  have hV (i j : Axis) : Bound3 (partialD (a.2.2 j) i) (A * S) :=
    hD _ (auxiliarySlot_mem a (true, some j)) i
  have H := (Bound3.pi fun k => Bound3.pi fun i => Bound3.pi (hG k i)).prod
    ((Bound3.pi fun i => Bound3.pi (hP i)).prod
      ((hv sc).prod ((Bound3.pi (hq sc)).prod
        ((Bound3.pi hN).prod (Bound3.pi fun i => Bound3.pi (hV i))))))
  exact H.mono (by change _ ≤ _ * S; ring_nf; rfl)

end QG.Scalar.Geometry
