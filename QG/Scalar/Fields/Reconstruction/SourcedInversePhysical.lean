import QG.Scalar.Geometry.Dirichlet.PerturbAction
import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import QG.Geometry.Constraints.Morrey

/-! Bounds on the physical coefficient coordinates of the canonical
first-order density in the strong energy and auxiliary norms. -/

noncomputable section
open Filter Metric Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.SmallBranch

set_option synthInstance.maxSize 1024

private theorem lpNorm_ball_four_le {f : Function3} (hf : MemLp f 6 volume) (x : Space3) :
    lpNorm f 4 (volume.restrict (ball x 1)) ≤
      (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal * lpNorm f 6 volume := by
  let μ := volume.restrict (ball x 1)
  have hμ : μ univ = volume (ball (0 : Space3) 1) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (μ := μ)
    (by norm_num) hf.aestronglyMeasurable.restrict
  have he : eLpNorm f 4 μ ≤ eLpNorm f 6 volume * volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ) := by
    simp only [hμ, ENNReal.toReal_ofNat, show 1 / (4 : ℝ) - 1 / 6 = 1 / 12 by norm_num] at h
    refine h.trans ?_
    gcongr
    exact Measure.restrict_le_self
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne) he

private theorem lpNorm_three_le_of_two_and_six {f : Function3} (h₂ : MemLp f 2 volume)
    (h₆ : MemLp f 6 volume) :
    MemLp f 3 volume ∧ lpNorm f 3 volume ≤ max (lpNorm f 2 volume) (lpNorm f 6 volume) := by
  let : ENNReal.HolderTriple 2 6 (3/2) := by
    have h : Real.HolderTriple 2 6 (3/2) := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  have hr : ((3 / 2 : ℝ≥0∞) * ENNReal.ofReal (↑(2 : ℕ) : ℝ)) = 3 := by
    rw [ENNReal.ofReal_natCast, Nat.cast_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hs := eLpNorm_norm_rpow (μ := volume) (p := (3/2)) (q := (↑(2 : ℕ) : ℝ))
    f h₂.aestronglyMeasurable (by norm_num)
  rw [hr, ENNReal.rpow_natCast] at hs
  have he : eLpNorm (f*f) (3/2) volume = eLpNorm f 3 volume ^ (2 : ℕ) := by
    have heq : (fun x => ‖f x‖ ^ (↑(2 : ℕ) : ℝ)) = f*f := by
      funext x
      rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs, Pi.mul_apply, _root_.sq]
    rwa [heq] at hs
  have hg : MemLp (f*f) (3/2) volume := h₂.mul h₆
  have hmem : MemLp f 3 volume := by
    have ht := hg.eLpNorm_lt_top
    rw [he, ENNReal.pow_lt_top_iff] at ht
    exact ht.resolve_right (by norm_num)
  have hprod := spatial_lpNorm_mul (r := 3/2) h₂ h₆
  rw [← toReal_eLpNorm, he, ENNReal.toReal_pow] at hprod
  have hle : lpNorm f 3 volume ^ 2 ≤ max (lpNorm f 2 volume) (lpNorm f 6 volume) ^ 2 := by
    refine hprod.trans ?_
    rw [_root_.sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) lpNorm_nonneg
      (lpNorm_nonneg.trans (le_max_left _ _))
  exact ⟨hmem, le_of_sq_le_sq hle ((lpNorm_nonneg (f := f) (p := 2) (μ := volume)).trans (le_max_left _ _))⟩

private theorem auxDerivative_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (j : Fin 3) (α : Fin (j.val+1) → Axis) :
    MemLp (spatialDerivative f (List.ofFn α)) 2 volume ∧
      lpNorm (spatialDerivative f (List.ofFn α)) 2 volume ≤ auxNorm a := by
  obtain ⟨k, hk, hslot⟩ := List.mem_iff_getElem.mp hf
  have hlen : (auxFields a).length = 8 := by simp [auxFields]
  let p : AuxCoordinate := (⟨k, hlen ▸ hk⟩, ⟨j, α⟩)
  have he : derivative a p = spatialDerivative f (List.ofFn α) := by
    simp [derivative, p, List.getElem?_eq_getElem hk, hslot]
  rw [← he]
  refine ⟨ha.1 p, ?_⟩
  have hp : lpNorm (derivative a p) 2 volume = ‖auxCoordinates a p‖ := by
    rw [auxCoordinates, dite_eq_left (ha.1 p), Lp.norm_toLp]
    rfl
  rw [hp, auxNorm]
  exact Finset.single_le_sum (fun k _ => norm_nonneg (auxCoordinates a k)) (Finset.mem_univ p)

private theorem auxGradient_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (i : Axis) :
    MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ auxNorm a := by
  simpa [List.ofFn_succ, spatialDerivative] using
    auxDerivative_l2 ha hf (0 : Fin 3) (fun _ => i)

private theorem auxHessian_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (i j : Axis) :
    MemLp (partialD (partialD f i) j) 2 volume ∧
      lpNorm (partialD (partialD f i) j) 2 volume ≤ auxNorm a := by
  simpa [List.ofFn_succ, spatialDerivative] using
    auxDerivative_l2 ha hf (1 : Fin 3) (fun k => if k = 0 then j else i)

private theorem lpNorm_six_bound_of_directions {f : Function3} {D : ℝ} (hf : ContDiff ℝ 1 f)
    (h : MemLp f 2 volume ∨ MemLp f 6 volume)
    (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ D) :
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ (3 * compactSobolevConstant) * D := by
  obtain ⟨hm, hs⟩ := sobolev_l6_of_memLp hf (fun i => (hd i).1) h
  have hb : ∑ i : Axis, lpNorm (partialD f i) 2 volume ≤ 3 * D := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hd i).2)
  refine ⟨hm, hs.trans ?_⟩
  calc
    _ ≤ compactSobolevConstant * (3 * D) := mul_le_mul_of_nonneg_left hb compactSobolevConstant_nonneg
    _ = _ := by ring

/-- The actual stationary auxiliary slots have uniform pointwise control
and uniform physical L³ control of their first spatial derivatives. -/
private theorem auxField_pointwise_l3_auxNorm_at_source :
    ∃ K > (0 : ℝ), ∀ {c : Constants} {y : Amp} {a : Aux} {R : ℝ} {src : Space3 → Tensor},
      QG.Canonical.Energy.Stationary c y src a → smallAux R a →
      ∀ f ∈ auxFields a, (∀ x, ‖f x‖ ≤ K * auxNorm a) ∧
        ∀ i, MemLp (partialD f i) 3 volume ∧ lpNorm (partialD f i) 3 volume ≤ K * auxNorm a := by
  obtain ⟨M, hM, hMorrey⟩ := exists_morrey_ball_constant
  let V := (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal
  let S := 3 * compactSobolevConstant
  let K := 1 + M * (4 * V * S) + S
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := mul_nonneg (by norm_num) compactSobolevConstant_nonneg
  have hK₁ : M * (4 * V * S) ≤ K := by
    dsimp only [K]
    linarith only [hS]
  have hK₂ : max 1 S ≤ K := by
    apply max_le
    · dsimp only [K]
      linarith only [hS, mul_nonneg hM.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hV) hS)]
    · dsimp only [K]
      linarith only [mul_nonneg hM.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hV) hS)]
  refine ⟨K, zero_lt_one.trans_le ((le_max_left 1 S).trans hK₂), ?_⟩
  intro c y a R src hstat ha f hf
  have hd := auxGradient_l2 ha hf
  have hs (n : ℕ) := (hstat.regular f hf).1 n
  have h6 := lpNorm_six_bound_of_directions (hs 1) (Or.inr (hstat.dirichlet f hf)) hd
  have hg (i : Axis) := lpNorm_six_bound_of_directions
    (partialD_smooth (m := 1) (hs 2) i) (Or.inl (hd i).1) (auxHessian_l2 ha hf i)
  have hA : 0 ≤ auxNorm a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  constructor
  · intro x
    have hm := hMorrey f (hs 1) x 1 zero_lt_one
    simp only [Real.one_rpow, one_mul, toReal_eLpNorm] at hm
    have hF : lpNorm f 4 (volume.restrict (ball x 1)) ≤ V * (S * auxNorm a) :=
      (lpNorm_ball_four_le h6.1 x).trans (mul_le_mul_of_nonneg_left h6.2 hV)
    have hD (i : Axis) : lpNorm (partialD f i) 4 (volume.restrict (ball x 1)) ≤ V * (S * auxNorm a) :=
      (lpNorm_ball_four_le (hg i).1 x).trans (mul_le_mul_of_nonneg_left (hg i).2 hV)
    have hSum : (∑ i : Axis, lpNorm (partialD f i) 4 (volume.restrict (ball x 1))) ≤
        3 * (V * (S * auxNorm a)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
    calc
      _ ≤ M * (V * (S * auxNorm a) + 3 * (V * (S * auxNorm a))) :=
        hm.trans (mul_le_mul_of_nonneg_left (add_le_add hF hSum) hM.le)
      _ = (M * (4 * V * S)) * auxNorm a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK₁ hA
  · intro i
    obtain ⟨hi, h₃⟩ := lpNorm_three_le_of_two_and_six (hd i).1 (hg i).1
    refine ⟨hi, h₃.trans ?_⟩
    apply max_le
    · have h := mul_le_mul_of_nonneg_right ((le_max_left 1 S).trans hK₂) hA
      rw [one_mul] at h
      exact (hd i).2.trans h
    · exact (hg i).2.trans (mul_le_mul_of_nonneg_right ((le_max_right 1 S).trans hK₂) hA)

private theorem kr_norm_le_one (i j : Axis) : ‖kr i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [kr, h]

private theorem xNorm_nonneg' (y : Amp) : 0 ≤ xNorm 2 y := by
  unfold xNorm normAmp
  positivity

private theorem auxNorm_nonneg' (a : Aux) : 0 ≤ auxNorm a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The metric, lapse correction and shift are uniformly close to their
vacuum values at every spatial point. -/
theorem baseDensityValues_pointwise_at_source (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (y : Amp) (a : Aux) (R : ℝ) (src : Space3 → Tensor),
      SmoothEnergy y → Energy.Stationary c y src a → smallAux R a →
      ∀ x, ‖(baseDensityValues c y a x).coords - ((fun i j => kr i j), 0, 0)‖ ≤
        C * (xNorm 2 y + auxNorm a) := by
  obtain ⟨M, hM, hpoint⟩ := pointwiseFields_xNorm_two
  obtain ⟨A, hA, haux⟩ := auxField_pointwise_l3_auxNorm_at_source
  let C := A + ‖c.kappa‖ * M
  have hC : 0 < C := add_pos_of_pos_of_nonneg hA (mul_nonneg (norm_nonneg _) hM.le)
  refine ⟨C, hC, fun y a R src hy hs ha x => ?_⟩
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

private theorem metricGrad_eq {c : Constants} {y : Amp} {a : Aux} {src : Space3 → Tensor}
    (hy : SmoothEnergy y) (hs : Energy.Stationary c y src a) (k i j : Axis) :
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
theorem baseDensityRates_lpNorm_three_at_source (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (y : Amp) (a : Aux) (R : ℝ) (src : Space3 → Tensor),
      SmoothEnergy y → Energy.Stationary c y src a → smallAux R a →
      MemLp (fun x => (baseDensityRates c y a x).coords) 3 volume ∧
      lpNorm (fun x => (baseDensityRates c y a x).coords) 3 volume ≤
        C * (xNorm 2 y + auxNorm a) := by
  obtain ⟨M, hM, hfield⟩ := physicalFields_l3_xNorm_two
  obtain ⟨A, hA, haux⟩ := auxField_pointwise_l3_auxNorm_at_source
  let G := A + ‖c.kappa‖ * M
  let P := ‖c.kappa⁻¹‖ * M + 2 * A + (2 / 3) * (3 * A)
  refine ⟨27 * G + 9 * P + 4 * M + 12 * A, by dsimp [G, P]; positivity, ?_⟩
  intro y a R src hy hs ha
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

end QG.Scalar.Fields
