import QG.Scalar.Measurements.Area.Synthesis.Readback
import QG.Boson.Gaussian.Wick

/-! Real white fields on the actual Segal carrier, including their Gaussian
law and the ordinary displacement multiplier. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

private theorem whiteLinear_exists (b : WhiteBasis) (u : realFrameSpace) :
    ∃ g : Lp ℝ 2 Gaussian.law,
      Tendsto (Gaussian.wickVector (fun _ _ => 0) (fun i => ⟪b i,u⟫_ℝ) 0) atTop (𝓝 g) := by
  have hu : Summable (fun i : ℕ => ⟪b i,u⟫_ℝ ^ 2) := by
    simpa only [b.repr_apply_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
      (lp.memℓp (b.repr u)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  obtain ⟨g, hg, _⟩ := Gaussian.wickVector_limit (fun _ _ => 0) (fun i => ⟪b i,u⟫_ℝ) 0
    (fun _ _ => rfl) (by simp) hu
  exact ⟨g, hg⟩

/-- The white linear coordinate is the `L²` limit of its real frame
prefixes with respect to the original standard Gaussian product. -/
def whiteLinear (b : WhiteBasis) (u : realFrameSpace) : Lp ℝ 2 Gaussian.law :=
  (whiteLinear_exists b u).choose

private theorem whiteLinear_tendsto (b : WhiteBasis) (u : realFrameSpace) :
    Tendsto (Gaussian.wickVector (fun _ _ => 0) (fun i => ⟪b i,u⟫_ℝ) 0) atTop
      (𝓝 (whiteLinear b u)) := (whiteLinear_exists b u).choose_spec

private theorem assemble_smul (b : WhiteBasis) {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    assemble b (t • a) = t • assemble b a := by
  simp only [Boson.assemble, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

variable {K : Hilbert}

/-- A real white displacement is exactly multiplication by the character
of the white coordinate, on every vector in the ordinary carrier. -/
theorem gaussian_configuration_mul (S : Sectors K) (b : WhiteBasis) (u : realFrameSpace)
    (t : ℝ) (v : K.E) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (S.M (t • u) v) x =
      Complex.exp (-Complex.I * t * (whiteLinear b u x)) * S.gaussian b v x := by
  let P := Gaussian.wickVector (fun _ _ => 0) (fun i => ⟪b i,u⟫_ℝ) 0
  obtain ⟨m, hm, hmx⟩ := (tendstoInMeasure_of_tendsto_Lp (whiteLinear_tendsto b u)).exists_seq_tendsto_ae
  have hl : Tendsto (fun n => S.gaussian b (S.M (t • project b (m n) u) v)) atTop
      (𝓝 (S.gaussian b (S.M (t • u) v))) :=
    (((S.gaussian b).continuous.comp (S.M_continuous v)).continuousAt.tendsto.comp
      ((project_tendsto b u).const_smul t)).comp hm.tendsto_atTop
  obtain ⟨n, hn, hnx⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hFinite (j : ℕ) : ∀ᵐ x ∂Gaussian.law, S.gaussian b (S.M (t • project b j u) v) x =
      Complex.exp (-Complex.I * t * (P j x)) * S.gaussian b v x := by
    let a := t • readout b j u
    have hA : assemble b a = t • project b j u := assemble_smul b (readout b j u) t
    rw [← hA, ← S.joint_M b j a]
    filter_upwards [S.gaussian_bounded b (gaussBB a) v,
      Gaussian.wickVector_ae (fun _ _ => 0) (fun i => ⟪b i,u⟫_ℝ) 0 j] with x hx hp
    rw [hx]
    change P j x = _ at hp
    rw [hp]
    congr 2
    simp only [gaussChar, a, Pi.smul_apply, smul_eq_mul, Function.comp_apply, wickPrefix,
      wickPoly, wickQuad, zero_mul, Finset.sum_const_zero, zero_add, add_zero, wickLinear, readout]
    simp only [mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul, neg_mul]
  filter_upwards [hmx, hnx, ae_all_iff.mpr hFinite] with x hx hy hE
  have hC : Continuous (fun s : ℝ => Complex.exp (-Complex.I * t * (s : ℂ))) := by fun_prop
  exact tendsto_nhds_unique (hy.congr fun i => hE (m (n i)))
    (((hC.tendsto _).comp (hx.comp hn.tendsto_atTop)).mul_const _)

/-- Each white linear coordinate has its exact centered Gaussian law. -/
theorem whiteLinear_law (S : Sectors K) (b : WhiteBasis) (u : realFrameSpace) :
    Gaussian.law.map (whiteLinear b u : (ℕ → ℝ) → ℝ) =
      gaussianReal 0 (‖u‖^2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  have hu : AEMeasurable (whiteLinear b u : (ℕ → ℝ) → ℝ) Gaussian.law :=
    (Lp.memLp _).aestronglyMeasurable.aemeasurable
  have hChar : ⟪S.vac,S.M (-t • u) S.vac⟫_ℂ =
      ∫ x, Complex.exp ((t : ℂ) * (whiteLinear b u x : ℂ) * Complex.I) ∂Gaussian.law := by
    rw [← (S.gaussian b).inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [gaussian_configuration_mul S b u (-t) S.vac, S.gaussian_vac b] with x hx hv
    simp only [hx, hv, Pi.one_apply, mul_one, RCLike.inner_apply, map_one, Complex.ofReal_neg]
    congr 1
    ring
  rw [charFun_apply_real, integral_map hu (by fun_prop), ← hChar, S.M_expect,
    norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg ‖u‖)]
  push_cast
  congr 1
  ring

theorem whiteLinear_memLp (S : Sectors K) (b : WhiteBasis) (u : realFrameSpace)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (whiteLinear b u : (ℕ → ℝ) → ℝ) p Gaussian.law := by
  have hm : AEMeasurable (whiteLinear b u : (ℕ → ℝ) → ℝ) Gaussian.law :=
    (Lp.memLp _).aestronglyMeasurable.aemeasurable
  rw [← Function.id_comp (whiteLinear b u : (ℕ → ℝ) → ℝ), ← memLp_map_measure_iff]
  · rw [whiteLinear_law S b u]
    exact memLp_id_gaussianReal' p hp
  · exact aestronglyMeasurable_id
  · exact hm

end QG.Scalar.Measurements.Area.Synthesis
