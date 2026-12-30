import QG.Scalar.Scattering.Radial.OccupationRestMeasure
import QG.Scalar.Scattering.Radial.RadialChartDerivative
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.CrossProduct

/-! Analyticity of signed group energies on almost every Cartesian radial fibre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private shellAt_radial_explicit from QG.Scalar.Scattering.Radial.RadialChartDerivative

private theorem fieldRadial_analytic_sqrt {f : ℝ → ℝ} {y : ℝ}
    (hf : AnalyticAt ℝ f y) (hy : 0 < f y) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) y := by
  have h : AnalyticAt ℝ (fun t => Real.exp (Real.log (f t) * (1 / 2 : ℝ))) y :=
    ((hf.log hy).mul analyticAt_const).rexp'
  refine h.congr ((hf.continuousAt.eventually (Ioi_mem_nhds hy)).mono fun t ht => ?_)
  change Real.exp (Real.log (f t) * (1 / 2 : ℝ)) = Real.sqrt (f t)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

private theorem fieldRadial_analytic_norm {f : ℝ → Space3} {y : ℝ}
    (hf : AnalyticAt ℝ f y) (hy : f y ≠ 0) :
    AnalyticAt ℝ (fun t => ‖f t‖) y := by
  have hs : AnalyticAt ℝ (fun t => ⟪f t, f t⟫_ℝ) y :=
    ((innerSL ℝ (E := Space3)).analyticAt_bilinear (f y, f y)).comp₂ hf hf
  have hp : 0 < ⟪f y, f y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    fieldRadial_analytic_sqrt hs hp

/-- The sum of the reconstructed active legs and the fixed spectator sum
in one signed block, with the block sign omitted. -/
def fieldRadialBlockVector (ϑ : Cutoff) (P q b : Space3) (a y : ℝ) : Space3 :=
  massAt ϑ y • q + (a + ⟪P, q⟫_ℝ / ((momentumAt ϑ P y).1 + massAt ϑ y)) • P + b

theorem fieldRadialBlockVector_eq (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (s : Finset (Fin (2+m+n))) (P : Space3) (u : Shell (2+m)) (k : Shell n) (y : ℝ) :
    let A := Finset.univ.filter (fun i : Fin (2+m) => i.castAdd n ∈ s)
    let B := Finset.univ.filter (fun i : Fin n => i.natAdd (2+m) ∈ s)
    (∑ i ∈ s, c.hbar • (Fin.append
      (c.hbar⁻¹ • shellAt u (massAt ϑ y) (momentumAt ϑ P y)) k) i) =
      fieldRadialBlockVector ϑ P (∑ i ∈ A, u i) (∑ i ∈ B, c.hbar • k i)
        (∑ i ∈ A, ‖u i‖) y := by
  intro A B
  let p := shellAt u (massAt ϑ y) (momentumAt ϑ P y)
  have hsplit :
      (∑ i ∈ s, c.hbar • (Fin.append (c.hbar⁻¹ • p) k) i) =
        (∑ i ∈ A, p i) + ∑ i ∈ B, c.hbar • k i := by
    calc
      _ = ∑ i : Fin (2+m+n), if i ∈ s then c.hbar • (Fin.append (c.hbar⁻¹ • p) k) i else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        simp only [A, B, Fin.sum_univ_add, Finset.sum_filter, Fin.append_left, Fin.append_right,
          Pi.smul_apply, smul_inv_smul₀ c.quantum.ne']
  rw [hsplit]
  congr 1
  simp only [p, shellAt_radial_explicit, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, ← inner_sum, ← Finset.sum_div]

private theorem fieldRadial_block_analytic (ϑ : Cutoff) (P q b : Space3) (a : ℝ) :
    AnalyticOnNhd ℝ (fieldRadialBlockVector ϑ P q b a) univ := by
  intro y _
  let M := massAt ϑ
  let E := fun y => (momentumAt ϑ P y).1
  have hM : AnalyticAt ℝ M y := analyticAt_const.mul analyticAt_rexp
  have hE : AnalyticAt ℝ E y := by
    have h : AnalyticAt ℝ (fun v => ‖P‖ ^ 2 + M v ^ 2) y :=
      analyticAt_const.add (hM.pow 2)
    exact fieldRadial_analytic_sqrt h (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (massAt_pos ϑ y)))
  have hn : E y + M y ≠ 0 :=
    (add_pos ((norm_nonneg _).trans_lt (momentumAt_future ϑ P y)) (massAt_pos ϑ y)).ne'
  have hA : AnalyticAt ℝ (fun v => a + ⟪P,q⟫_ℝ / (E v + M v)) y :=
    analyticAt_const.add (analyticAt_const.div (hE.add hM) hn)
  exact ((hM.smul analyticAt_const).add (hA.smul analyticAt_const)).add analyticAt_const

private def fieldRadialCross (q P : Space3) : Space3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp q) (WithLp.ofLp P))

private theorem fieldRadial_continuous_cross :
    Continuous (fun z : Space3 × Space3 => fieldRadialCross z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

theorem fieldRadial_ae_off_span (q : Space3) (hq : q ≠ 0) :
    ∀ᵐ P : Space3 ∂volume, P ∉ Submodule.span ℝ ({q} : Set Space3) := by
  let S := Submodule.span ℝ ({q} : Set Space3)
  have hS : S ≠ ⊤ := by
    intro he
    have hd : Module.finrank ℝ S = 1 := finrank_span_singleton hq
    rw [he, finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  rw [ae_iff]
  simp only [not_not]
  change volume (S : Set Space3) = 0
  exact Measure.addHaar_submodule volume S hS

private theorem fieldRadial_cross_ne {q P : Space3} (hq : q ≠ 0)
    (hP : P ∉ Submodule.span ℝ ({q} : Set Space3)) : fieldRadialCross q P ≠ 0 := by
  have hq' : WithLp.ofLp q ≠ 0 := by simpa using hq
  have h : crossProduct (WithLp.ofLp q) (WithLp.ofLp P) ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' hq']
    intro a ha
    apply hP
    exact Submodule.mem_span_singleton.mpr ⟨a, WithLp.ofLp_injective 2 ha⟩
  exact fun he => h (congrArg WithLp.ofLp he)

private theorem fieldRadial_cross_orthogonal (q P : Space3) :
    ⟪fieldRadialCross q P, q⟫_ℝ = 0 ∧ ⟪fieldRadialCross q P, P⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, fieldRadialCross, WithLp.ofLp_toLp, dot_self_cross, dot_cross_self,
    and_self]

private theorem fieldRadial_ae_spectator_sum (c : Constants) {n : ℕ}
    (s : Finset (Fin n)) (hs : s.Nonempty) (N : Space3) (hN : N ≠ 0) :
    ∀ᵐ k : Shell n ∂volume, ⟪N, ∑ i ∈ s, c.hbar • k i⟫_ℝ ≠ 0 := by
  classical
  let T : Shell n →ₗ[ℝ] Space3 := c.hbar • ∑ i ∈ s, LinearMap.proj i
  let L := (innerSL ℝ N).toLinearMap.comp T
  have hL (k : Shell n) : L k = ⟪N, ∑ i ∈ s, c.hbar • k i⟫_ℝ := by
    simp only [L, T, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, Finset.smul_sum]
  obtain ⟨j, hj⟩ := hs
  have hp : L.ker ≠ ⊤ := by
    intro h
    have hz : L (Pi.single j N) = 0 := LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top)
    rw [hL, Finset.sum_eq_single_of_mem j hj (fun i _ hi => by simp [Pi.single_eq_of_ne hi]),
      Pi.single_eq_same, real_inner_smul_right, real_inner_self_eq_norm_sq] at hz
    exact (mul_ne_zero c.quantum.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hN))) hz
  rw [ae_iff]
  simp only [← hL, not_ne_iff, ← LinearMap.mem_ker]
  change volume (L.ker : Set (Shell n)) = 0
  exact Measure.addHaar_submodule volume L.ker hp

private theorem fieldRadial_block_ne_noSpectator (ϑ : Cutoff) (P q : Space3)
    (a : ℝ) (h : fieldRadialCross q P ≠ 0) (y : ℝ) :
    fieldRadialBlockVector ϑ P q 0 a y ≠ 0 := by
  have hn : crossProduct (WithLp.ofLp P) (WithLp.ofLp q) ≠ 0 := by
    rw [← cross_anticomm, neg_ne_zero]
    exact fun he => h (WithLp.ofLp_injective 2 he)
  intro he
  have hz := congrArg (fun v : Space3 => crossProduct (WithLp.ofLp P) (WithLp.ofLp v)) he
  simp only [fieldRadialBlockVector, add_zero, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
    map_add, map_smul, map_zero, cross_self, smul_zero] at hz
  exact (smul_ne_zero (massAt_pos ϑ y).ne' hn) hz

private theorem fieldRadial_block_ne_spectator (ϑ : Cutoff) (P q b : Space3)
    (a : ℝ) (h : ⟪fieldRadialCross q P, b⟫_ℝ ≠ 0) (y : ℝ) :
    fieldRadialBlockVector ϑ P q b a y ≠ 0 := by
  obtain ⟨hq, hP⟩ := fieldRadial_cross_orthogonal q P
  intro he
  have hz := congrArg (fun v : Space3 => ⟪fieldRadialCross q P, v⟫_ℝ) he
  simp only [fieldRadialBlockVector, inner_add_right, real_inner_smul_right, hq, hP, mul_zero,
    zero_add, inner_zero_right] at hz
  exact h hz

private theorem fieldRadial_block_norm_ae (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (A : Finset (Fin (2+m))) (B : Finset (Fin n)) :
    ∀ᵐ z ∂(volume : Measure (Shell n)).prod ((volume : Measure Space3).prod (occupationRestMeasure m)),
      AnalyticOnNhd ℝ
        (fun y => ‖fieldRadialBlockVector ϑ z.2.1 (∑ i ∈ A, z.2.2 i)
          (∑ i ∈ B, c.hbar • z.1 i) (∑ i ∈ A, ‖z.2.2 i‖) y‖) univ := by
  classical
  let ν := (volume : Measure (Shell n))
  let σ := (volume : Measure Space3)
  let τ := occupationRestMeasure m
  let : IsFiniteMeasure τ := finite_occupationRestMeasure m
  let : SigmaFinite σ := by dsimp [σ]; infer_instance
  let : SigmaFinite ν := by dsimp [ν]; infer_instance
  let Q (u : Shell (2+m)) := ∑ i ∈ A, u i
  let D (k : Shell n) := ∑ i ∈ B, c.hbar • k i
  let G (u : Shell (2+m)) (P : Space3) (k : Shell n) : Prop :=
    Q u = 0 ∨ fieldRadialCross (Q u) P ≠ 0 ∧
      (B = ∅ ∨ ⟪fieldRadialCross (Q u) P, D k⟫_ℝ ≠ 0)
  have hmQ : Continuous Q := by dsimp only [Q]; fun_prop
  have hmD : Continuous D := by dsimp only [D]; fun_prop
  have hmG {X : Type} [MeasurableSpace X] {f : X → Shell (2+m)} {g : X → Space3}
      {k : X → Shell n} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
      MeasurableSet {x | G (f x) (g x) (k x)} := by
    have hQ := hmQ.measurable.comp hf
    have hC := fieldRadial_continuous_cross.measurable.comp (hQ.prodMk hg)
    have hD := hmD.measurable.comp hk
    have hB : MeasurableSet {x : X | B = ∅} := by
      by_cases he : B = ∅ <;> simp [he]
    change MeasurableSet ({x | Q (f x) = 0} ∪
      ({x | fieldRadialCross (Q (f x)) (g x) = 0}ᶜ ∩
        ({x | B = ∅} ∪ {x | ⟪fieldRadialCross (Q (f x)) (g x), D (k x)⟫_ℝ = 0}ᶜ)))
    exact (measurableSet_eq_fun hQ measurable_const).union
      ((measurableSet_eq_fun hC measurable_const).compl.inter
        (hB.union (measurableSet_eq_fun (hC.inner hD) measurable_const).compl))
  have hFibre (u : Shell (2+m)) : ∀ᵐ P ∂σ, ∀ᵐ k ∂ν, G u P k := by
    by_cases hQ : Q u = 0
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Or.inl hQ
    filter_upwards [fieldRadial_ae_off_span (Q u) hQ] with P hP
    have hC := fieldRadial_cross_ne hQ hP
    by_cases hs : B = ∅
    · exact Eventually.of_forall fun _ => Or.inr ⟨hC, Or.inl hs⟩
    filter_upwards [fieldRadial_ae_spectator_sum c B (Finset.nonempty_iff_ne_empty.mpr hs) _ hC] with k hk
    exact Or.inr ⟨hC, Or.inr hk⟩
  have hGood : ∀ᵐ z ∂ν.prod (σ.prod τ), G z.2.2 z.2.1 z.1 := by
    have hm : MeasurableSet {z : Shell n × Space3 × Shell (2+m) | G z.2.2 z.2.1 z.1} := by
      apply hmG <;> fun_prop
    have hm' : MeasurableSet {z : (Space3 × Shell (2+m)) × Shell n | G z.1.2 z.1.1 z.2} := by
      apply hmG <;> fun_prop
    have hmSections : MeasurableSet {z : Space3 × Shell (2+m) | ∀ᵐ k ∂ν, G z.2 z.1 k} :=
      measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hm'.compl) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    apply (Measure.ae_prod_iff_ae_ae hmSections).mpr
    exact (Measure.ae_ae_comm hmSections).mpr (Eventually.of_forall hFibre)
  filter_upwards [hGood] with z hz
  let a := ∑ i ∈ A, ‖z.2.2 i‖
  let P := z.2.1
  let Q₀ := Q z.2.2
  let b := D z.1
  change AnalyticOnNhd ℝ (fun y => ‖fieldRadialBlockVector ϑ P Q₀ b a y‖) univ
  rcases hz with hq | ⟨hC, hs | hS⟩
  · change Q₀ = 0 at hq
    simp only [hq, fieldRadialBlockVector, smul_zero, inner_zero_right, zero_div, add_zero, zero_add]
    exact analyticOnNhd_const
  · have hb : b = 0 := by simp [b, D, hs]
    intro y hy
    exact fieldRadial_analytic_norm (fieldRadial_block_analytic ϑ P Q₀ b a y hy)
      (hb ▸ fieldRadial_block_ne_noSpectator ϑ P Q₀ a hC y)
  · intro y hy
    exact fieldRadial_analytic_norm (fieldRadial_block_analytic ϑ P Q₀ b a y hy)
      (fieldRadial_block_ne_spectator ϑ P Q₀ b a hS y)

/-- Each signed group norm is analytic on the radial line outside a
null set in the spectator, spatial total and rest-shape variables. -/
theorem fieldRadialAnalytic (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) :
    ∀ᵐ z ∂(volume : Measure (Shell n)).prod ((volume : Measure Space3).prod (occupationRestMeasure m)),
      AnalyticOnNhd ℝ (fun y => signedPhaseEnergy c π (Fin.append
        (c.hbar⁻¹ • shellAt z.2.2 (massAt ϑ y) (momentumAt ϑ z.2.1 y)) z.1)) univ := by
  classical
  let μ := (volume : Measure (Shell n)).prod ((volume : Measure Space3).prod (occupationRestMeasure m))
  have hBlock (s : Finset (Fin (2+m+n))) :
      ∀ᵐ z ∂μ, AnalyticOnNhd ℝ (fun y => ‖∑ i ∈ s, c.hbar • (Fin.append
        (c.hbar⁻¹ • shellAt z.2.2 (massAt ϑ y) (momentumAt ϑ z.2.1 y)) z.1) i‖) univ := by
    simp_rw [fieldRadialBlockVector_eq]
    exact fieldRadial_block_norm_ae c ϑ _ _
  filter_upwards [ae_all_iff.mpr hBlock] with z hz
  unfold signedPhaseEnergy
  apply Finset.analyticOnNhd_fun_sum
  intro b _
  exact fun y hy => analyticAt_const.mul (hz b.1 y hy)

end QG.Scalar.Scattering
