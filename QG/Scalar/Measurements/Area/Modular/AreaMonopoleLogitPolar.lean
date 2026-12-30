import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The scalar one-particle modular polar data in ordinary logit frequency coordinates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

private abbrev Freq (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)

open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private logitLp_sq logitMemLp_iff tomita_aemeasurable tomita_congr volume_ac
  measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

/-- The positive scalar modular half-power multiplier. -/
def areaMonopoleLogitHalf (p : ℝ) : ℝ := Real.exp (-(Real.pi * p))

/-- The scalar modular operator multiplier. -/
def areaMonopoleLogitDelta (p : ℝ) : ℝ := Real.exp (-(2 * Real.pi * p))

theorem areaMonopoleLogitHalf_sq (p : ℝ) :
    areaMonopoleLogitHalf p ^ 2 = areaMonopoleLogitDelta p := by
  unfold areaMonopoleLogitHalf areaMonopoleLogitDelta
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem half_continuous : Continuous areaMonopoleLogitHalf := by
  unfold areaMonopoleLogitHalf
  fun_prop

private theorem delta_continuous : Continuous areaMonopoleLogitDelta := by
  unfold areaMonopoleLogitDelta
  fun_prop

private theorem half_pos (p : ℝ) : 0 < areaMonopoleLogitHalf p := Real.exp_pos _

private theorem half_reflect_mul (p : ℝ) :
    areaMonopoleLogitHalf p * areaMonopoleLogitHalf (-p) = 1 := by
  unfold areaMonopoleLogitHalf
  rw [← Real.exp_add, show -(Real.pi * p) + -(Real.pi * -p) = 0 by ring, Real.exp_zero]

/-- Compensated frequency reflection on representatives. -/
def areaMonopoleLogitModularConjFun (v : ℝ → ℂ) (p : ℝ) : ℂ :=
  (areaMonopoleLogitHalf p : ℂ) * areaMonopoleLogitTomita v p

private theorem conjFun_congr {v u : ℝ → ℂ} (h : v =ᵐ[volume] u) :
    areaMonopoleLogitModularConjFun v =ᵐ[volume] areaMonopoleLogitModularConjFun u := by
  filter_upwards [tomita_congr h] with p hp
  rw [areaMonopoleLogitModularConjFun, areaMonopoleLogitModularConjFun, hp]

private theorem conjFun_involutive : Function.Involutive areaMonopoleLogitModularConjFun := by
  intro v
  funext p
  simp only [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, map_mul, Complex.conj_ofReal,
    neg_neg, starRingEnd_self_apply, ← mul_assoc, ← Complex.ofReal_mul, half_reflect_mul,
    Complex.ofReal_one, one_mul]

private theorem conjFun_sq (c : Constants) (v : ℝ → ℂ) (p : ℝ) :
    areaMonopoleLogitWeight c p * ‖areaMonopoleLogitModularConjFun v p‖^2 =
      areaMonopoleLogitWeight c (-p) * ‖v (-p)‖^2 := by
  rw [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (half_pos p).le, Complex.norm_conj, mul_pow, areaMonopoleLogitHalf_sq,
    areaMonopoleLogitWeight_reflect, areaMonopoleLogitDelta]
  exact (mul_assoc _ _ _).symm

private theorem conjFun_memLp (c : Constants) (v : Freq c) :
    MemLp (areaMonopoleLogitModularConjFun v) 2 (areaMonopoleLogitMeasure c) := by
  have hv := (Lp.aestronglyMeasurable v).mono_ac (volume_ac c)
  have hm : AEStronglyMeasurable (areaMonopoleLogitModularConjFun v) volume :=
    (Complex.continuous_ofReal.comp half_continuous).aestronglyMeasurable.mul (tomita_aemeasurable hv)
  rw [logitMemLp_iff c hm]
  simp_rw [conjFun_sq]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding).2 ((logitMemLp_iff c hv).1 (Lp.memLp v))

private def modularConjLp (c : Constants) (v : Freq c) : Freq c :=
  (conjFun_memLp c v).toLp (areaMonopoleLogitModularConjFun v)

private theorem modularConjLp_ae (c : Constants) (v : Freq c) :
    modularConjLp c v =ᵐ[volume] areaMonopoleLogitModularConjFun v :=
  (volume_ac c).ae_eq (conjFun_memLp c v).coeFn_toLp

private theorem modularConjLp_involutive (c : Constants) :
    Function.Involutive (modularConjLp c) := by
  intro v
  apply Lp.ext
  apply (measure_ac_volume c).ae_eq
  refine (modularConjLp_ae c _).trans ((conjFun_congr (modularConjLp_ae c v)).trans ?_)
  rw [conjFun_involutive v]

private theorem modularConjLp_norm (c : Constants) (v : Freq c) :
    ‖modularConjLp c v‖ = ‖v‖ := by
  have h₁ := logitLp_sq c (conjFun_memLp c v)
  have h₂ := logitLp_sq c (Lp.memLp v)
  rw [Lp.toLp_coeFn v _] at h₂
  change ‖modularConjLp c v‖ ^ 2 = _ at h₁
  simp_rw [conjFun_sq] at h₁
  have hI := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun p => areaMonopoleLogitWeight c p * ‖v p‖^2)
  rw [hI, ← h₂] at h₁
  nlinarith [norm_nonneg (modularConjLp c v), norm_nonneg v]

/-- The antiunitary scalar modular conjugation. The factor compensates exactly
for the unequal positive and negative frequency covariance weights. -/
def areaMonopoleLogitModularConj (c : Constants) : Freq c ≃ₛₗᵢ[starRingEnd ℂ] Freq c where
  toFun := modularConjLp c
  invFun := modularConjLp c
  left_inv := modularConjLp_involutive c
  right_inv := modularConjLp_involutive c
  norm_map' := modularConjLp_norm c
  map_add' u v := by
    apply Lp.ext
    apply (measure_ac_volume c).ae_eq
    have h := (volume_ac c).ae_eq (Lp.coeFn_add u v)
    have h' := (volume_ac c).ae_eq (Lp.coeFn_add (modularConjLp c u) (modularConjLp c v))
    filter_upwards [modularConjLp_ae c (u + v), conjFun_congr h,
      modularConjLp_ae c u, modularConjLp_ae c v, h'] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₅]
    change _ = modularConjLp c u p + modularConjLp c v p
    rw [h₃, h₄]
    simp only [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, Pi.add_apply,
      map_add, mul_add]
  map_smul' z v := by
    apply Lp.ext
    apply (measure_ac_volume c).ae_eq
    have h := (volume_ac c).ae_eq (Lp.coeFn_smul z v)
    have h' := (volume_ac c).ae_eq (Lp.coeFn_smul (conj z) (modularConjLp c v))
    filter_upwards [modularConjLp_ae c (z • v), conjFun_congr h, modularConjLp_ae c v, h']
      with p h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄]
    change _ = conj z * modularConjLp c v p
    rw [h₃]
    simp only [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, Pi.smul_apply,
      smul_eq_mul, map_mul]
    ring

theorem areaMonopoleLogitModularConj_ae (c : Constants) (v : Freq c) :
    areaMonopoleLogitModularConj c v =ᵐ[volume] areaMonopoleLogitModularConjFun v :=
  modularConjLp_ae c v

theorem areaMonopoleLogitModularConj_involutive (c : Constants) :
    Function.Involutive (areaMonopoleLogitModularConj c) := modularConjLp_involutive c

/-- The representative of real scalar multiplication at fixed frequency. -/
def areaMonopoleLogitMul (m : ℝ → ℝ) (v : ℝ → ℂ) (p : ℝ) : ℂ := (m p : ℂ) * v p

/-- The maximal graph of a scalar multiplier in the covariance space. -/
def areaMonopoleLogitMulGraph (c : Constants) (m : ℝ → ℝ) : Set (Freq c × Freq c) :=
  {z | z.2 =ᵐ[volume] areaMonopoleLogitMul m z.1}

theorem areaMonopoleLogitMulGraph_domain (c : Constants) (m : ℝ → ℝ) (u : Freq c) :
    (∃ v, (u, v) ∈ areaMonopoleLogitMulGraph c m) ↔
      MemLp (areaMonopoleLogitMul m u) 2 (areaMonopoleLogitMeasure c) := by
  constructor
  · rintro ⟨v, hv⟩
    exact (Lp.memLp v).ae_eq ((measure_ac_volume c).ae_eq hv)
  · intro h
    exact ⟨h.toLp _, (volume_ac c).ae_eq h.coeFn_toLp⟩

private theorem half_factorization_fun (v : ℝ → ℂ) (p : ℝ) :
    areaMonopoleLogitModularConjFun (areaMonopoleLogitMul areaMonopoleLogitHalf v) p =
      areaMonopoleLogitTomita v p := by
  simp only [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, areaMonopoleLogitMul,
    map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, half_reflect_mul,
    Complex.ofReal_one, one_mul]

private theorem conj_tomita_fun (v : ℝ → ℂ) (p : ℝ) :
    areaMonopoleLogitModularConjFun (areaMonopoleLogitTomita v) p =
      areaMonopoleLogitMul areaMonopoleLogitHalf v p := by
  simp only [areaMonopoleLogitModularConjFun, areaMonopoleLogitTomita, areaMonopoleLogitMul,
    neg_neg, starRingEnd_self_apply]

/-- The scalar Tomita graph is the maximal positive half-power graph followed
by the compensated antiunitary reflection. -/
theorem areaMonopoleLogitTomita_polar_graph (c : Constants) (u v : Freq c) :
    (u, v) ∈ range (areaMonopoleLogitTomitaPair c) ↔
      ∃ z, (u, z) ∈ areaMonopoleLogitMulGraph c areaMonopoleLogitHalf ∧
        v = areaMonopoleLogitModularConj c z := by
  rw [areaMonopoleLogitTomitaPair_mem_range_iff]
  constructor
  · intro h
    let z := areaMonopoleLogitModularConj c v
    refine ⟨z, ?_, (areaMonopoleLogitModularConj_involutive c v).symm⟩
    exact (areaMonopoleLogitModularConj_ae c v).trans
      ((conjFun_congr h).trans (ae_of_all _ (conj_tomita_fun u)))
  · rintro ⟨z, hz, rfl⟩
    exact (areaMonopoleLogitModularConj_ae c z).trans
      ((conjFun_congr hz).trans (ae_of_all _ (half_factorization_fun u)))

end QG.Scalar.Laboratory
