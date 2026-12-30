import QG.Scalar.Fields.Returns.Laws.MomentLimit
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Replacing the deterministic charge centre by the exact expectation. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel

private def chargeCoord (i : Index) : Four →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space3)
    (fun j => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Axis => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)) i

private theorem chargeCoord_apply (i : Index) (x : Four) : chargeCoord i x = at4 x i :=
  Fin.cases rfl (fun _ => rfl) i

private theorem chargeCoord_sum_exponent (i : Index) (x : Four) :
    (∏ j, at4 x j ^ (if j = i then 1 else 0 : ℕ)) = at4 x i := by
  classical
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem charge_first_moments {ρ : ℕ → Measure Four} {ν : Measure Four}
    (h : ChargeMomentConvergence ρ ν) (i : Index) :
    Integrable (fun x => at4 x i) ν ∧
      (∀ᶠ n in atTop, Integrable (fun x => at4 x i) (ρ n)) ∧
      Tendsto (fun n => ∫ x, at4 x i ∂ρ n) atTop (𝓝 (∫ x, at4 x i ∂ν)) := by
  classical
  have hm := h (fun j => if j = i then 1 else 0)
  dsimp only at hm
  simpa only [chargeCoord_sum_exponent] using hm

private theorem integrable_charge {ρ : Measure Four}
    (h : ∀ i, Integrable (fun x => at4 x i) ρ) : Integrable (fun x : Four => x) ρ :=
  (h 0).prodMk (Integrable.of_eval_piLp fun j => h j.succ)

private theorem eventually_integrable_charge {ρ : ℕ → Measure Four} {ν : Measure Four}
    (h : ChargeMomentConvergence ρ ν) :
    ∀ᶠ n in atTop, Integrable (fun x : Four => x) (ρ n) :=
  (eventually_all.mpr fun i => (charge_first_moments h i).2.1).mono fun _ => integrable_charge

private theorem gaussian_charge_coord_mean {ν : Measure Four} [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) (i : Index) :
    (∫ x, at4 x i ∂ν) = 0 := by
  have he : (fun x => at4 x i) = dot4 (unit4 i) := by
    funext x
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [at4, unit4, dot4]
    · simp [at4, unit4, dot4, axis, EuclideanSpace.inner_single_left]
  have hm : Measurable (dot4 (unit4 i)) := by
    unfold dot4
    fun_prop
  rw [he, ← integral_map (f := fun x : ℝ => x) hm.aemeasurable continuous_id.aestronglyMeasurable,
    charge_projected_gaussian c r hν (unit4 i)]
  exact integral_id_gaussianReal

private theorem translated_polynomial (a : Index → ℕ) (s x : Four) :
    (∏ i, at4 (x - s) i ^ a i) =
      ∑ e ∈ Fintype.piFinset (fun i => Finset.range (a i + 1)),
        (∏ i, (-at4 s i) ^ (a i - e i) * (a i).choose (e i)) *
        ∏ i, at4 x i ^ e i := by
  have hcoord (i : Index) : at4 (x - s) i = at4 x i - at4 s i := by
    simp only [← chargeCoord_apply, map_sub]
  simp_rw [hcoord, sub_eq_add_neg, add_pow]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Subtracting a vector whose coordinates tend to zero preserves convergence
of all mixed charge moments. -/
theorem charge_momentConvergence_translate {ρ : ℕ → Measure Four} {ν : Measure Four}
    (h : ChargeMomentConvergence ρ ν) {s : ℕ → Four}
    (hs : ∀ i, Tendsto (fun n => at4 (s n) i) atTop (𝓝 0)) :
    ChargeMomentConvergence (fun n => (ρ n).map (fun x => x - s n)) ν := by
  classical
  intro a
  let f (e : Index → ℕ) (p : Four) := ∏ i, at4 p i ^ e i
  let A := Fintype.piFinset (fun i : Index => Finset.range (a i + 1))
  let K (z : Four) (e : Index → ℕ) : ℝ :=
    ∏ i, (-at4 z i) ^ (a i - e i) * (a i).choose (e i)
  have he (z p : Four) : f a (p - z) = ∑ e ∈ A, K z e * f e p :=
    translated_polynomial a z p
  have hK (e : Index → ℕ) : Tendsto (fun n => K (s n) e) atTop (𝓝 (K 0 e)) := by
    apply tendsto_finsetProd
    intro i _
    have h0 : at4 (0 : Four) i = 0 := by rw [← chargeCoord_apply, map_zero]
    simp only [h0]
    exact (((hs i).neg.pow _).mul_const _)
  have hA : ∀ᶠ n in atTop, ∀ e ∈ A, Integrable (f e) (ρ n) :=
    A.eventually_all.mpr fun e _ => (h e).2.1
  have hf (e : Index → ℕ) : Continuous (f e) := by
    apply continuous_finsetProd
    intro i _
    simp only [← chargeCoord_apply]
    exact (chargeCoord i).continuous.pow (e i)
  have hm (z : Four) : Measurable (fun p : Four => p - z) :=
    (continuous_id.sub continuous_const).measurable
  have hν (e : Index → ℕ) : Integrable (fun p => K 0 e * f e p) ν :=
    (h e).1.const_mul _
  change Integrable (f a) ν ∧ (∀ᶠ n in atTop, Integrable (f a) ((ρ n).map (fun p => p - s n))) ∧ _
  refine ⟨(h a).1, hA.mono fun n hn => ?_, ?_⟩
  · apply (integrable_map_measure (hf a).aestronglyMeasurable (hm (s n)).aemeasurable).mpr
    simp only [Function.comp_def, he]
    exact integrable_finsetSum _ fun e he => (hn e he).const_mul _
  · change Tendsto (fun n => ∫ p, f a p ∂(ρ n).map (fun p => p - s n)) atTop
      (𝓝 (∫ p, f a p ∂ν))
    simp_rw [integral_map (hm _).aemeasurable (hf a).aestronglyMeasurable]
    have hlim : (∫ p, f a p ∂ν) = ∑ e ∈ A, K 0 e * ∫ p, f e p ∂ν := by
      calc
        _ = ∫ p, f a (p - 0) ∂ν := by simp
        _ = _ := by simp_rw [he, integral_finsetSum _ (fun e _ => hν e), integral_const_mul]
    rw [hlim]
    have hEq : (fun n => ∑ e ∈ A, K (s n) e * ∫ p, f e p ∂ρ n) =ᶠ[atTop]
        (fun n => ∫ p, f a (p - s n) ∂ρ n) := by
      filter_upwards [hA] with n hn
      simp_rw [he, integral_finsetSum _ (fun e he => (hn e he).const_mul (K (s n) e)),
        integral_const_mul]
    exact (tendsto_finsetSum _ (fun e _ => (hK e).mul (h e).2.2)).congr' hEq

private theorem integrable_charge_of_scaled {ρ : Measure Four} [IsProbabilityMeasure ρ]
    (b : ℝ) (C : Four) (hb : b ≠ 0)
    (hI : Integrable (fun x : Four => x) (ρ.map (fun p => (b ^ 2)⁻¹ • (p - C)))) :
    Integrable (fun p : Four => p) ρ := by
  have hm : Measurable (fun p : Four => (b ^ 2)⁻¹ • (p - C)) := by fun_prop
  have hsc : Integrable (fun p : Four => (b ^ 2)⁻¹ • (p - C)) ρ :=
    hI.comp_aemeasurable hm.aemeasurable
  have hback := (hsc.smul (b ^ 2)).add (integrable_const C)
  convert hback using 1
  funext p
  change p = (b ^ 2) • ((b ^ 2)⁻¹ • (p - C)) + C
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul, sub_add_cancel]

private theorem scaled_charge_integral {ρ : Measure Four} [IsProbabilityMeasure ρ]
    (b : ℝ) (C : Four) (hI : Integrable (fun x : Four => x) (ρ.map (fun p => (b ^ 2)⁻¹ • (p - C)))) :
    (∫ p, p ∂ρ.map (fun p => (b ^ 2)⁻¹ • (p - C))) = (b ^ 2)⁻¹ • ((∫ p, p ∂ρ) - C) := by
  have hm : Measurable (fun p : Four => (b ^ 2)⁻¹ • (p - C)) := by fun_prop
  rw [integral_map (f := fun x : Four => x) hm.aemeasurable continuous_id.aestronglyMeasurable]
  by_cases hb : b = 0
  · subst b
    simp
  · have hraw := integrable_charge_of_scaled b C hb hI
    rw [integral_smul, integral_sub hraw (integrable_const C), integral_const, probReal_univ, one_smul]

theorem eventually_integrable_charge_of_scaled {μ : ℕ → Measure Four} {ν : Measure Four}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (b : ℕ → ℝ) (C : ℕ → Four)
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (h : ChargeMomentConvergence (fun n => (μ n).map (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    ∀ᶠ n in atTop, Integrable (fun p : Four => p) (μ n) := by
  filter_upwards [eventually_integrable_charge h, hb] with n hI hn
  let _ : IsProbabilityMeasure (μ n) := hμ n
  exact integrable_charge_of_scaled (b n) (C n) hn hI

/-- The exact expectation may replace the deterministic centre in the
normalized Gaussian charge limit. -/
theorem weakMoments_recentred {μ : ℕ → Measure Four} {ν : Measure Four}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (c : Constants) (r : Amp)
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2))
    (b : ℕ → ℝ) (C : ℕ → Four)
    (h : ChargeMomentConvergence (fun n => (μ n).map (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    WeakMoments (fun n => (μ n).map (fun p => (b n ^ 2)⁻¹ • (p - ∫ x, x ∂μ n))) ν := by
  let ρ n := (μ n).map (fun p : Four => (b n ^ 2)⁻¹ • (p - C n))
  let s (n : ℕ) : Four := (b n ^ 2)⁻¹ • ((∫ p, p ∂μ n) - C n)
  have hI := eventually_integrable_charge h
  have hs (i : Index) : Tendsto (fun n => at4 (s n) i) atTop (𝓝 0) := by
    have ht := (charge_first_moments h i).2.2
    rw [gaussian_charge_coord_mean c r hν i] at ht
    apply ht.congr'
    filter_upwards [hI] with n hn
    let _ : IsProbabilityMeasure (μ n) := hμ n
    change Integrable (fun x : Four => x) (ρ n) at hn
    change (∫ x, at4 x i ∂ρ n) = at4 (s n) i
    simp only [← chargeCoord_apply]
    rw [(chargeCoord i).integral_comp_comm hn, scaled_charge_integral (b n) (C n) hn]
  have hT := charge_momentConvergence_translate h hs
  have hmap (n : ℕ) : (ρ n).map (fun p => p - s n) =
      (μ n).map (fun p => (b n ^ 2)⁻¹ • (p - ∫ x, x ∂μ n)) := by
    dsimp only [ρ]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp only [Function.comp_apply, s, ← smul_sub]
    congr 1
    abel
  change ChargeMomentConvergence (fun n => (ρ n).map (fun p => p - s n)) ν at hT
  simp_rw [hmap] at hT
  refine weakMoments_of_charge_moments (fun n => ?_) c r hν hT
  let _ : IsProbabilityMeasure (μ n) := hμ n
  infer_instance

end QG.Scalar.Fields
