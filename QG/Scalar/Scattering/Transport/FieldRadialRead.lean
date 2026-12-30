import QG.Scalar.Scattering.Transport.FieldRadialDilation

/-! Integrated square-norm decay of the reserve read for homogeneous phase differences. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

open private reserve_profile_memLp reserve_fibre_memLp
  from QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient

private theorem fieldRadial_cis_sub (a b : ℝ) : cis (a - b) = cis a * conj (cis b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_mul, sub_eq_add_neg, mul_add]

/-- The reserve read vanishes in integrated square norm when the doubled
phase difference escapes almost everywhere along the filter. -/
theorem field_radial_read_tendsto {ι : Type} {n : ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j : ℕ}
    (p : Profile c M ϑ j) (f : Lp ℂ 2 (occupationLogMassProduct n))
    (e : ι → OccupationLogMassSpace n → ℝ) (he : ∀ t, Measurable (e t))
    (hd : ∀ t (r : ℝ), 0 < r → ∀ z : OccupationLogMassSpace n,
      e t ((r • z.1.1,z.1.2),z.2 + Real.log r) = r * e t z)
    (ht : ∀ᵐ z : FieldRadialDouble n ∂(reserveBaseMeasure n).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun t => e t (z.1,z.2.1) - e t (z.1,z.2.2)) l (cocompact ℝ)) :
    Tendsto (fun t => ∫ z,
      ‖∫ y, cis (e t (z,y)) * ((p.value z.1 y : ℂ) * f (z,y))‖^2 ∂reserveBaseMeasure n)
      l (𝓝 0) := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  let μ := reserveBaseMeasure n
  let ν : Measure ℝ := volume
  let ρ : Measure (ℝ × ℝ) := volume
  let A (z : OccupationLogMassSpace n) := (p.value z.1.1 z.2 : ℂ) * f z
  have hA : Measurable A :=
    (Complex.continuous_ofReal.measurable.comp
      (p.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      (Lp.stronglyMeasurable f).measurable
  let Z₁ (z : FieldRadialDouble n) : OccupationLogMassSpace n := (z.1, z.2.1)
  let Z₂ (z : FieldRadialDouble n) : OccupationLogMassSpace n := (z.1, z.2.2)
  have hZ₁ : Measurable Z₁ := measurable_fst.prodMk measurable_snd.fst
  have hZ₂ : Measurable Z₂ := measurable_fst.prodMk measurable_snd.snd
  let B (z : FieldRadialDouble n) := A (Z₁ z) * conj (A (Z₂ z))
  have hB : Measurable B :=
    (hA.comp hZ₁).mul (Complex.continuous_conj.measurable.comp (hA.comp hZ₂))
  have hBint : Integrable B (μ.prod ρ) := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [reserve_fibre_memLp f] with z hz
      have h : Integrable (fun y : ℝ => A (z,y)) ν :=
        (reserve_profile_memLp p z.1).1.integrable_mul hz
      have hConj : Integrable (fun y : ℝ => conj (A (z,y))) ν :=
        h.mono (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
          (.of_forall fun _ => (Complex.norm_conj _).le)
      exact h.mul_prod hConj
    · have hMaj : Integrable (fun z => ∫ y : ℝ, ‖f (z,y)‖ ^ 2) μ :=
        ((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left
      refine hMaj.mono' hB.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [reserve_fibre_memLp f] with z hz
      have hp := reserve_profile_memLp p z.1
      have hCS : (∫ y : ℝ, ‖A (z,y)‖) ≤ Real.sqrt (∫ y : ℝ, ‖f (z,y)‖ ^ 2) := by
        simp only [A, norm_mul]
        refine (integral_mul_le_sqrt_integral_sq_mul hp.1.norm hz.norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
        exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp.2) (Real.sqrt_nonneg _)).trans_eq
          (by rw [Real.sqrt_one, one_mul])
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        (∫ y, ‖B (z,y)‖ ∂ρ) = (∫ y : ℝ, ‖A (z,y)‖)^2 := by
          change (∫ y, ‖B (z,y)‖ ∂ν.prod ν) = _
          simp only [B, Z₁, Z₂, norm_mul, Complex.norm_conj, pow_two]
          exact integral_prod_mul (fun y : ℝ => ‖A (z,y)‖) (fun y : ℝ => ‖A (z,y)‖)
        _ ≤ (Real.sqrt (∫ y : ℝ, ‖f (z,y)‖ ^ 2))^2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hCS 2
        _ = ∫ y : ℝ, ‖f (z,y)‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  let D (t : ι) (z : FieldRadialDouble n) := e t (Z₁ z) - e t (Z₂ z)
  have hD (t : ι) : Measurable (D t) := ((he t).comp hZ₁).sub ((he t).comp hZ₂)
  have hScale (t : ι) (r : ℝ) (hr : 0 < r) (z : FieldRadialDouble n) :
      D t (fieldRadialScale r z) = r * D t z := by
    change e t ((r • z.1.1,z.1.2),z.2.1 + Real.log r) -
      e t ((r • z.1.1,z.1.2),z.2.2 + Real.log r) = r * (e t (Z₁ z) - e t (Z₂ z))
    rw [hd t r hr (Z₁ z), hd t r hr (Z₂ z), mul_sub]
  have hlim := field_radial_dilation D hD hScale ht hBint
  have hcis : Continuous cis := by unfold cis; fun_prop
  let G (t : ι) (z : FieldRadialDouble n) := cis (D t z) * B z
  have hG (t : ι) : Integrable (G t) (μ.prod ρ) :=
    hBint.bdd_mul (c := 1) (hcis.measurable.comp (hD t)).aestronglyMeasurable
      (.of_forall fun z => (Complex.norm_exp_I_mul_ofReal (D t z)).le)
  let R (t : ι) (z : OccupationLogMassSpace n) := cis (e t z) * A z
  have hpair (t : ι) (z : Space3 × Shell (2+n)) :
      (∫ y, G t (z,y) ∂ρ) = (‖∫ y : ℝ, R t (z,y)‖^2 : ℝ) := by
    calc
      (∫ y, G t (z,y) ∂ρ) = ∫ y, R t (z,y.1) * conj (R t (z,y.2)) ∂ν.prod ν := by
        apply integral_congr_ae
        exact .of_forall fun y => by
          simp only [G, D, B, Z₁, Z₂, R, fieldRadial_cis_sub, map_mul]
          ring
      _ = (‖∫ y : ℝ, R t (z,y)‖^2 : ℝ) := by
        rw [integral_prod_mul (fun y : ℝ => R t (z,y)) (fun y : ℝ => conj (R t (z,y))),
          integral_conj, Complex.mul_conj']
        norm_cast
  have hEq (t : ι) :
      (∫ z, G t z ∂μ.prod ρ) = ((∫ z, ‖∫ y : ℝ, R t (z,y)‖^2 ∂μ) : ℝ) := by
    rw [integral_prod _ (hG t), ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall (hpair t))
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hlim
  rw [Complex.zero_re] at hRe
  refine hRe.congr fun t => ?_
  change (∫ z, G t z ∂μ.prod ρ).re = _
  rw [hEq, Complex.ofReal_re]

end QG.Scalar.Scattering
