import QG.Scalar.Scattering.Reserves.ReserveFour
import QG.Scalar.Scattering.Reserves.ReserveRestFactor
import QG.Scalar.Scattering.Reserves.ReserveFockPhase
import QG.Canonical.CellFrame

/-! Strong free decay of the orthogonal projections onto the exact reserve ranges. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private reserve_fibre_memLp reserveRadialCoefficient_measurable reserveRadialCoefficient_bound
  from QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserve_L2_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private theorem reserve_read_bound (p : Profile c M ϑ j)
    (f : RadialProductL2 (reserveBaseMeasure n)) :
    MemLp (reserveRadialCoefficient (n := n) p f 0) 2 (reserveBaseMeasure n) ∧
      (∫ z, ‖reserveRadialCoefficient (n := n) p f 0 z‖ ^ 2 ∂reserveBaseMeasure n) ≤ ‖f‖ ^ 2 := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  let A := reserveRadialCoefficient (n := n) p f 0
  let G (z : Space3 × Shell (2+n)) := ∫ y : ℝ, ‖f (z,y)‖ ^ 2
  have hI : Integrable (fun z : OccupationLogMassSpace n => ‖f z‖ ^ 2)
      ((reserveBaseMeasure n).prod volume) := (Lp.memLp f).integrable_norm_pow (by decide)
  have hG : Integrable G (reserveBaseMeasure n) := hI.integral_prod_left
  have hA := reserveRadialCoefficient_measurable (n := n) p f 0
  have hle : ∀ᵐ z ∂reserveBaseMeasure n, ‖A z‖ ^ 2 ≤ G z := by
    filter_upwards [reserve_fibre_memLp (n := n) f] with z hz
    rw [← Real.sq_sqrt (show 0 ≤ G z from integral_nonneg fun _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (reserveRadialCoefficient_bound p f 0 hz) 2
  have hIA : Integrable (fun z => ‖A z‖ ^ 2) (reserveBaseMeasure n) :=
    hG.mono' (hA.norm.pow_const 2).aestronglyMeasurable
      (hle.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg ‖A z‖)).trans_le hz)
  refine ⟨(memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2 hIA, ?_⟩
  rw [reserve_L2_norm_sq f, integral_prod _ hI]
  exact integral_mono_ae hIA hG hle

private theorem reserve_read_apply (p : Profile c M ϑ j)
    (f : RadialProductL2 (reserveBaseMeasure n)) (z : Space3 × Shell (2+n)) :
    reserveRadialCoefficient (n := n) p f 0 z = ∫ y, (p.value z.1 y : ℂ) * f (z,y) := by
  simp only [reserveRadialCoefficient, cis, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul]
  rfl

private theorem reserve_read_fibre (p : Profile c M ϑ j)
    (f : RadialProductL2 (reserveBaseMeasure n)) (z : Space3 × Shell (2+n)) (b : ℂ)
    (hz : ∀ᵐ y ∂(volume : Measure ℝ), f (z,y) = (p.value z.1 y : ℂ) * b)
    (hP : eligible c M j z.1) :
    reserveRadialCoefficient (n := n) p f 0 z = b := by
  rw [reserve_read_apply]
  calc
    _ = ∫ y : ℝ, ((p.value z.1 y ^ 2 : ℝ) : ℂ) * b := integral_congr_ae
      (hz.mono fun y hy => by
        change _ = ((p.value z.1 y ^ 2 : ℝ) : ℂ) * b
        rw [hy, Complex.ofReal_pow, pow_two, mul_assoc])
    _ = b := by rw [integral_mul_const, integral_complex_ofReal, (p.normalized _ hP).2,
      Complex.ofReal_one, one_mul]

private theorem reserve_profile_pair (p : Profile c M ϑ j)
    (f g : RadialProductL2 (reserveBaseMeasure n))
    (b : Space3 × Shell (2+n) → ℂ)
    (hb : ∀ᵐ z ∂occupationLogMassProduct n, g z = (p.value z.1.1 z.2 : ℂ) * b z.1) :
    ‖⟪f,g⟫_ℂ‖ ≤
      Real.sqrt (∫ z, ‖reserveRadialCoefficient (n := n) p f 0 z‖ ^ 2 ∂reserveBaseMeasure n) * ‖g‖ := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  let A := reserveRadialCoefficient (n := n) p f 0
  let B := reserveRadialCoefficient (n := n) p g 0
  have hI : Integrable (fun z : OccupationLogMassSpace n => conj (f z) * g z)
      ((reserveBaseMeasure n).prod volume) := ((Lp.memLp f).star.integrable_mul (Lp.memLp g))
  have hF : ⟪f,g⟫_ℂ = ∫ z, conj (A z) * B z ∂reserveBaseMeasure n := by
    simp only [L2.inner_def, RCLike.inner_apply']
    rw [integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod
      (p := fun z : OccupationLogMassSpace n => g z = (p.value z.1.1 z.2 : ℂ) * b z.1) hb]
      with z hz
    by_cases hP : eligible c M j z.1
    · rw [show B z = b z from reserve_read_fibre p g z (b z) hz hP]
      rw [show A z = _ from reserve_read_apply p f z, ← integral_conj, ← integral_mul_const]
      exact integral_congr_ae (hz.mono fun y hy => by
        change conj (f (z,y)) * g (z,y) = conj ((p.value z.1 y : ℂ) * f (z,y)) * b z
        rw [hy, map_mul, Complex.conj_ofReal]
        ring)
    · have hp := p.absent z.1 hP
      have hz' : ∀ᵐ y : ℝ ∂volume, g (z,y) = 0 :=
        hz.mono fun y hy => by simp [hy, hp]
      have he : B z = 0 := by simp [B, reserve_read_apply, hp]
      rw [he, mul_zero, ← integral_zero ℝ ℂ]
      exact integral_congr_ae (hz'.mono fun y hy => by
        change conj (f (z,y)) * g (z,y) = 0
        rw [hy, mul_zero])
  rw [hF]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  have hA := (reserve_read_bound p f).1
  have hB := reserve_read_bound p g
  refine (integral_mul_le_sqrt_integral_sq_mul hA.norm hB.1.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
  have hs := Real.sqrt_le_sqrt hB.2
  rw [Real.sqrt_sq (norm_nonneg g)] at hs
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

private theorem reserve_sector_coord_le (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (u : x.H.E) (i : Spins (2+n)) : ‖occupationFockRestLp c ϑ x.F n i u‖ ≤ ‖u‖ := by
  have hd := Complex.hasSum_re (x.F.inner u u)
  have h₀ : (sectorInner (x.F.wave (2+n) u) (x.F.wave (2+n) u)).re ≤ ‖u‖ ^ 2 :=
    (le_hasSum hd (2+n) (fun l _ => sectorInner_diag_nonneg (x.F.wave l u))).trans_eq
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [occupationFockRestLp_sector_diag c ϑ x.F n u] at h₀
  exact (Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => sq_nonneg ‖occupationFockRestLp c ϑ x.F n l u‖)
    (Finset.mem_univ i)).trans h₀

private theorem reserve_pair_bound (x : Realized c) (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell (2+n))} {u : x.H.E}
    (hu : tensorRange x p shapes u) (v : x.H.E) :
    ‖⟪v,u⟫_ℂ‖ ≤
      (∑ i : Spins (2+n), Real.sqrt (∫ z,
        ‖reserveRadialCoefficient (n := n) p (occupationFockRestLp c ϑ x.F n i v) 0 z‖ ^ 2
          ∂reserveBaseMeasure n)) * ‖u‖ := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [Fields.sector_only_pairing S hu.1, occupationFockRestLp_sector_inner c ϑ x.F n]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  obtain ⟨b, hb⟩ := reserveRestFactor x p hu
  refine Finset.sum_le_sum fun i _ => ?_
  exact (reserve_profile_pair (n := n) p (occupationFockRestLp c ϑ x.F n i v)
    (occupationFockRestLp c ϑ x.F n i u) (fun z => b z i) (hb.mono fun z hz => hz i)).trans
      (mul_le_mul_of_nonneg_left (reserve_sector_coord_le x ϑ n u i) (Real.sqrt_nonneg _))

/-- The exact-range orthogonal projection tends strongly to zero on both
ends of the actual free Fock orbit. -/
theorem reserveProjection_decays (x : Realized c) (p : Profile c M ϑ j)
    (shapes : Space3 → Set (Shell (2+n))) :
    let K := reserveRange x p shapes
    letI := (reserveRange_closed x p shapes).completeSpace_coe
    Canonical.CellFrame.decaysOnFree x K.starProjection := by
  intro K
  let : CompleteSpace K := (reserveRange_closed x p shapes).completeSpace_coe
  intro out v
  let C (t : ℝ) := ∑ i : Spins (2+n), Real.sqrt (∫ z,
    ‖reserveRadialCoefficient (n := n) p (occupationFockRestLp c ϑ x.F n i (x.F.free t v)) 0 z‖ ^ 2
      ∂reserveBaseMeasure n)
  have hC : Tendsto C (cocompact ℝ) (𝓝 0) := by
    simpa only [C, Finset.sum_const_zero, Real.sqrt_zero] using
      tendsto_finsetSum (s := Finset.univ) (fun i _ =>
        (reserveFockRadialCoefficient_sq_tendsto x p v i).sqrt)
  have hV (t : ℝ) : ‖K.starProjection (x.F.free t v)‖ ≤ C t := by
    let w := x.F.free t v
    let u := K.starProjection w
    have hu : u ∈ K := K.starProjection_apply_mem w
    have h := reserve_pair_bound x p (show tensorRange x p shapes u from hu) w
    have he : ⟪w,u⟫_ℂ = ⟪u,u⟫_ℂ := by
      have hz := K.starProjection_inner_eq_zero w u hu
      rwa [inner_sub_left, sub_eq_zero] at hz
    rw [he, inner_self_eq_norm_sq_to_K] at h
    change ‖(‖u‖ : ℂ) ^ 2‖ ≤ C t * ‖u‖ at h
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
    by_cases h0 : ‖u‖ = 0
    · rw [show ‖K.starProjection (x.F.free t v)‖ = 0 from h0]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    · rw [pow_two] at h
      exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0))).mp h
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg (K.starProjection (x.F.free t v))) hV hC)
  cases out
  · exact ht.mono_left atBot_le_cocompact
  · exact ht.mono_left atTop_le_cocompact

end QG.Scalar.Scattering
