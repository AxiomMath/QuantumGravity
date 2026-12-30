import QG.Scalar.Scattering.LateTime.Groups.LateGroupScalar
import QG.Scalar.Scattering.LateTime.Groups.LateBoxSection
import QG.Scalar.Scattering.Radial.RadialPVFixed

/-! Finite propagation in log mass for the fixed-width principal value and its
Cartesian compression. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private kernel_zero_far from QG.Scalar.Scattering.Radial.RadialPVFixed
open private LowerClockCartesian lowerClock_cartesianMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lateCartesianCoordinates lateCartesianCoordinates_quasi
  from QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
open private lateBoxSection_good from QG.Scalar.Scattering.LateTime.Groups.LateBoxSection

/-- A nonzero fixed-width principal value sees a nonzero input at log-mass
distance at most one. -/
theorem late_group_pv_support (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {u : RadialScalarL2} {f : ℝ → ℂ} (hu : ⇑u =ᵐ[volume] f) :
    ∀ᵐ x ∂(volume : Measure ℝ), radialFourierOperator ϑ w u x ≠ 0 →
      ∃ y, |y-x| ≤ 1 ∧ f y ≠ 0 := by
  filter_upwards [radialFourierOperator_principal ϑ hw u] with x hx
  intro hne
  by_contra h
  have hz (ε : ℝ) : (∫ y in excision x ε, (kernel ϑ (some w) x y : ℂ) * u y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (s := excision x ε) hu] with y hy
    change (kernel ϑ (some w) x y : ℂ) * u y = 0
    rw [hy]
    by_cases hnear : |y-x| ≤ 1
    · have hf : f y = 0 := by
        by_contra hfn
        exact h ⟨y, hnear, hfn⟩
      rw [hf, mul_zero]
    · have hfar : 1 ≤ |x-y| := by
        rw [abs_sub_comm]
        exact (lt_of_not_ge hnear).le
      rw [kernel_zero_far ϑ hw hfar, Complex.ofReal_zero, zero_mul]
  exact hne (tendsto_nhds_unique hx (by simpa only [hz] using
    (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)) (x := (0 : ℂ)))))

private theorem lateGroupSupport_mass_step (ϑ : Cutoff) {x y δ : ℝ}
    (hy : |y-x| ≤ 1) (hδ : δ ≤ massAt ϑ y) :
    Real.exp (-1) * δ ≤ massAt ϑ x := by
  refine (mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le).trans ?_
  have he : Real.exp (-1) * massAt ϑ y = massAt ϑ (y-1) := by
    dsimp only [massAt]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [he]
  have hxy : y-1 ≤ x := by linarith [(abs_le.mp hy).2]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) ϑ.massUnit_pos.le

private theorem lateGroupSupport_product (ϑ : Cutoff) {w δ : ℝ}
    (hw : WidthValid (some w)) {m n : ℕ}
    (F : RadialProductL2 (activeSpectatorRestMeasure m n))
    (hF : ∀ᵐ z ∂(activeSpectatorRestMeasure m n).prod (volume : Measure ℝ),
      F z ≠ 0 → δ ≤ massAt ϑ z.2) :
    ∀ᵐ z ∂(activeSpectatorRestMeasure m n).prod (volume : Measure ℝ),
      radialProductOperator (activeSpectatorRestMeasure m n) (radialFourierOperator ϑ w) F z = 0 ∨
        Real.exp (-1) * δ ≤ massAt ϑ z.2 := by
  let ν := activeSpectatorRestMeasure m n
  let T := radialFourierOperator ϑ w
  let A := radialProductOperator ν T F
  have hA : Measurable (A : ActiveSpectatorRestBase m n × ℝ → ℂ) :=
    (Lp.stronglyMeasurable A).measurable
  have hM : Measurable (fun z : ActiveSpectatorRestBase m n × ℝ => massAt ϑ z.2) :=
    (continuous_const.mul Real.continuous_exp).measurable.comp measurable_snd
  refine (Measure.ae_prod_iff_ae_ae
    (p := fun z => A z = 0 ∨ Real.exp (-1) * δ ≤ massAt ϑ z.2)
    ((measurableSet_eq_fun hA measurable_const).union
      (measurableSet_le measurable_const hM))).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hF, ae_radialSection_coe (Lp.memLp F),
    ae_radialSection_coe (Lp.memLp A), ae_radialProductOperator_section T F]
    with z hfloor hFsec hAsec hsec
  let f (y : ℝ) := if δ ≤ massAt ϑ y then F (z,y) else 0
  have hf : ⇑(radialSection F z) =ᵐ[volume] f := by
    filter_upwards [hFsec, hfloor] with y hy hm
    rw [hy]
    by_cases h : δ ≤ massAt ϑ y
    · simp [f, h]
    · have h₀ : F (z,y) = 0 := by
        by_contra hn
        exact h (hm hn)
      simp [f, h, h₀]
  filter_upwards [late_group_pv_support ϑ hw hf, hAsec] with x hpv hx
  by_cases hzero : A (z,x) = 0
  · exact Or.inl hzero
  · right
    have hn : T (radialSection F z) x ≠ 0 := by
      rw [← hsec, hx]
      exact hzero
    obtain ⟨y, hy, hfy⟩ := hpv hn
    have hδ : δ ≤ massAt ϑ y := by
      by_contra h
      exact hfy (ite_eq_right h)
    exact lateGroupSupport_mass_step ϑ hy hδ

private theorem lateGroupSupport_chart_mass (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∀ᵐ z ∂spectatorRestVolume m n,
      invariantMass (total (c.hbar • (lateCartesianCoordinates c ϑ z).2)) = massAt ϑ z.2 := by
  have hq : ∀ᵐ z ∂spectatorRestVolume m n, total z.1.2.2 = (1, 0) :=
    Measure.quasiMeasurePreserving_fst.ae ((lateBoxSection_good m n).mono fun _ hz => hz.1)
  filter_upwards [hq] with z hz
  change invariantMass (total (c.hbar • (c.hbar⁻¹ •
    shellAt z.1.2.2 (massAt ϑ z.2) (momentumAt ϑ z.1.2.1 z.2)))) = massAt ϑ z.2
  rw [smul_inv_smul₀ c.quantum.ne', total_shellAt_momentumAt ϑ _ hz, invariantMass_momentumAt]

/-- The Cartesian principal-value column loses at most a factor `exp (-1)`
in its invariant-mass floor. -/
theorem late_group_scalar_support (c : Constants) (ϑ : Cutoff) {w δ : ℝ}
    (hw : WidthValid (some w)) {m n : ℕ} (u : LowerClockCartesianL2 m n)
    (hu : ∀ᵐ k ∂lowerClock_cartesianMeasure m n, u k ≠ 0 →
      δ ≤ invariantMass (total (c.hbar • k.2))) :
    ∀ᵐ k ∂lowerClock_cartesianMeasure m n, lateGroupScalar c ϑ w m n u k ≠ 0 →
      Real.exp (-1)*δ ≤ invariantMass (total (c.hbar • k.2)) := by
  let U := lateCartesianPull c ϑ m n
  let L := U.toContinuousLinearMap
  let q := lateCartesianCoordinates c ϑ (m := m) (n := n)
  have hq := lateCartesianCoordinates_quasi c ϑ m n
  let M (k : LowerClockCartesian m n) := invariantMass (total (c.hbar • k.2))
  let e := Real.exp (-1) * δ
  let B : Set (LowerClockCartesian m n) := {k | M k < e}
  let F : RadialProductL2 (activeSpectatorRestMeasure m n) := U u
  let A := fieldRestWidth ϑ (some w) m n (U u)
  let a := lateGroupScalar c ϑ w m n u
  have hM : Measurable M := by
    unfold M invariantMass minkowski total nullVec
    fun_prop
  have hB : MeasurableSet B := measurableSet_lt hM measurable_const
  let hV := (Lp.memLp a).indicator hB.nullMeasurableSet
  let v : LowerClockCartesianL2 m n := hV.toLp (B.indicator a)
  have hv : ⇑v =ᵐ[lowerClock_cartesianMeasure m n] B.indicator a := hV.coeFn_toLp
  have hMass := lateGroupSupport_chart_mass c ϑ m n
  have hF : ∀ᵐ z ∂(activeSpectatorRestMeasure m n).prod (volume : Measure ℝ),
      F z ≠ 0 → δ ≤ massAt ϑ z.2 := by
    filter_upwards [lateCartesianPull_ae c ϑ m n u, hq.ae hu, hMass] with z hpull hfloor hm
    intro hn
    have hne : u (q z) ≠ 0 := by
      intro hz
      apply hn
      change U u z = 0
      rw [hpull]
      change _ * (_ * u (q z)) = 0
      rw [hz, mul_zero, mul_zero]
    exact hm ▸ hfloor hne
  have hA : ∀ᵐ z ∂spectatorRestVolume m n, A z = 0 ∨ e ≤ massAt ϑ z.2 :=
    lateGroupSupport_product ϑ hw F hF
  have hOrth : ⟪L v, A⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hA, lateCartesianPull_ae c ϑ m n v, hq.ae hv, hMass] with z hz hpull hvz hm
    rcases hz with hz | hz
    · simp [hz]
    · have hb : q z ∉ B := by
        intro hb
        exact (not_lt_of_ge hz) (hm ▸ hb)
      have hv₀ : v (q z) = 0 := hvz.trans (indicator_of_notMem hb _)
      have hu₀ : L v z = 0 := by
        change U v z = 0
        rw [hpull]
        change _ * (_ * v (q z)) = 0
        rw [hv₀, mul_zero, mul_zero]
      simp [hu₀]
  have heq : ⟪v, v⟫_ℂ = ⟪v, a⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with k hk
    by_cases h : k ∈ B
    · rw [hk.trans (indicator_of_mem h _)]
    · simp [hk.trans (indicator_of_notMem h _)]
  have hvzero : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪v, a⟫_ℂ := heq
      _ = ⟪L v, A⟫_ℂ := L.adjoint_inner_right v A
      _ = 0 := hOrth
  filter_upwards [hv, Lp.coeFn_zero ℂ 2 (lowerClock_cartesianMeasure m n)] with k hk hzero
  rw [hvzero, hzero] at hk
  intro hne
  by_contra hn
  have hb : k ∈ B := lt_of_not_ge hn
  exact hne (hk.trans (indicator_of_mem hb _)).symm

end QG.Scalar.Scattering
