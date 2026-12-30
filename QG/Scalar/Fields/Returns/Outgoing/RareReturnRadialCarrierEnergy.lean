import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph
import QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy

/-! Energy sublevel support of the realized occupation log-mass carrier. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical Topology

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical.LogMass

open private occupationFockRestLp_of_wave
  from QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph
open private kernel_zero_of_width_le from QG.Scalar.Scattering.Radial.RadialEnergyKernel

private theorem rareReturn_radial_energy_ratio (ϑ : Cutoff) (P : Space3)
    {S a b : ℝ} (hS : 0 ≤ S) (hab : |a-b| ≤ 1) :
    radialEnergy ϑ P S a ≤ Real.exp 1 * radialEnergy ϑ P S b := by
  have h := abs_radialEnergy_pow_ratio_le ϑ P hS 1 a b hab
  simp only [Real.rpow_one, abs_one] at h
  exact (div_le_iff₀ (radialEnergy_pos ϑ P hS b)).mp ((le_abs_self _).trans h)

/-- Exact spectral separation for a radial transform at effective width at
most one, measured against the same nonnegative spectator energy. -/
theorem rareReturn_radialProduct_energySeparation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (P : X → Space3) (S : X → ℝ) (hS : ∀ k, 0 ≤ S k)
    (incoming outgoing : ℝ → Prop)
    (hsep : ∀ a b : ℝ, a ≤ Real.exp 1 * b → b ≤ Real.exp 1 * a →
      outgoing a → incoming b)
    (f : RadialProductL2 μ)
    (hf : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), incoming (radialEnergy ϑ (P z.1) (S z.1) z.2) →
      f z = 0) :
    ∀ᵐ z ∂μ.prod (volume : Measure ℝ), outgoing (radialEnergy ϑ (P z.1) (S z.1) z.2) →
      radialProductOperator μ (radialWidthOperator ϑ w) f z = 0 := by
  have hlim := ae_productExcision (μ := μ) ϑ hw (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hlim
  filter_upwards [hlim, quasiMeasurePreserving_fst.ae (ae_ae_of_ae_prod hf)]
    with z hz hzfin he
  have hzero (ε : ℝ) : productExcision ϑ w f ε z = 0 := by
    unfold productExcision
    have hker : ∀ᵐ y ∂volume, (kernel ϑ w z.2 y : ℂ) * f (z.1, y) = 0 := by
      filter_upwards [hzfin] with y hy
      by_cases hnear : |z.2 - y| ≤ 1
      · have hr := rareReturn_radial_energy_ratio ϑ (P z.1) (hS z.1) hnear
        have hr' := rareReturn_radial_energy_ratio ϑ (P z.1) (hS z.1)
          (by rwa [abs_sub_comm] : |y - z.2| ≤ 1)
        rw [hy (hsep _ _ hr hr' he), mul_zero]
      · rw [kernel_zero_of_width_le ϑ hw
          ((effectiveWidth_bounds hw z.2 y).2.trans (le_of_not_ge hnear)),
          Complex.ofReal_zero, zero_mul]
    rw [integral_congr_ae (ae_restrict_of_ae hker), integral_zero]
  exact tendsto_nhds_unique (by simpa only [hzero] using hz.2) tendsto_const_nhds

/-- The exact realized log-mass carrier moves lab energy by a factor at
most `exp 1` on each positive occupation, including the fixed width used
by the lower clock. -/
theorem rareReturn_radialCarrier_boundedEnergy {c : Constants} {x : Realized c}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w)
    {h : ℝ} {u : x.H.E} (hu : boundedEnergy x h u) :
    boundedEnergy x (Real.exp 1 * h) (T.op u) := by
  let H := Real.exp 1 * h
  let v := x.F.energy.P (Ioi H) (T.op u)
  have hv : ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n v k = if H < (freeTotal c.hbar k).1 then x.F.wave n (T.op u) k else 0 := by
    intro n
    dsimp only [v]
    rw [x.F.totalEnergy _ measurableSet_Ioi]
    exact x.F.particles _ (measurable_fst measurableSet_Ioi) n _
  have hs (n : ℕ) : (sectorInner (x.F.wave n v) (x.F.wave n v)).re = 0 := by
    by_cases hn : 2 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [occupationFockRestLp_sector_diag c ϑ x.F m v]
      apply Finset.sum_eq_zero
      intro i _
      let μ := (volume : Measure Space3).prod (occupationRestMeasure m)
      let V := occupationFockRestLp c ϑ x.F m i
      let f := V u
      let E (z : OccupationLogMassSpace m) := (momentumAt ϑ z.1.1 z.2).1
      let R := radialProductOperator μ (radialWidthOperator ϑ (w (2+m)))
      have hTin : V (T.op u) = R f := occupationFockRestLp_carrier T hscreen m i u
      have hu' : ∀ᵐ k ∂volume, x.F.wave (2+m) u k =
          (if (freeTotal c.hbar k).1 ≤ h then (1 : ℂ) else 0) • x.F.wave (2+m) u k := by
        filter_upwards [(boundedEnergy_iff h u).mp hu (2+m)] with k hk
        by_cases he : (freeTotal c.hbar k).1 ≤ h
        · simp [he]
        · simp [he, hk (lt_of_not_ge he)]
      have hfin := occupationFockRestLp_of_wave c ϑ x.F m i
        (fun e => if e ≤ h then 1 else 0) u u hu'
      have hcut : ∀ᵐ k ∂volume, x.F.wave (2+m) v k =
          (if H < (freeTotal c.hbar k).1 then (1 : ℂ) else 0) • x.F.wave (2+m) (T.op u) k := by
        filter_upwards [hv (2+m)] with k hk
        rw [hk]
        split_ifs <;> simp
      have hfout := occupationFockRestLp_of_wave c ϑ x.F m i
        (fun e => if H < e then 1 else 0) (T.op u) v hcut
      have hfin' : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), h < E z → f z = 0 := by
        filter_upwards [hfin] with z hz he
        change f z = (if E z ≤ h then (1 : ℂ) else 0) * f z at hz
        simpa only [ite_eq_right he.not_ge, zero_mul] using hz
      have hout : ∀ᵐ z ∂occupationLogMassProduct m, H < E z → R f z = 0 := by
        simpa only [radialEnergy, zero_add, E, H, R, μ, occupationLogMassProduct] using
          rareReturn_radialProduct_energySeparation ϑ (T.widthValid (2+m)) Prod.fst
            (fun _ => 0) (fun _ => le_rfl) (h < ·) (H < ·)
            (fun _ _ hr _ ho => lt_of_not_ge fun hb =>
              ho.not_ge (hr.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le))) f
            (by simpa only [radialEnergy, zero_add] using hfin')
      have heq : V v = 0 := by
        apply Lp.ext
        filter_upwards [hfout, hout, Lp.coeFn_zero (E := ℂ) (μ := occupationLogMassProduct m) (p := 2)]
          with z hz hzout hz₀
        change V v z = (if H < E z then (1 : ℂ) else 0) * V (T.op u) z at hz
        change V v z = (0 : RadialProductL2 μ) z
        change (0 : RadialProductL2 μ) z = (0 : ℂ) at hz₀
        rw [hz, hz₀, hTin]
        by_cases hp : H < E z
        · simp [hp, hzout hp]
        · simp [hp]
      change ‖V v‖ ^ 2 = 0
      rw [heq]
      simp
    · have hzero : x.F.wave n v =ᵐ[volume] 0 := by
        filter_upwards [hv n, T.wave_small (Nat.lt_of_not_ge hn) u] with k hk hk₀
        simpa [hk₀] using hk
      rw [Boson.sectorInner_congr hzero hzero]
      simp [sectorInner]
  have hv₀ : v = 0 := by
    have hvnorm := fock_sector_diagonal_hasSum x.F v
    simp only [hs] at hvnorm
    have hnorm : (0 : ℝ) = ‖v‖ ^ 2 := hasSum_zero.unique hvnorm
    apply norm_eq_zero.mp
    nlinarith
  apply (boundedEnergy_iff H (T.op u)).mpr
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [hv n, hzero] with k hk hk₀ hgt
  simpa only [hv₀, hk₀, Pi.zero_apply, ite_eq_left hgt] using hk.symm

end QG.Scalar.Fields
