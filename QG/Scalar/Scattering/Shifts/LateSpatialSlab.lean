import QG.Scalar.Scattering.Shifts.LateSpatialCap
import QG.Scalar.Scattering.Shifts.HardShiftReverseCoeffBound

/-! An inverse-power bound on the physical reverse coefficient above the outgoing energy floor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private def lateSpatialSlabConstant (c : Constants) (P : ℝ) : ℝ :=
  |c.vertex| * ((13 : ℝ)^6)^2 * (hardShiftJitterBound/c.mass) * (expNegInvGlue 1/P)

private theorem lateSpatialSlabConstant_nonneg (c : Constants) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ lateSpatialSlabConstant c P := by
  unfold lateSpatialSlabConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (div_nonneg hardShiftJitterBound_nonneg (hardShift_mass_pos c).le))
    (div_nonneg (expNegInvGlue.nonneg _) hP)

set_option maxHeartbeats 950000 in
private theorem lateSpatialSlab_scaled (c : Constants) {B ε P : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (hP : 0 < P)
    (hcap : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ v : Space3, ‖v‖ = 1 →
      (∫ z, capBump τ v z ∂phaseTwo) = P*τ^2)
    (v : Space3) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (o : HardShiftOutgoingFibre) (z : Sample) (he : ε ≤ o.1) :
    |hardShiftReverseCoeff c B c.mass v i a s o z| ≤
      lateSpatialSlabConstant c P * ((ε/c.mass)⁻¹)^197 := by
  let m := c.mass
  let x := ε/m
  let y := x⁻¹
  let ρ := ε*(ε/c.mass)^6
  let L := 1 + |Real.log x|
  let M := 4*m + 2*m^2/ρ
  let T := 1 + 2*(M/ρ)
  let J := hardShiftJitterBound / (ρ/L)
  let A := expNegInvGlue 1 / (P*(ρ/m)^2)
  have hm : 0 < m := hardShift_mass_pos c
  have hx : 0 < x := div_pos hε hm
  have hx₁ : x ≤ 1 := (div_le_one hm).mpr hεm
  have hy : 1 ≤ y := (one_le_inv₀ hx).mpr hx₁
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hρ : 0 < ρ := mul_pos hε (pow_pos hx _)
  have hρForm : ρ = m*x^7 := by
    change ε * x^6 = m*x^7
    rw [show x^7 = x*x^6 from pow_succ' _ _, ← mul_assoc, mul_comm m x,
      show x*m = ε from div_mul_cancel₀ _ hm.ne']
  have hτ : ρ/m = x^7 := by rw [hρForm, mul_div_cancel_left₀ _ hm.ne']
  have hρInv : ρ⁻¹ = m⁻¹*y^7 := by rw [hρForm, mul_inv, inv_pow]
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLUpper : L ≤ y := by
    have hlog := Real.log_le_sub_one_of_pos hy₀
    change Real.log x⁻¹ ≤ y - 1 at hlog
    rw [Real.log_inv] at hlog
    dsimp only [L]
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx₁)]
    linarith only [hlog]
  have hTForm : T = 1 + 8*y^7 + 4*y^14 := by
    dsimp only [T, M]
    simp only [div_eq_mul_inv, hρInv]
    field_simp [hm.ne']
    ring
  have hTUpper : T ≤ 13*y^14 := by
    have h₁ : 1 ≤ y^14 := one_le_pow₀ hy
    have h₇ : y^7 ≤ y^14 := pow_le_pow_right₀ hy (by decide)
    rw [hTForm]
    linarith only [h₁,h₇]
  have hJ : 0 ≤ J := div_nonneg hardShiftJitterBound_nonneg (div_nonneg hρ.le hL.le)
  have hJUpper : J ≤ (hardShiftJitterBound/m)*y^8 := by
    calc
      J = (hardShiftJitterBound/m)*(L*y^7) := by
        dsimp only [J]
        rw [div_div_eq_mul_div, div_eq_mul_inv (hardShiftJitterBound*L), hρInv]
        ring
      _ ≤ _ := by
        rw [show y^8 = y*y^7 from pow_succ' _ _]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLUpper (pow_nonneg hy₀.le _))
          (div_nonneg hardShiftJitterBound_nonneg hm.le)
  have hA₀ : 0 ≤ A := div_nonneg (expNegInvGlue.nonneg _) (mul_nonneg hP.le (sq_nonneg _))
  have hAForm : A = (expNegInvGlue 1/P)*y^14 := by
    dsimp only [A]
    rw [hτ, ← pow_mul]
    change expNegInvGlue 1 / (P*x^14) = _
    rw [div_eq_mul_inv, mul_inv, show (x^14)⁻¹ = y^14 from (inv_pow x 14).symm]
    ring
  have hpre : (|c.vertex|/(2*ρ)) * (2*m) = |c.vertex| * y^7 := by
    rw [div_eq_mul_inv, mul_inv, hρInv]
    calc
      _ = |c.vertex| * y^7*(m*m⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hm.ne', mul_one]
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  let u := hardShiftToJitter c k i z
  by_cases h : out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ m ∧ activeSample k u ∧
      future (Canonical.HardShift.shifted c k i u.1)
  · rw [hardShiftReverseCoeff, ite_eq_left h]
    obtain ⟨ho,hk,hmask,hcut,hu,_⟩ := h
    have htotal : total k = (o.1,v) := hardShiftTriple_total ho.1 ho.2 o.2.2
    have hE : energy k = o.1 := congrArg Prod.fst htotal
    have hεk : ε ≤ energy k := hE.symm ▸ he
    have hr : ρ ≤ radius k := hardShiftReverseSlab_lower_le_radius c hB hε hk hmask hεk
    have hrad := hρ.trans_le hr
    have hgeometry := hardShiftMask_geometry c hB hsmall k hk hmask
    have hsoft := (hardShiftSoft_le k i hk hgeometry.1.2.2.1 (a 2)).trans
      (mul_le_mul_of_nonneg_left hcut (by norm_num))
    have hmaskBounds := hardShiftMask_bounds c B (arguments k)
    have hf₁ : |(-c.vertex * hardShiftMask c B (arguments k) / (2*radius k))| ≤
        |c.vertex|/(2*ρ) := by
      rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hmaskBounds.1,
        abs_of_pos (by positivity : 0 < 2*radius k)]
      refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hmaskBounds.2)
        (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hr (by norm_num))
    have hf₂ : |∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)| ≤ (T^6)^2 := by
      rw [Fin.prod_univ_two, abs_mul, pow_two]
      exact mul_le_mul (hardShiftReverseSlab_spinEntry_bound c hB hsmall hε hk hmask hεk hcut i u hu _ _ _)
        (hardShiftReverseSlab_spinEntry_bound c hB hsmall hε hk hmask hεk hcut i u hu _ _ _)
        (abs_nonneg _) (by positivity)
    have he₀ := hε.trans_le hεk
    have hτLower : ρ/m ≤ Canonical.HardShift.ratio k := by
      unfold Canonical.HardShift.ratio
      exact (div_le_div_of_nonneg_left hρ.le he₀ hcut).trans (div_le_div_of_nonneg_right hr he₀.le)
    let nref : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
    let n : Angle := ⟨direction k, mem_sphere_zero_iff_norm.mpr hgeometry.1.2.2.1⟩
    have hcapRange : ρ/m ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hρ hm, by rw [hτ]; exact pow_le_one₀ hx.le hx₁⟩
    have hang : angular (Canonical.HardShift.ratio k) (direction k) z.2 ≤ A := by
      have h := hardShiftReverse_angular_le nref hcapRange.1 hτLower n z.2
      rw [hcap _ hcapRange _ (mem_sphere_zero_iff_norm.mp nref.property)] at h
      exact h
    have hslope : ρ/L ≤ hardShiftJitterSlope c k := by
      have hs := hardShiftReverseSlab_slope_lower c hB hε hk hmask hεk hcut
      dsimp only at hs
      change ρ / (L + |Real.log (m/m)|) ≤ hardShiftJitterSlope c k at hs
      simpa only [div_self hm.ne', Real.log_one, abs_zero, add_zero] using hs
    have hspos := (div_pos hρ hL).trans_le hslope
    have hj : jitter ((z.1-hardShiftBaseEnergy k i) / hardShiftJitterSlope c k) /
        hardShiftJitterSlope c k ≤ J :=
      (div_le_div_of_nonneg_right (hardShift_jitter_le _) hspos.le).trans
        (div_le_div_of_nonneg_left hardShiftJitterBound_nonneg (div_pos hρ hL) hslope)
    have hden : |(hardShiftIncomingDensity c k i z).toReal| ≤ J*A := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, hardShiftIncomingDensity, hardShiftEnergyDensity,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (div_nonneg (hardShift_jitter_nonneg _) hspos.le),
        ENNReal.toReal_ofReal (hardShift_angular_nonneg _ _ _)]
      exact mul_le_mul hj hang (hardShift_angular_nonneg _ _ _) hJ
    simp only [abs_mul]
    change |(-c.vertex * hardShiftMask c B (arguments k) / (2*radius k))| * |soft k i (a 2)| *
      |∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)| *
      |(hardShiftIncomingDensity c k i z).toReal| ≤ lateSpatialSlabConstant c P * y^197
    calc
      _ ≤ (|c.vertex|/(2*ρ)) * (2*m) * (T^6)^2 * (J*A) := by gcongr
      _ = |c.vertex| * y^7 * (T^6)^2 * (J*A) := by rw [hpre]
      _ ≤ |c.vertex| * y^7 * ((13*y^14)^6)^2 * (((hardShiftJitterBound/m)*y^8)*A) := by
        gcongr
      _ = _ := by rw [hAForm]; dsimp only [lateSpatialSlabConstant, m]; ring
  · rw [hardShiftReverseCoeff, ite_eq_right h, abs_zero]
    exact mul_nonneg (lateSpatialSlabConstant_nonneg c hP.le) (pow_nonneg hy₀.le _)

/-- A single inverse power works uniformly on the small positive outgoing slabs. -/
theorem late_spatial_slab (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) :
    ∃ d : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v i a s (o : HardShiftOutgoingFibre) z,
      ε ≤ o.1 → |hardShiftReverseCoeff c B c.mass v i a s o z| ≤ (ε^d)⁻¹ := by
  obtain ⟨P, hP, hcap⟩ := late_spatial_cap
  have hm := hardShift_mass_pos c
  let K := lateSpatialSlabConstant c P * c.mass^197
  have hK : 0 ≤ K := mul_nonneg (lateSpatialSlabConstant_nonneg c hP.le) (pow_nonneg hm.le _)
  refine ⟨198, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hm, Ioc_mem_nhdsGT (inv_pos.mpr (show 0 < K+1 by positivity))]
    with ε hε hsmall v i a s o z he
  have hKε : K ≤ ε⁻¹ := (le_add_of_nonneg_right zero_le_one).trans
    (by simpa only [inv_inv] using inv_anti₀ hε.1 hsmall.2)
  calc
    _ ≤ lateSpatialSlabConstant c P * ((ε/c.mass)⁻¹)^197 :=
      lateSpatialSlab_scaled c hB hb hε.1 hε.2 hP hcap v i a s o z he
    _ = K * (ε⁻¹)^197 := by
      rw [inv_div, div_eq_mul_inv c.mass ε, mul_pow]
      dsimp only [K]
      ring
    _ ≤ ε⁻¹ * (ε⁻¹)^197 := mul_le_mul_of_nonneg_right hKε (by positivity [hε.1])
    _ = (ε^198)⁻¹ := by rw [inv_pow]; ring

end QG.Scalar.Scattering
