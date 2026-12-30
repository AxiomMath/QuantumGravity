import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
import QG.Boson.Irreducible

/-! The vacuum expectation of a bounded operator commuting with the
exterior ordinary Weyl operators is its scalar compression to every
exterior incident packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

private theorem vacuum_pair_of_ray (S : Sectors H) {f : Amp} (hf : Amplitude f)
    {x y : H.E}
    (hxy : ∀ a : ℂ, ⟪x,S.expVec (a • f)⟫_ℂ = ⟪S.expVec (-(a • f)),y⟫_ℂ) :
    ⟪S.expVec f,y⟫_ℂ = ⟪S.vac,y⟫_ℂ := by
  let L (j : ℕ) := sectorInner (S.wave j x) (exponentialSector f j)
  let R (j : ℕ) := sectorInner (exponentialSector f j) (S.wave j y)
  have hcoeff (a : ℂ) (n : ℕ) : a ^ n * L n = (-conj a) ^ n * R n := by
    apply sub_eq_zero.mp
    refine power_coeff_zero_real (a := fun j => a ^ j * L j - (-conj a) ^ j * R j) ?_ n
    intro t
    let c := (t : ℂ) * a
    have hs := (S.inner x (S.expVec (c • f))).sub (S.inner (S.expVec (-(c • f))) y)
    rw [sub_eq_zero.mpr (hxy c)] at hs
    refine hs.congr_fun fun j => ?_
    have hw : S.wave j (S.expVec (-(c • f))) =ᵐ[volume]
        (-c) ^ j • exponentialSector f j := by
      rw [← neg_smul, ← exponential_scale]
      exact S.exponential (amplitude_smul _ hf) j
    rw [sectorInner_congr EventuallyEq.rfl (S.exponential (amplitude_smul c hf) j),
      sectorInner_congr hw EventuallyEq.rfl, exponential_scale, sector_smul_right, sector_smul_left]
    simp only [c, map_pow, map_neg, map_mul, Complex.conj_ofReal, ← mul_neg, mul_pow, L, R]
    ring
  have hz (n : ℕ) (hn : n ≠ 0) : R n = 0 := by
    let a := Complex.exp ((Real.pi : ℂ) / (2 * (n : ℂ)) * Complex.I)
    have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have ha : a ^ n = Complex.I := by
      dsimp only [a]
      rw [← Complex.exp_nat_mul]
      calc
        _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
          congr 1
          field_simp
        _ = _ := Complex.exp_pi_div_two_mul_I
    have hac : conj a ^ n = -Complex.I := by rw [← map_pow, ha, Complex.conj_I]
    have h₁ : L n = (-1 : ℂ)^n * R n := by simpa using hcoeff 1 n
    have h₂ := hcoeff a n
    rw [ha, ← neg_one_mul (conj a), mul_pow, hac, h₁] at h₂
    have hh : Complex.I * (((-1 : ℂ) ^ n) * R n) = 0 := by
      linear_combination h₂ / 2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero)).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hp : ∀ n, sectorInner (S.wave n (S.expVec f)) (S.wave n y) = R n :=
    fun n => sectorInner_congr (S.exponential hf n) EventuallyEq.rfl
  have hp₀ : ∀ n, sectorInner (S.wave n S.vac) (S.wave n y) = R n := by
    intro n
    rw [Sectors.vac, sectorInner_congr (S.exponential zero_amplitude n) EventuallyEq.rfl]
    by_cases hn : n = 0
    · subst n
      congr 1
    · rw [hz n hn]
      have hzero : exponentialSector (0 : Amp) n = 0 := by
        funext k σ
        rw [exponentialSector, Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n))]
        · rw [zero_div, Pi.zero_apply, Pi.zero_apply]
        · rfl
      rw [hzero]
      simp [sectorInner]
  simp_rw [← (S.inner (S.expVec f) y).tsum_eq, ← (S.inner S.vac y).tsum_eq, hp, hp₀]

/-- Vacuum compression for any bounded operator commuting with the ordinary
Weyl action of labels supported outside the measured band. -/
theorem sharpReturn_offBand_commutant_expect (S : Sectors H) {V : Set Space3}
    (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      T (S.displacement f v) = S.displacement f (T v))
    {v : H.E} (hv : v ∈ sharpOffBand S V) :
    ⟪v,T v⟫_ℂ = ⟪S.vac,T S.vac⟫_ℂ * (‖v‖ : ℂ)^2 := by
  let s := ⟪S.vac,T S.vac⟫_ℂ
  have hvac {f : Amp} (hf : Amplitude f) (hV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
      ⟪S.expVec f,T S.vac⟫_ℂ = s := by
    apply vacuum_pair_of_ray S hf (x := T.adjoint S.vac)
    intro a
    let g := a • f
    have hg : Amplitude g := amplitude_smul a hf
    have hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0 := hV.mono fun k hk h => by
      change a • f k = 0
      rw [hk h, smul_zero]
    have he : ⟪S.vac,T (S.displacement g S.vac)⟫_ℂ =
        ⟪(S.displacement g).symm S.vac,T S.vac⟫_ℂ := by
      rw [hT g hg hgV]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (S.displacement g).inner_map_map ((S.displacement g).symm S.vac) (T S.vac)
    have hn : pairAmp (-g) (-g) = pairAmp g g := by simp [pairAmp]
    rw [S.displacement_symm hg,Sectors.vac,S.displacement_vac hg,
      S.displacement_vac (amplitude_neg hg),map_smul,inner_smul_right,inner_smul_left,
      hn,← Complex.exp_conj] at he
    simp only [map_div₀,map_neg,pair_conj g g,map_ofNat] at he
    rw [T.adjoint_inner_left]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) he
  have hbase (f : Amp) (hf : Amplitude f) (hV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
      ⟪T S.vac - s • S.vac, S.expVec f⟫_ℂ = 0 := by
    rw [← inner_conj_symm,inner_sub_right,inner_smul_right,hvac hf hV,Sectors.vac,
      S.coherent_pair hf zero_amplitude]
    simp [pairAmp]
  have hpair (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
      (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) :
      ⟪T (S.expVec g)-s • S.expVec g,S.expVec f⟫_ℂ = 0 := by
    let α := Complex.exp (-pairAmp g g / 2)
    have hmove : T (S.displacement g S.vac)-s • S.displacement g S.vac =
        S.displacement g (T S.vac-s • S.vac) := by
      rw [hT g hg hgV,map_sub,map_smul]
    have h := hmove
    rw [Sectors.vac,S.displacement_vac hg,map_smul,smul_comm s α,← smul_sub] at h
    have hv : (S.displacement g).symm (S.expVec f) =
        shiftCoeff (-g) f • S.expVec (-g+f) := by
      rw [S.displacement_symm hg,S.ordinary (amplitude_neg hg) hf]
    have hadd : ∀ᵐ k ∂volume, k ∈ V → (-g+f) k = 0 := by
      filter_upwards [hfV,hgV] with k hk hl hV
      simp [hk hV,hl hV]
    have hzero : ⟪S.displacement g (T S.vac-s • S.vac),S.expVec f⟫_ℂ = 0 := by
      calc
        _ = ⟪T S.vac-s • S.vac,(S.displacement g).symm (S.expVec f)⟫_ℂ := by
          conv_lhs => rw [← (S.displacement g).apply_symm_apply (S.expVec f)]
          exact (S.displacement g).inner_map_map _ _
        _ = 0 := by
          rw [hv,inner_smul_right,hbase _ (amplitude_add (amplitude_neg hg) hf) hadd,mul_zero]
    change α • (T (S.expVec g)-s • S.expVec g) =
      S.displacement g (T S.vac-s • S.vac) at h
    rw [← h,inner_smul_left] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _))
  let K := sharpOffBand S V
  let D : Op H := T - s • ContinuousLinearMap.id ℂ H.E
  have horth (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
      ∀ u ∈ K, ⟪S.expVec f,D u⟫_ℂ = 0 := by
    let G := (innerSL ℂ (S.expVec f)).comp D
    have hK : K ≤ G.ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨g,hg,hgV,rfl⟩
        change ⟪S.expVec f,T (S.expVec g)-s • S.expVec g⟫_ℂ = 0
        rw [← inner_conj_symm,hpair f g hf hg hfV hgV,map_zero]
      · exact G.isClosed_ker
    exact fun u hu => hK hu
  let G := innerSL ℂ (D v)
  have hK : K ≤ G.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,hfV,rfl⟩
      change ⟪D v,S.expVec f⟫_ℂ = 0
      rw [← inner_conj_symm,horth f hf hfV v hv,map_zero]
    · exact G.isClosed_ker
  have hz : ⟪D v,v⟫_ℂ = 0 := hK hv
  have hz' : ⟪v,D v⟫_ℂ = 0 := by rw [← inner_conj_symm,hz,map_zero]
  change ⟪v,T v-s • v⟫_ℂ = 0 at hz'
  rwa [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,sub_eq_zero] at hz'

/-- On normalized exterior packets, the norm of a self-adjoint local
operator is its norm on the vacuum. Applied to differences of conjugate
projections, this transfers the full vacuum-orbit continuity modulus. -/
theorem sharpReturn_offBand_commutant_norm (S : Sectors H) {V : Set Space3}
    (T : Op H) (hself : IsSelfAdjoint T)
    (hT : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      T (S.displacement f v) = S.displacement f (T v))
    {v : H.E} (hvN : ‖v‖ = 1) (hv : v ∈ sharpOffBand S V) :
    ‖T v‖ = ‖T S.vac‖ := by
  have hc (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0)
      (w : H.E) : (T*T) (S.displacement f w) = S.displacement f ((T*T) w) := by
    change T (T (S.displacement f w)) = S.displacement f (T (T w))
    rw [hT f hf hfV,hT f hf hfV]
  have h := sharpReturn_offBand_commutant_expect S (T*T) hc hv
  rw [hvN,Complex.ofReal_one,one_pow,mul_one] at h
  have hp (w : H.E) : ⟪w,(T*T) w⟫_ℂ = ⟪T w,T w⟫_ℂ := by
    change ⟪w,T (T w)⟫_ℂ = _
    simpa only [hself.adjoint_eq] using T.adjoint_inner_right w (T w)
  rw [hp,hp] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h₁ : (⟪T v,T v⟫_ℂ).re = ‖T v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (⟪T S.vac,T S.vac⟫_ℂ).re = ‖T S.vac‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact h₁.symm.trans ((congrArg Complex.re h).trans h₂)

end QG.Scalar.Fields
