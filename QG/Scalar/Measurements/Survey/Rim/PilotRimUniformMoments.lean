import QG.Scalar.Measurements.Survey.Rim.PilotRimGridMomentWeights
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralSchedule

/-! Uniform polynomial moments on the stationary pilot resolution. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.Boson.Labels
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The flat-normalized literal tensor has uniformly bounded ordinary
gain-weighted graph moments in units of the carrier K. The condition
`1 ≤ r (K r)^48` holds eventually on the stationary schedule. -/
theorem pilotRimNormalized_graphMoments (c : Constants) (χ : ContDiffBump (0 : Space3))
    {lo hi : ℝ} (hlo : 0 < lo) (j : ℕ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 1 ≤ L ∧ ∀ (y p : Space3) {r K : ℝ},
      lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) → r ≤ min 1 (lo/2) → L ≤ K*r → 1 ≤ r*(K*r)^48 →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      ∀ i : Fin 6,
        let F := fun k : Space3 => (1+‖k‖/K)^(2*j) * ScalarModel.sq (pilotChosenRimAxis c i K f) k
        Integrable F ∧ (∫ k, F k) ≤ M := by
  obtain ⟨a,C,L,ha,hC,hL,hFlat⟩ := pilotRimTensor_flat_bounds χ (hi := hi) hlo
  obtain ⟨A,hA,hExt⟩ := pilotRimTensor_exteriorGraph χ hi (j+1) 48
  obtain ⟨_,B,_,_,hFourier⟩ := pilotRimTensor_fourier_bounds χ hi 48
  let n : ℝ := Fintype.card Component
  let I := grazingInfraredBallMass
  let Q := (9/4:ℝ)^(2*(j+1))
  let W := (5/4:ℝ)^(2*j)
  let G := ‖fieldScale c.hbar‖^2*c.hbar
  let M := (a⁻¹*G) * (4*(Q*C+n*A^2)+W*(n*B^2*I/16))
  have hG : 0 ≤ G := mul_nonneg (sq_nonneg _) c.quantum.le
  have hI := grazingInfraredBallMass_nonneg
  refine ⟨M,L,by have : 0 ≤ I := hI; dsimp only [M,Q,W,n]; positivity,hL,?_⟩
  intro y p r K hy hHi hp hTan hr hrSmall hKr hDen hAnn f i
  let g := pilotRimTensor χ y p hr K hAnn
  let t := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  let P := K*r
  have hP : 1 ≤ P := hL.trans hKr
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hK : 0 < K := (mul_pos_iff_of_pos_right hr).mp hP₀
  have hR₁ := hrSmall.trans (min_le_left _ _)
  have hg := (hFlat y p hy hHi hp hTan hr hrSmall hKr hAnn).1
  have hg₀ := ha.trans_le hg.1
  have ht : t^2 ≤ a⁻¹ := by
    dsimp only [t]
    rw [inv_pow,Real.sq_sqrt hg₀.le]
    exact inv_anti₀ ha hg.1
  have hOut := hExt y p hHi hp hr hR₁ hK hP hAnn
  have hLow := (hFourier y p hHi hp hr hR₁ hK hP hAnn).2
  let low := B*Real.sqrt r/(P^3*P^48)
  have hOut' : n*(A/(r*P^48))^2 ≤ n*A^2 := by
    have hDiv : A/(r*P^48) ≤ A := div_le_self hA hDen
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDiv _) (by dsimp [n]; positivity)
  have hLowSq : low^2 = B^2*r/(P^3*P^48)^2 := by
    dsimp only [low]
    rw [div_pow,mul_pow,Real.sq_sqrt hr.le]
  have hKrp : K^3*r = P^3/r^2 := by dsimp only [P]; field_simp
  have hIr : K*(n*low^2)*((K/4)^2*I) ≤ n*B^2*I/16 := by
    have hId : K*(n*low^2)*((K/4)^2*I) = (n*B^2*I/16)/((r*P^48)^2*P^3) := by
      rw [hLowSq]
      calc
        _ = (n*B^2*I/16)*(K^3*r)/(P^3*P^48)^2 := by ring
        _ = _ := by rw [hKrp]; field_simp
    rw [hId]
    exact div_le_self (by have : 0 ≤ I := hI; dsimp only [n]; positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hDen) (one_le_pow₀ hP))
  obtain ⟨hIntegrable,hMoment⟩ := pilotRim_gridAxis_moment c i j g p (t := t) hK hp hOut hLow
  refine ⟨hIntegrable,hMoment.trans ?_⟩
  change t^2*G * (4*(Q*flat (g,0) (g,0) + n*(A/(r*P^48))^2) +
      W*K*(n*low^2)*((K/4)^2*I)) ≤ M
  have hMoment₀ : 0 ≤ 4*(Q*flat (g,0) (g,0) + n*(A/(r*P^48))^2) +
      W*K*(n*low^2)*((K/4)^2*I) := by
    have : 0 ≤ flat (g,0) (g,0) := hg₀.le
    have : 0 ≤ I := hI
    dsimp only [n,Q,W]
    positivity
  rw [show W*K*(n*low^2)*((K/4)^2*I) = W*(K*(n*low^2)*((K/4)^2*I)) by ring] at hMoment₀ ⊢
  exact mul_le_mul (mul_le_mul_of_nonneg_right ht hG)
    (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hg.2 (by dsimp [Q]; positivity)) hOut') (by norm_num))
      (mul_le_mul_of_nonneg_left hIr (by dsimp [W]; positivity))) hMoment₀ (by positivity)

/-- On `r = ρ/N`, `K = k N^(25/24)`, each fixed graph moment has
a common eventual bound with the same unmodified carrier at every order. -/
theorem pilotRimNormalized_scheduledMoments (c : Constants) (χ : ContDiffBump (0 : Space3))
    {lo hi k ρ : ℝ} (hlo : 0 < lo) (hk : 0 < k) (hρ : 0 < ρ) (j : ℕ) :
    ∃ M ≥ 0, ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24:ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      ∀ i : Fin 6,
        let F := fun q : Space3 => (1+‖q‖/K)^(2*j) * ScalarModel.sq (pilotChosenRimAxis c i K f) q
        Integrable F ∧ (∫ q, F q) ≤ M := by
  obtain ⟨M,L,hM,_,hMoments⟩ := pilotRimNormalized_graphMoments c χ (hi := hi) hlo j
  refine ⟨M,hM,?_⟩
  let S := ρ*(k*ρ)^48
  have hS : 0 < S := by dsimp [S]; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp hn
  have hs : Tendsto (fun N : ℕ => ρ/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,← div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hn).const_mul ρ
  filter_upwards [eventually_gt_atTop (0:ℕ), hg.eventually_ge_atTop (L/(k*ρ)),
    hs.eventually_lt_const (lt_min zero_lt_one (half_pos hlo)),hn.eventually_ge_atTop S⁻¹]
    with N hN hGrow hRadius hSize
  intro K r y p hy hHi hp hTan hr hAnn f i
  let n := (N:ℝ)
  have hn₀ : 0 < n := Nat.cast_pos.mpr hN
  have hKr : K*r = (k*ρ)*n^(1/24:ℝ) := by
    calc
      K*r = (k*ρ)*(n^(25/24:ℝ)*n⁻¹) := by dsimp only [K,r,n]; rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hn₀]; norm_num
  have hLarge : L ≤ K*r := by
    rw [hKr,mul_comm]
    exact (div_le_iff₀ (mul_pos hk hρ)).mp hGrow
  have hScale : r*(K*r)^48 = S*n := by
    rw [hKr,mul_pow,← Real.rpow_mul_natCast hn₀.le]
    change ρ/n*((k*ρ)^48*n^((1/24:ℝ)*((48:ℕ):ℝ))) = _
    rw [show (1/24:ℝ)*((48:ℕ):ℝ) = 2 by norm_num, Real.rpow_two]
    dsimp only [S]
    field_simp
  have hEnough : 1 ≤ r*(K*r)^48 := by
    rw [hScale,mul_comm,← div_le_iff₀ hS,one_div]
    exact hSize
  exact hMoments y p hy hHi hp hTan hr hRadius.le hLarge hEnough hAnn i

end QG.Scalar.Measurements.Stations
