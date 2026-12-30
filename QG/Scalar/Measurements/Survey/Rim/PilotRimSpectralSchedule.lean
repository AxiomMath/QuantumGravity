import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralBand

/-! Arbitrary inverse powers at the stationary pilot resolution. -/

noncomputable section
open Set Filter Metric QG.ScalarModel
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (frequency)
open private angularTail_mono from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem rim_spectral_scalars {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop,
      let n := (N : ℝ)
      let ε := n ^ (-1/96 : ℝ)
      let δ := ρ * n ^ (-23/24 : ℝ)
      let κ := k * n ^ (31/32 : ℝ)
      0 < N ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧ (κ*δ)⁻¹ ≤ 1 ∧
        δ*ε^4 = ρ/n ∧ κ*(ε^9)⁻¹*ε^2 = k*n^(25/24 : ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hδ : Tendsto (fun N : ℕ => ρ*(N:ℝ)^(-23/24:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 23/24)).comp hn).const_mul ρ
  have hδ₁ := hδ.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/96)).comp hn
  filter_upwards [eventually_gt_atTop 0,hδ₁,hGrow.eventually_ge_atTop (k*ρ)⁻¹]
    with N hN hδup hGrowN
  intro n ε δ κ
  have hn₀ : 0 < n := Nat.cast_pos.mpr hN
  have hn₁ : 1 ≤ n := Nat.one_le_cast_iff_ne_zero.mpr hN.ne'
  have hε : 0 < ε := Real.rpow_pos_of_pos hn₀ _
  have hκδ : κ*δ = (k*ρ)*n^(1/96 : ℝ) := by
    dsimp only [κ,δ]
    rw [mul_mul_mul_comm, ← Real.rpow_add hn₀]
    norm_num
  have hInv : (κ*δ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [hκδ,mul_comm,← div_le_iff₀ (mul_pos hk hρ),one_div]
    exact hGrowN
  refine ⟨hN,hε,Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num),
    mul_pos hρ (Real.rpow_pos_of_pos hn₀ _),hδup.le,
    mul_pos hk (Real.rpow_pos_of_pos hn₀ _),hInv,?_,?_⟩
  · dsimp only [δ,ε]
    rw [← Real.rpow_mul_natCast hn₀.le, mul_assoc, ← Real.rpow_add hn₀,
      show (-23/24:ℝ)+(-1/96)*((4:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,div_eq_mul_inv]
  · dsimp only [κ,ε]
    rw [← Real.rpow_mul_natCast hn₀.le,← Real.rpow_mul_natCast hn₀.le,
      ← Real.rpow_neg hn₀.le, mul_assoc, mul_assoc, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    norm_num

private theorem rim_spectral_transport (c : Constants) (χ : ContDiffBump (0 : Space3))
    (y p : Space3) (lo hi cost : ℝ) {r r' K K' : ℝ}
    (hrEq : r' = r) (hKEq : K' = K) (hr : 0 < r) (hr' : 0 < r')
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖)
    (hAnn' : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r', χ.rOut < ‖q‖)
    (h : ∀ i, angularTail modes cost (grazingOddAnnulus K' lo hi)
      (pilotChosenRimAxis c i K' (pilotRimNormalize (pilotRimTensor χ y p hr' K' hAnn')))) :
    ∀ i, angularTail modes cost (grazingOddAnnulus K lo hi)
      (pilotChosenRimAxis c i K (pilotRimNormalize (pilotRimTensor χ y p hr K hAnn))) := by
  subst r'
  subst K'
  exact h

/-- On the stationary r = ρ/N and K = k N^(25/24) schedule, a single
flat-unit tensor pays both spectral bounds at each fixed order.
The receiving band can contain extra degrees. -/
theorem pilotRimNormalized_scheduledSpectra (c : Constants) (χ : ContDiffBump (0 : Space3))
    {lo hi k ρ : ℝ} (hlo : 0 < lo) (hk : 0 < k) (hρ : 0 < ρ) (order : ℕ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24 : ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      flat (f,0) (f,0) = 1 ∧
      ∀ (i : Fin 6) (A : Annulus), (grazingOddAnnulus K lo hi).band ⊆ A.band →
        frequencyTail (C/(N:ℝ)^order) (pairedCarriers p (K/4)) (pilotChosenRimAxis c i K f) ∧
        angularTail modes (C/(N:ℝ)^order) A (pilotChosenRimAxis c i K f) := by
  let m := 48*order+24
  obtain ⟨X,L,hX,_,freq⟩ := pilotRimNormalized_frequencyTail c χ (hi := hi) hlo m
  obtain ⟨Y,L',hY,_,ang⟩ := pilotRimNormalized_angularTail c χ (hi := hi) hlo m
  let Cq := X/(ρ*(k*ρ)^m)
  let C := max Cq Y
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  refine ⟨C,hCq.trans (le_max_left _ _),?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp hn
  have hs : Tendsto (fun N : ℕ => ρ/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,← div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hn).const_mul ρ
  have hsLt := hs.eventually_lt_const (lt_min zero_lt_one (half_pos hlo))
  filter_upwards [rim_spectral_scalars hk hρ, hg.eventually_ge_atTop (max L L'/(k*ρ)),hsLt]
    with N hSc hG hSmall
  intro K r y p hy hHi hp hTan hr hAnn f
  let n := (N : ℝ)
  let ε := n^(-1/96:ℝ)
  let δ := ρ*n^(-23/24:ℝ)
  let κ := k*n^(31/32:ℝ)
  obtain ⟨hN,hε,hε₁,hδ,hδ₁,hκ,hκδ,hrEq,hKEq⟩ := hSc
  have hn₀ : 0 < n := Nat.cast_pos.mpr hN
  have hn₁ : 1 ≤ n := Nat.one_le_cast_iff_ne_zero.mpr hN.ne'
  have hKr : K*r = (k*ρ)*n^(1/24:ℝ) := by
    calc
      K*r = (k*ρ)*(n^(25/24:ℝ)*n⁻¹) := by
        dsimp only [K,r,n]
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hn₀]; norm_num
  have hKrBig : max L L' ≤ K*r := by
    rw [hKr,mul_comm]
    exact (div_le_iff₀ (mul_pos hk hρ)).mp hG
  have hRadius : r ≤ min 1 (lo/2) := hSmall.le
  obtain ⟨hUnit,hFreq⟩ := freq y p hy hHi hp hTan hr hRadius
    ((le_max_left _ _).trans hKrBig) hAnn
  have hRate : C/n^order = C * n^(-(order:ℝ)) := by
    rw [Real.rpow_neg hn₀.le, Real.rpow_natCast, div_eq_mul_inv]
  have hFprice : X/(r*(K*r)^m) ≤ C/n^order := by
    have hEq : X/(r*(K*r)^m) = Cq*n^(1-(m:ℝ)/24:ℝ) := by
      rw [hKr,mul_pow,← Real.rpow_mul_natCast hn₀.le]
      change X/(ρ/n*((k*ρ)^m*n^((1/24:ℝ)*(m:ℝ)))) =
        X/(ρ*(k*ρ)^m)*n^(1-(m:ℝ)/24:ℝ)
      rw [Real.rpow_sub hn₀, Real.rpow_one, show (1/24:ℝ) * (m:ℝ) = (m:ℝ)/24 by ring]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    have hsInf : 1-(m:ℝ)/24 ≤ -(order:ℝ) := by
      dsimp [m]
      push_cast
      linarith
    rw [hEq, hRate]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hn₁ hsInf)
      (Real.rpow_nonneg hn₀.le _) (hCq.trans (le_max_left _ _))
  have hAprice : Y * ε^(2*m+2) ≤ C/n^order := by
    change Y * (n^(-1/96:ℝ))^(2*m+2) ≤ _
    rw [← Real.rpow_mul_natCast hn₀.le, hRate]
    have hexp : (-1/96:ℝ)*((2*m+2:ℕ):ℝ) ≤ -(order:ℝ) := by
      dsimp [m]
      push_cast
      linarith
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hn₁ hexp)
      (Real.rpow_nonneg hn₀.le _) (hCq.trans (le_max_left _ _))
  have hAready : ∀ i, angularTail modes (Y * ε^(2*m+2)) (grazingOddAnnulus K lo hi)
      (pilotChosenRimAxis c i K f) := by
    have heR : δ*ε^4 = r := hrEq
    have heK : κ*(ε^9)⁻¹*ε^2 = K := hKEq
    have h := ang y p hy hHi hTan hδ hδ₁ hε hε₁ hκ hκδ
    have hAnn' : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (δ*ε^4),
        χ.rOut < ‖q‖ := by rwa [heR]
    have hPrice : L' ≤ (κ*(ε^9)⁻¹*ε^2)*(δ*ε^4) := by
      rw [heR,heK]
      exact (le_max_right _ _).trans hKrBig
    have hRadius' : δ*ε^4 ≤ min 1 (lo/2) := by rwa [heR]
    exact rim_spectral_transport c χ y p lo hi _ heR heK hr
      (mul_pos hδ (pow_pos hε _)) hAnn hAnn'
      (h (hp.trans heK.symm) hRadius' hPrice hAnn')
  refine ⟨hUnit,?_⟩
  intro i A hA
  refine ⟨⟨(hFreq i).1,(hFreq i).2.trans hFprice⟩, ?_⟩
  exact angularTail_mono (pilotRimAngularTail_enlarge hA (hAready i)) hAprice

/-- A single bound controls the chosen bands for both stationary slots,
uniformly in the location and tangent momentum of the literal tensor. -/
theorem eventually_pilotRim_registeredSpectra (c : Constants) (χ : ContDiffBump (0 : Space3))
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) {lo hi ρ d D : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hρ : 0 < ρ) (hd : d < lo/2) (hD : 2*hi < D)
    (order : ℕ) :
    ∃ E ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ {C separation M : ℝ}
        (B : PilotChosenBands N C d D separation (fun i => κ i * frequency N i) M)
        (i : Fin 6), i.val < 2 →
      let K := κ i * frequency N i
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      flat (f,0) (f,0) = 1 ∧
      frequencyTail (E/(N:ℝ)^order) (pairedCarriers p (K/4)) (pilotChosenRimAxis c i K f) ∧
      angularTail modes (E/(N:ℝ)^order) (B.bands i) (pilotChosenRimAxis c i K f) := by
  have hSpectra (i : Fin 6) := pilotRimNormalized_scheduledSpectra c χ (hi := hi) hlo (hκ i) hρ order
  choose E hE hSpectra using hSpectra
  let total := ∑ i, E i
  have hTotal (i : Fin 6) : E i ≤ total :=
    Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)
  refine ⟨total, (hE 0).trans (hTotal 0), ?_⟩
  let threshold := max (4/lo) (max (1/(lo/2-d)) (1/(D-2*hi)))
  have hCut (i : Fin 6) : ∀ᶠ N : ℕ in atTop, threshold ≤ κ i * (N:ℝ)^(25/24:ℝ) := by
    have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 25/24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (hκ i)
    exact hGrow.eventually_ge_atTop threshold
  filter_upwards [eventually_all.mpr hSpectra, eventually_all.mpr hCut] with N hSpectraN hCutN
  intro C separation M B i hslot K r y p hy hHi hp hTan hr hAnn f
  have hFrequency : frequency N i = (N:ℝ)^(25/24:ℝ) := by simp only [frequency,hslot,↓reduceIte]
  have hLarge : threshold ≤ K := by simpa only [K,hFrequency] using hCutN i
  have hDegree : 2 ≤ K*lo/2 := by
    have h := (div_le_iff₀ hlo).mp ((le_max_left _ _).trans hLarge)
    linarith only [h]
  have hLower : 1 ≤ (lo/2-d)*K := by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hd)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge))
  have hUpper : 1 ≤ (D-2*hi)*K := by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hD)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
  have hBand := pilotRim_oddBand_subset B i hslot hlo hhi hDegree hD hLower hUpper
  have spec := hSpectraN i
  simp only [← hFrequency] at spec
  obtain ⟨hUnit,hTails⟩ := spec y p hy hHi hp hTan hr hAnn
  obtain ⟨hFreq,hAng⟩ := hTails i (B.bands i) hBand
  have hBudget : E i/(N:ℝ)^order ≤ total/(N:ℝ)^order :=
    div_le_div_of_nonneg_right (hTotal i) (pow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨hUnit, ⟨hFreq.1,hFreq.2.trans hBudget⟩, angularTail_mono hAng hBudget⟩

end QG.Scalar.Measurements.Stations
