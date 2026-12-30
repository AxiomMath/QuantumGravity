import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftRestore
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReadoutFitted
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumTaylor

/-! The Hilbert error of the phase-oriented spectral expansion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c} {H : Hilbert}

private theorem vacuum_return_price {K s b L : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hs : s = L*b^2) (hs₁ : s ≤ 1) :
    let ρ := |b|+|s|
    L^(-(1/2:ℝ))*|b| +
      ((L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/4:ℝ))) +
        K*(s^2+|b| * s*L^(1/8:ℝ)) + 2*|b| * (2*L^(-(1/2:ℝ)))) +
      s*L^(-(1:ℝ)) ≤ (8+K)*(ρ^2+ρ*L^(-(1/4:ℝ))) := by
  intro ρ
  have hl := zero_lt_one.trans_le hL
  have hs₀ : 0 ≤ s := hs.symm ▸ mul_nonneg hl.le (sq_nonneg b)
  have hsρ : s ≤ ρ := (le_abs_self s).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hbρ : |b| ≤ ρ := le_add_of_nonneg_right (abs_nonneg s)
  have hρ := hs₀.trans hsρ
  have hHalf : L^(-(1/2:ℝ)) ≤ L^(-(1/4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hOne : L^(-(1:ℝ)) ≤ L^(-(1/4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hb : |b| ≤ L^(-(1/2:ℝ)) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, ← Real.rpow_natCast (L^(-(1/2:ℝ))) 2,← Real.rpow_mul hl.le]
    norm_num
    rw [Real.rpow_neg_one,← one_div,le_div_iff₀ hl,mul_comm,← hs]
    exact hs₁
  have hSmall : |b| * L^(1/8:ℝ) ≤ L^(-(1/4:ℝ)) := by
    calc
      _ ≤ L^(-(1/2:ℝ))*L^(1/8:ℝ) := by gcongr
      _ ≤ _ := by rw [← Real.rpow_add hl]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hTaylor : L^(1/8:ℝ)*b^2 ≤ ρ*L^(-(1/4:ℝ)) := by
    rw [← sq_abs b, pow_two,← mul_assoc,mul_comm (L^(1/8:ℝ)),mul_comm ρ]
    gcongr
  have hMix : |b| * s*L^(1/8:ℝ) ≤ ρ*L^(-(1/4:ℝ)) := by
    rw [mul_comm |b|,mul_assoc]
    gcongr
  have hRest := mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ hs₀ hsρ 2) hMix) hK
  have hTail := mul_le_mul hsρ hOne (by positivity) hρ
  have hErr := mul_le_mul hbρ hHalf (by positivity) hρ
  have hQuarter := mul_le_mul_of_nonneg_right hbρ (by positivity : 0 ≤ L^(-(1/4:ℝ)))
  linarith only [hRest,hTaylor,hTail,hErr,hQuarter,sq_nonneg ρ,mul_nonneg hρ (by positivity :
    0 ≤ L^(-(1/4:ℝ)))]

private theorem vacuum_exit_triangle (P : Unitary H H) {Ω u v z W : H.E}
    (hP : P Ω = Ω) {s b d e r : ℝ} (hs : 0 ≤ s)
    (hW : ‖W-P z‖ ≤ d)
    (hz : ‖z-Ω-(s • v + b • P.symm u)‖ ≤ e)
    (hv : ‖P v-v‖ ≤ r) :
    ‖W-Ω-((s:ℂ) • v + (b:ℂ) • u)‖ ≤ d+e+s*r := by
  have hD : ‖(s:ℂ) • (P v-v)‖ ≤ s*r := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hv hs
  rw [show W-Ω-((s:ℂ) • v + (b:ℂ) • u) =
      (W-P z)+P (z-Ω-(s • v+b • P.symm u))+(s:ℂ) • (P v-v) by
      simp only [map_sub,map_add,hP,← Complex.coe_smul,map_smul,P.apply_symm_apply,smul_sub]
      abel]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hW (P.norm_map _ |>.le.trans hz))) hD)

/-- Compare the inverse image of the actual derivative to the filtered
pair at the same scale. Only the Hilbert part of the opening price enters. -/
theorem inner_filtered_pair_approx (w : Field x) (S : Sectors x.H)
    (d : History) (hd : closing c d) (D : RareGapCut) (P : ℕ → Unitary x.H x.H)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hPair : ∀ᶠ n in atTop, let u := rareReturn_filteredPairColumn S d hd D (L n)
      ‖(P n).symm u-u‖ ≤ (L n)^(-(1/2:ℝ)))
    (hOpening : ∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n)-rareReturn_filteredPairColumn S d hd D (L n))
        (F n/L n)) :
    ∀ᶠ n in atTop, ‖(P n).symm (rareReturn_exitDerivative w d (L n)) -
      rareReturn_filteredPairColumn S d hd D (L n)‖ ≤ 2*(L n)^(-(1/2:ℝ)) := by
  obtain ⟨F,hF,hOpen⟩ := hOpening
  filter_upwards [hL.eventually_gt_atTop 0,hPair,hOpen,hF (1/2) (by norm_num)]
    with n hl hPair ⟨z,hz,hzN⟩ hF
  obtain ⟨y,hy,hyN⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by norm_num : (0:ℝ) ≤ 1/2) hz
  rw [← (powerZero _ _ _).mp hy] at hyN
  have hN : F n/L n ≤ (L n)^(-(1/2:ℝ)) := by
    rw [zero_add] at hF
    calc
      _ ≤ (L n)^(1/2:ℝ)/L n := div_le_div_of_nonneg_right ((le_abs_self _).trans hF) hl.le
      _ = _ := by rw [← Real.rpow_sub_one hl.ne']; norm_num
  let u := rareReturn_filteredPairColumn (x := x) S d hd D (L n)
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((P n).symm u) _).trans (add_le_add ?_ hPair)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact hyN.trans (hzN.trans hN)

/-- Restore a displaced single and a pair in one common spectral frame.
The constant depends only on the bound for the normalized fitted label. -/
theorem inner_vacuum_price_quarter (S : Sectors H) (P : Unitary H H) (hP : P S.vac = S.vac)
    {L b s N : ℝ} (hL : 1 ≤ L) (hs : s = L*b^2) (hs' : s ∈ Icc (0:ℝ) 1)
    {g : Amp} (hg : Amplitude g) (hgN : normAmp g ≤ N)
    {v u w W z : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g)
    (hv₀ : ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) (hPv : ‖P v - v‖ ≤ L^(-(1:ℝ)))
    (hu : ∀ m, m ≠ 2 → S.wave m u =ᵐ[volume] 0) (huN : ‖u‖ ≤ L^(1/8:ℝ))
    (hw : ‖P.symm w-u‖ ≤ 2*L^(-(1/2:ℝ)))
    (hW : ‖W-P (S.displacement (s • g) z)‖ ≤ L^(-(1/2:ℝ))*|b|)
    (hz : ‖z-S.vac-b • P.symm w‖ ≤ L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/4:ℝ))) :
    let ρ := |b|+|s|
    ‖W-S.vac-((s:ℂ) • v + (b:ℂ) • w)‖ ≤
      (8+max (N^2) (54*N))*(ρ^2+ρ*L^(-(1/4:ℝ))) := by
  let K := max (N^2) (54*N)
  have hK : 0 ≤ K := (sq_nonneg _).trans (le_max_left _ _)
  have hRestore := softRestore_displacement_approx S hg hgN hv hv₀ hu hw hs' z b
  refine (vacuum_exit_triangle P hP hs'.1 hW hRestore hPv).trans
    (le_trans ?_ (vacuum_return_price hK hL hs hs'.2))
  have hs₀ := hs'.1
  gcongr

/-- Specialization with the stronger differentiated clock price. -/
theorem inner_vacuum_price (S : Sectors H) (P : Unitary H H) (hP : P S.vac = S.vac)
    {L b s N : ℝ} (hL : 1 ≤ L) (hs : s = L*b^2) (hs' : s ∈ Icc (0:ℝ) 1)
    {g : Amp} (hg : Amplitude g) (hgN : normAmp g ≤ N)
    {v u w W z : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g)
    (hv₀ : ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) (hPv : ‖P v - v‖ ≤ L^(-(1:ℝ)))
    (hu : ∀ m, m ≠ 2 → S.wave m u =ᵐ[volume] 0) (huN : ‖u‖ ≤ L^(1/8:ℝ))
    (hw : ‖P.symm w-u‖ ≤ 2*L^(-(1/2:ℝ)))
    (hW : ‖W-P (S.displacement (s • g) z)‖ ≤ L^(-(1/2:ℝ))*|b|)
    (hz : ‖z-S.vac-b • P.symm w‖ ≤ L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/2:ℝ))) :
    let ρ := |b|+|s|
    ‖W-S.vac-((s:ℂ) • v + (b:ℂ) • w)‖ ≤
      (8+max (N^2) (54*N))*(ρ^2+ρ*L^(-(1/4:ℝ))) := by
  exact inner_vacuum_price_quarter S P hP hL hs hs' hg hgN hv hv₀ hPv hu huN hw hW
    (hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (abs_nonneg b))))

end QG.Scalar.Dynamics.Radiation
