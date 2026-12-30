import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageEquation
import QG.Scalar.Measurements.Stations.Waves.StationWavePeakBound

/-! A two-derivative time estimate buys one inverse angular eigenvalue.
The positive coefficient is absorbed at the supremum over all tests. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ScalarModel.Null

/-- One complex wave and the action of its two coefficients on tests. -/
structure StationWaveAverageSystem (l d A B : ℝ) (K : Set ℝ) (n : ℕ)
    (m : ModeIndex) (Y : ℝ × ℝ → ℂ) (u v : ℝ × ℝ → ℝ) : Prop where
  continuous : ContinuousOn Y (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d)
  axis : ∀ t ∈ Icc (0:ℝ) l, Y (t,0) = 0
  equation : ∀ p ∈ Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d, ContDiffAt ℝ 2 Y p ∧
    deriv (deriv (fun r => Y (p.1,r))) p.2 =
      deriv (deriv (fun t => Y (t,p.2))) p.1 +
        (stationWavePotential id u v m p : ℂ) * Y p
  coefficients : ∀ r ∈ Ioo (0:ℝ) d,
    ContinuousOn (fun s => u (s,r)) (Icc (0:ℝ) l) ∧
    ContinuousOn (fun s => v (s,r)) (Icc (0:ℝ) l) ∧
    ∀ {j : ℕ}, j ≤ n → ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l K A 1 j φ →
      StationWaveTimeTest l K A (B-B⁻¹/2) j (fun t => (B-(1+r^2*u (t,r)))*φ t) ∧
      StationWaveTimeTest l K A (B+1) j (fun t => v (t,r)*φ t)

private theorem stationWaveAverageRegular {M A B H R r d : ℝ}
    (hM : 0 ≤ M) (hA : 1 ≤ A) (hB : 1 ≤ B) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (hr : r ∈ Ioo (0:ℝ) d) {a x y z w : ℂ} (ha : ‖a‖ ≤ H*R)
    (hx : ‖x‖ ≤ 1*A*A*M) (hy : ‖y‖ ≤ 1*A*M) (hz : ‖z‖ ≤ M)
    (hw : ‖w‖ ≤ (B+1)*M) :
    ‖r^2 • (x + 2*a*y + a^2*z + w)‖ ≤
      d^2 * (A^2 + 2*H*A + H^2 + (B+1)) * (R^2*M) := by
  have hp := zero_le_one.trans hR
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  have hR₂ : R ≤ R^2 := le_self_pow₀ hR (by norm_num)
  have hM₂ := mul_le_mul_of_nonneg_right (hR.trans hR₂) hM
  rw [one_mul] at hx hy hM₂
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg r),mul_assoc (d^2)]
  refine mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le 2) ?_ (norm_nonneg _) (sq_nonneg _)
  rw [add_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [sq A]
    exact hx.trans (mul_le_mul_of_nonneg_left hM₂ (by positivity))
  · rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hy (norm_nonneg _)
      (by positivity)).trans ?_
    calc
      _ = 2*H*A*(R*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₂ hM) (by positivity)
  · rw [norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hz (norm_nonneg _)
      (sq_nonneg _)).trans_eq ?_
    ring
  · exact hw.trans (mul_le_mul_of_nonneg_left hM₂ (by positivity))

variable {l A B : ℝ}

/-- Shrinking the radius from e to b gains one angular eigenvalue at
the cost of two derivatives and two powers of the temporal scale. -/
theorem stationWaveAverageStep (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B)
    {b e : ℝ} (hb : 0 < b) (he : b < e) :
    ∃ D ≥ (0:ℝ), ∀ {m : ModeIndex}, 0 < angular m →
    ∀ {d : ℝ}, e ≤ d → ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
    ∀ {n : ℕ} {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
      StationWaveAverageSystem l d A B K n m Y u v →
    ∀ {k : ℤ} {R M : ℝ}, 1 ≤ R → |(k:ℝ)| ≤ R → 0 ≤ M →
    ∀ {j : ℕ}, j+2 ≤ n →
      (∀ φ : ℝ → ℝ, StationWaveTimeTest l K A 1 j φ →
        ∀ r ∈ Ioo (0:ℝ) e, ‖stationWaveAverage l k Y φ r‖ ≤ M) →
      ∀ ψ : ℝ → ℝ, StationWaveTimeTest l K A 1 (j+2) ψ →
        ∀ r ∈ Ioo (0:ℝ) b, angular m * ‖stationWaveAverage l k Y ψ r‖ ≤ D*(R^2*M) := by
  let κ := B⁻¹ / 2
  let H := ‖(2 * Real.pi * Complex.I : ℂ) / l‖
  let L := e^2 * (A^2 + 2*H*A + H^2 + (B+1))
  have he₀ := hb.trans he
  have hH : 0 ≤ H := norm_nonneg _
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  have hκ : 0 < κ := half_pos (inv_pos.mpr hB₀)
  have hκB : κ < B := by
    dsimp [κ]
    linarith only [inv_le_one_of_one_le₀ hB,hB]
  have hL : 0 ≤ L := by unfold L; positivity
  have hp : 0 < κ * (e-b)^2 := mul_pos hκ (pow_pos (sub_pos.mpr he) 2)
  refine ⟨(6*e^2 + e^2*L)/(κ*(e-b)^2),by positivity,?_⟩
  intro m hm d hed K hK n Y u v wave k R M hR hk hM j hj low
  let G := stationWaveAverage l k Y
  let S := G '' {φ | StationWaveTimeTest l K A 1 (j+2) φ}
  have hk' : ‖(2 * Real.pi * Complex.I * k / l : ℂ)‖ ≤ H*R := by
    rw [mul_div_right_comm, norm_mul, ← Complex.ofReal_intCast, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hk hH
  have hSub : Ioo (0:ℝ) e ⊆ Ioo (0:ℝ) d := Ioo_subset_Ioo_right hed
  have hPeak := stationWavePeakBound he₀ hm hκ hκB.le hM
    (show 0 ≤ L*(R^2*M) by positivity) (S := S)
  have hTest : ∀ f ∈ S, ContinuousOn f (Icc 0 e) ∧ f 0 = 0 ∧
      ∀ r ∈ Ioo (0:ℝ) e, ‖f r‖ ≤ M ∧ DifferentiableAt ℝ f r ∧
        DifferentiableAt ℝ (deriv f) r ∧
        ∃ g ∈ S, ‖r^2 • deriv (deriv f) r - (angular m*B) • f r‖ ≤
          L*(R^2*M) + angular m*(B-κ)*‖g r‖ := by
    rintro _ ⟨φ,hφ,rfl⟩
    change StationWaveTimeTest l K A 1 (j+2) φ at hφ
    refine ⟨(stationWaveAverageContinuous hl k wave.continuous hφ.smooth.continuous).mono
      (Icc_subset_Icc_right hed),?_,?_⟩
    · change (∫ t in (0:ℝ)..l, Y (t,0) * (φ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)) = 0
      refine Eq.trans ?_ (intervalIntegral.integral_zero (μ := volume) (a := (0:ℝ)) (b := l))
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hl.le] at ht
      simp only [wave.axis t ht,zero_mul]
    intro r hr
    obtain ⟨h₁,h₂⟩ := stationWaveAverageRadial hl k (Y := Y)
      (fun p h => (wave.equation p h).1) hφ.smooth.continuous (hSub hr)
    have hValue := low φ (hφ.lower (by omega)) r hr
    refine ⟨hValue,h₁,h₂.differentiableAt,?_⟩
    obtain ⟨hu,hv,mul⟩ := wave.coefficients r (hSub hr)
    obtain ⟨h₃,h₄⟩ := mul hj hφ
    let χ := fun t => (B-(1+r^2*u (t,r)))*φ t
    have hPos : 0 < B-κ := sub_pos.mpr hκB
    let θ := fun t => (B-κ)⁻¹ * χ t
    refine ⟨G θ,⟨θ,h₃.normalize hPos,rfl⟩,?_⟩
    have hNorm : ‖G χ r‖ = (B-κ)*‖G θ r‖ := by
      unfold θ G
      rw [stationWaveAverage_const_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hPos).le,
        mul_inv_cancel_left₀ hPos.ne']
    have localBound (ψ) (hψ : StationWaveTimeTest l K A 1 j ψ) := low ψ hψ r hr
    have hEq := stationWaveAverageEquation hl k B wave.equation hφ.smooth
      (hφ.support.trans hK) (hSub hr) hu hv
    dsimp only at hEq
    unfold G
    rw [hEq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact stationWaveAverageRegular hM hA hB hH hR hr hk'
        (hφ.deriv.deriv.price (by positivity) localBound)
        ((hφ.deriv.lower (by omega)).price (by positivity) localBound)
        hValue ((h₄.lower (by omega)).price (by positivity) localBound)
    · rw [norm_smul,Real.norm_of_nonneg hm.le]
      change angular m * ‖G χ r‖ ≤ angular m * (B-κ) * ‖G θ r‖
      rw [hNorm,mul_assoc]
  intro ψ hψ r hr
  have hr' : r ∈ Ioo (0:ℝ) e := ⟨hr.1,hr.2.trans he⟩
  have hAt := hPeak hTest (G ψ) ⟨ψ,hψ,rfl⟩ r hr'
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  have hM₂ : M ≤ R^2*M := le_mul_of_one_le_left hM (one_le_pow₀ hR)
  calc
    _ = angular m * κ * ((e-b)^2 * ‖G ψ r‖) := by unfold G; ring
    _ ≤ angular m * κ * ((e-r)^2 * ‖G ψ r‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr he.le) (sub_le_sub_left hr.2.le e) 2)
        (norm_nonneg _)) (mul_nonneg hm.le hκ.le)
    _ ≤ 6*e^2*M + e^2*(L*(R^2*M)) := hAt
    _ ≤ 6*e^2*(R^2*M) + e^2*(L*(R^2*M)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hM₂ (by positivity)) _
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
