import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalizedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingComparableBands
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRapidEnvelope

/-! One calibrated shell family with a common exterior collar at every requested order. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical SchwartzMap

namespace QG.Scalar.Binding.PressureFillingLocalizedFamily

open QG.Canonical.BodyPlacement (Supported)
open PressureFillingCalibratedRank (BoseKineticOutcome oneDate_calibrated_kinetic_range_with_radius_cap)
open PressureFillingCalibratedCollars (calibrated_kinetic_interval)
open PressureFillingComparableBands (eventually_comparable_dilated_profile_in_filling)
open PressureFillingLocalizedRange (AttainedSelection exists_attainedSelection attained_calibrated_exterior)
open PressureFillingMomentumBump (momentumBump momentumBump_nonneg)
open PressureFillingOccupationLocalization (test)
open PressureFillingPhysicalBoseMenu (rounded_degree_le)
open PressureFillingRapidEnvelope (rapid_exterior_envelope polarNorm_le_two)
open PressureFillingWindowFourier (windowKernel)
open private chart_pos from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

variable {c : Constants} {x : Realized c} {radius : Radius} {p : Body.Calibration radius}
variable {b lower entropy ξ A r penalty q pull rate σ : ℝ} {z g : ℝ → ℝ}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy}
variable {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ} {η : 𝓢(ℝ, ℂ)}

/-- The same final isometry has the exact calibrated kinetic window,
canonical leg support and a rapid exterior test in its contracted chart. -/
structure LocalizedKineticShell
    (O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull rate)
    (target σ physicalSize exteriorRadius : ℝ) (bound : ℕ → ℝ) where
  attained : AttainedSelection O.selection target σ
  filling : ∀ u, Supported x (attained.install u) (fun n k _ =>
    ∀ j : Fin n, frequency c (k j) ∈ Body.filling physicalSize)
  exterior : ∀ (m : ℕ) (u : O.selection.range),
    let K := oneDatePrefilterScale p A
    let degree := 2 * ∑ i, oneDatePrefilterPopulation D ξ K i
    ‖test x (div_pos (chart_pos c O.chart_pos) attained.scale_positive)
      exteriorRadius degree (attained.install u)‖ ≤ bound m / K ^ m * ‖u‖

/-- The original soft price uses the same scale for the bank and the final band. -/
abbrev LocalizedBoseShell
    (O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull rate)
    (σ exteriorRadius : ℝ) (bound : ℕ → ℝ) :=
  LocalizedKineticShell O ((oneDatePrefilterScale p A) ^ 4 / A) σ A exteriorRadius bound

set_option maxHeartbeats 1600000 in
/-- The same physical modes and retained range work at every tested order.
Only the scalar constants depend on the order. The window width is chosen
after the calibrated bank and may vary above its uniform power lower bound. -/
theorem oneDate_localized_kinetic_shell (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε δ exteriorRadius γ Γ d₀ d₁ : ℝ}
    (hb : 0 < b) (hLower : 0 < lower) (hUpper : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε)
    (hδ : 0 < δ) (hExterior : b < exteriorRadius)
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (slack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ tail : Fin D.size → ℕ → ℝ,
      ∃ (r : ℝ) (η : 𝓢(ℝ, ℂ)) (penalty q pull : ℝ) (bound : ℕ → ℝ),
        (∀ m, 0 ≤ bound m) ∧
        ∀ᶠ A : ℝ in atTop,
          ∃ O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack),
            ∀ physicalSize ∈ Icc (γ * A) (Γ * A), ∀ target : ℝ,
              target / ((oneDatePrefilterScale p A) ^ 4 / A) ∈ Icc d₀ d₁ →
              ∀ σ : ℝ, (oneDatePrefilterScale p A) ^ δ ≤ A * σ →
                Nonempty (LocalizedKineticShell O target σ physicalSize exteriorRadius bound) := by
  let cap := (exteriorRadius - b) / 2
  have hCap : 0 < cap := half_pos (sub_pos.mpr hExterior)
  obtain ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, hRates, r, hr, hrCap, _, time, hTime, hTimes,
    η, hη, hNorm, penalty, hPenalty, q, _, pull, hPull, hOutcome⟩ :=
    oneDate_calibrated_kinetic_range_with_radius_cap x p hb hUpper hSlack hε hCap
  let S := d₁ / lower
  have hS : 0 < S := div_pos hd₁ hLower
  let collar := min (cap / S) ((2 * Real.pi * time) / S)
  have hCollar : 0 < collar := lt_min (div_pos hCap hS) (div_pos (by positivity) hS)
  have hSpatial : S * collar ≤ cap := by
    calc
      _ ≤ S * (cap / S) := mul_le_mul_of_nonneg_left (min_le_left _ _) hS.le
      _ = _ := by field_simp [hS.ne']
  have hTemporal : S * collar ≤ 2 * Real.pi * time := by
    calc
      _ ≤ S * ((2 * Real.pi * time) / S) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le
      _ = _ := by field_simp [hS.ne']
  have hFinalTimes (i : Fin D.size) : 2 * Real.pi * time + S * collar ≤ τ i := by
    linarith only [hTemporal, hTimes i]
  have hFinalRadius : b + (r + S * collar) ≤ exteriorRadius := by
    dsimp [cap] at hrCap hSpatial
    linarith only [hrCap, hSpatial]
  have hβ₀ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have he := Real.one_lt_exp_iff.mpr (mul_pos (hβ₀.trans hβ) ((D.lo_pos i).trans (D.tag_inside i).1))
    exact div_nonneg zero_le_one (sub_nonneg.mpr he.le)
  let Q := ∑ i, 2 * (oneDatePrefilterDensity D ξ i * oneDateBosePopulation β (D.tag i))
  have hDegree (K : ℝ) (hK : 0 ≤ K) :
      ((2 * ∑ i, oneDatePrefilterPopulation D ξ K i : ℕ) : ℝ) ≤ Q * K ^ 3 :=
    by simpa only [Nat.cast_mul, Nat.cast_ofNat, Q] using
      rounded_degree_le D hξ.2.le (by positivity) hK hz
  have hQ : 0 ≤ Q := by
    have h := hDegree 1 zero_le_one
    simpa only [one_pow, mul_one] using (Nat.cast_nonneg _).trans h
  let L := (∫ z, ‖windowKernel z‖) * ((∫ t, ‖η t‖) * (∫ z, momentumBump r z))
  have hL : 0 ≤ L := mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg (momentumBump_nonneg r)))
  have hReads (m : ℕ) := attained_calibrated_exterior (x := x) hδ hCollar (m + 40)
  choose C hC hRead using hReads
  let bound (m : ℕ) :=
    2 * pull * (L * Q * (Fintype.card Component : ℝ) * (∑ i, tail i (m + 43)) + C m)
  have hTail (N : ℕ) : 0 ≤ ∑ i, tail i N := Finset.sum_nonneg fun i _ => (hRates i).2.2.2 N
  have hBound (m : ℕ) : 0 ≤ bound m := by
    dsimp [bound]
    exact mul_nonneg (mul_nonneg (by norm_num) hPull.le)
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hQ) (Nat.cast_nonneg _)) (hTail _)) (hC m))
  refine ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, r, η, penalty, q, pull, bound, hBound, ?_⟩
  have hWindowPower : Tendsto (fun A : ℝ => (oneDatePrefilterScale p A) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (oneDate_prefilterScale_atTop p)
  filter_upwards [hOutcome, (oneDate_prefilterScale_atTop p).eventually_ge_atTop 1,
    hWindowPower.eventually_gt_atTop (4 * Real.sqrt (S ^ 2 * penalty⁻¹)),
    eventually_comparable_dilated_profile_in_filling (c := c) (ξ := ξ) p D hγ hΓ hd₀ hS]
    with A hO hK hPower hBand
  obtain ⟨O⟩ := hO
  refine ⟨O, fun physicalSize hSize target hTarget σ hWidth => ?_⟩
  let K := oneDatePrefilterScale p A
  let hi := K ^ 4 / A
  let lo := lower * K ^ 4 / A
  have hσ : 0 < σ := by
    by_contra! hσ
    exact ((Real.rpow_pos_of_pos O.scale_pos δ).trans_le hWidth).not_ge
      (mul_nonpos_of_nonneg_of_nonpos O.chart_pos.le hσ)
  obtain ⟨_, hlo, hInterval, _⟩ := calibrated_kinetic_interval p O.chart_pos hLower hUpper
  have hhi : 0 < hi := hlo.trans hInterval
  have hTargetPos : 0 < target := (div_pos_iff_of_pos_right hhi).mp (hd₀.trans_le hTarget.1)
  have hRatio : target / lo = (target / hi) / lower := by
    have hEq : lo = lower * hi := by dsimp [lo, hi]; ring
    rw [hEq, div_div, mul_comm]
  have hSbound : target / lo ≤ S := by
    rw [hRatio]
    exact div_le_div_of_nonneg_right hTarget.2 hLower.le
  have hRMS : Real.sqrt ((target / lo) ^ 2 * penalty⁻¹) ≤ Real.sqrt (S ^ 2 * penalty⁻¹) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hTargetPos.le hlo.le) hSbound _)
      (inv_nonneg.mpr hPenalty.le)
  have hSmallσ : 2 * (2 * Real.sqrt ((target / lo) ^ 2 * penalty⁻¹) / (A * σ)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (mul_pos O.chart_pos hσ), one_mul]
    linarith only [hRMS, hPower.trans_le hWidth]
  obtain ⟨V⟩ := exists_attainedSelection O.selection O.chart_pos hσ hlo hInterval.le
    hTargetPos hPenalty hSmallσ
  have hScale : V.scale ∈ Icc d₀ S :=
    ⟨hTarget.1.trans V.scale_mem.1, V.scale_mem.2.trans hSbound⟩
  have hPolar : ‖V.polar‖ ≤ 2 := V.polar_norm.trans (polarNorm_le_two hSmallσ)
  refine ⟨⟨V, ?_, ?_⟩⟩
  · intro u n
    exact ((V.supported u).2 n).mono fun k hk j hj => hBand physicalSize hSize V.scale hScale n k (hk j hj).1
  · intro m u degreeK degree
    have h := hRead m O V hK hσ hWidth (by norm_num : (0 : ℝ) ≤ 2) hPolar
      hScale.2 hr hTime.le hFinalTimes hFinalRadius hη hNorm (m + 43)
      (fun i => (hRates i).2.2.2 _) u
    exact h.trans (mul_le_mul_of_nonneg_right
      (rapid_exterior_envelope m hK (hDegree K O.scale_pos.le)
        hL (Nat.cast_nonneg _) hPull.le (hTail _)) (norm_nonneg _))

/-- A single rate family for the exact soft price in its original filling band. -/
theorem oneDate_localized_bose_shell (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε δ exteriorRadius : ℝ}
    (hb : 0 < b) (hLower : 0 < lower) (hUpper : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε)
    (hδ : 0 < δ) (hExterior : b < exteriorRadius) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (slack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ tail : Fin D.size → ℕ → ℝ,
      ∃ (r : ℝ) (η : 𝓢(ℝ, ℂ)) (penalty q pull : ℝ) (bound : ℕ → ℝ),
        (∀ m, 0 ≤ bound m) ∧
        ∀ᶠ A : ℝ in atTop,
          ∃ O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack),
            ∀ σ : ℝ, (oneDatePrefilterScale p A) ^ δ ≤ A * σ →
              Nonempty (LocalizedBoseShell O σ exteriorRadius bound) := by
  obtain ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, r, η, penalty, q, pull, bound, hBound, hA⟩ :=
    oneDate_localized_kinetic_shell x p hb hLower hUpper hSlack hε hδ hExterior
      (γ := 1) (Γ := 1) (d₀ := 1) (d₁ := 1) one_pos one_pos one_pos one_pos
  refine ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, r, η, penalty, q, pull, bound, hBound, ?_⟩
  filter_upwards [hA] with A h
  obtain ⟨O, hShell⟩ := h
  let target := (oneDatePrefilterScale p A) ^ 4 / A
  have hTarget : 0 < target := div_pos (pow_pos O.scale_pos _) O.chart_pos
  refine ⟨O, fun σ hWidth => hShell A (by simp only [one_mul, mem_Icc, le_refl, and_self])
    target (by rw [div_self hTarget.ne']; exact ⟨le_rfl, le_rfl⟩) σ hWidth⟩

end QG.Scalar.Binding.PressureFillingLocalizedFamily
