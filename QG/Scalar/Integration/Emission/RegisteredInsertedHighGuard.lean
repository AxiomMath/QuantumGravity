import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeCarrier
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
import QG.Scalar.Integration.Placement.RegisteredReserveThreshold

/-! The filling modes force rejection by the principal guard on the
entire inserted high residual. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.BodyPlacement Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (high_energy eventually_energy_envelope frequency_nonneg
  nearestScale_one_le priceTarget_eq bandSum_mono bandSum_le_insert)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos)
open private radius_le_level width_le_of_level from QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell
open private high_moment from QG.Scalar.Integration.Placement.RegisteredReserveThreshold

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {b : Radius}

private theorem high_filling_lower {c : Constants} {p : Body.Calibration b}
    {s : IdleLaw.Setting} {n : ℕ} {k : Shell n} {σ : Spins n} {e M τ C : ℝ}
    (hs : threshold s < M) (hC : C ≤ r s.1 ^ (1/10 : ℝ)) (hτ : τ ≤ 1/2048)
    (h : EmissionRest.High c p s e M τ C k σ) :
    priceTarget p true M - 1 ≤ Body.bandSum c k (Body.filling (nearestScale M)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hFill, _⟩ := h
  have hWidth := width_le_of_level (K := 1) hs zero_le_one (by simpa using hC)
    (by linarith : -1 + 2 * τ ≤ -(1/9 : ℝ))
  have hLower := (neg_le_abs _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hFill)
  unfold priceTarget
  linarith only [hLower, hWidth]

/-- One threshold works for all spatial carriers of the stated energy
and for every choice of guard schedule and lower cutoff. -/
theorem eventually_inserted_high_guard (p : Body.Calibration b) :
    ∀ᶠ M : ℝ in atTop,
      ∀ {c : Constants} {s : IdleLaw.Setting} {n : ℕ} {k : Shell n} {σ : Spins n} {e τ C : ℝ}
        (odd : Bool) (q : CarrierMomenta), threshold s < M →
        C ≤ r s.1 ^ (1/10 : ℝ) → τ ≤ 1/2048 → EmissionRest.High c p s e M τ C k σ →
        Body.energy c (insertMomenta c odd q k) ≤ Body.energy c k + 5 * r s.1 →
        ∀ (z : Schedule) (base J : ℝ), ¬ Guard.sharp c z base J (insertMomenta c odd q k) := by
  let K := (Body.kappa p true) ^ (-8/3 : ℝ)
  let L := K / 4
  let α := (64/65 : ℝ)^32 * ((2 : ℝ)^(-2/5 : ℝ) / 2 * L)
  let β := (2 * K)^(3/4 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (price_kappa_pos p true) _
  have hL : 0 < L := by unfold L; positivity
  have hα : 0 < α := by unfold α; positivity
  have hFillTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/3)).eventually_ge_atTop (1 / L)
  have hMomentTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/60)).eventually_gt_atTop (β / α)
  filter_upwards [eventually_ge_atTop (1 : ℝ), QG.Scalar.Microscopic.PhysicalCopyTrueMarker.nearestScale_bounds,
    eventually_energy_envelope p (show (0 : ℝ) < 1 by norm_num) 14 19, hFillTop, hMomentTop]
    with M hM hNear hEnvelope hFillLarge hMomentLarge
  intro c s n k σ e τ C odd q hs hC hτ h hInserted z base J hGuard
  let k' := insertMomenta c odd q k
  let t := (2 * M)^(-2/5 : ℝ)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hNearPos : 0 < nearestScale M := zero_lt_one.trans_le (nearestScale_one_le hM)
  have hPow : 0 ≤ M ^ (5/3 : ℝ) := Real.rpow_nonneg hMpos.le _
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hRatio : (1 : ℝ) / 2 ≤ M / nearestScale M :=
    (le_div_iff₀ hNearPos).mpr (by linarith only [hNear.2])
  have hPrice : 2 * (L * M^(5/3 : ℝ)) ≤ priceTarget p true M := by
    rw [priceTarget_eq p hM, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hPow
    change 2 * (K / 4) ≤ M / nearestScale M * K
    calc
      _ = (1 / 2 : ℝ) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRatio hK.le
  have hLarge : 1 ≤ L * M^(5/3 : ℝ) := (div_le_iff₀' hL).mp hFillLarge
  have hFill : L * M^(5/3 : ℝ) ≤ Body.bandSum c k (Body.filling (nearestScale M)) := by
    have hLower := high_filling_lower hs hC hτ h
    linarith only [hLarge, hPrice, hLower]
  have hBand : Body.filling (nearestScale M) ⊆ Ici t := by
    intro u hu
    exact (Real.rpow_le_rpow_of_nonpos hNearPos hNear.2 (by norm_num : (-2/5 : ℝ) ≤ 0)).trans hu.1
  have hSum : L * M^(5/3 : ℝ) ≤ ∑ i, if t ≤ frequency c (k' i) then frequency c (k' i) else 0 :=
    ((hFill.trans (bandSum_le_insert odd q k _)).trans (bandSum_mono k' hBand))
  have hB := (high_moment (b := L) ht k' hSum).1
  have ht₁ : t ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hM]) (by norm_num)
  have htRatio : t / 2 ≤ t / (1 + t) :=
    div_le_div_of_nonneg_left ht.le (by positivity) (by linarith only [ht₁])
  have hCoeff : (64/65 : ℝ)^32 * (t / 2 * L) ≤ (64/65 : ℝ)^32 * (t / (1+t) * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htRatio hL.le) (by norm_num)
  have hScale : ((64/65 : ℝ)^32 * (t / 2 * L)) * M^(5/3 : ℝ) = α * M^(19/15 : ℝ) := by
    dsimp only [α, t]
    have hPower : M^(-2/5 : ℝ) * M^(5/3 : ℝ) = M^(19/15 : ℝ) := by
      rw [← Real.rpow_add hMpos, show (-2/5 : ℝ) + 5/3 = 19/15 by norm_num]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMpos.le, ← hPower]
    ring
  have hLowerB : α * M^(19/15 : ℝ) ≤ Guard.B c k' := calc
    _ = _ := hScale.symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCoeff hPow).trans hB
  have hEnergy : Body.energy c k' ≤ 2 * K * M^(5/3 : ℝ) := by
    have hResidual := high_energy (K := 1) hs zero_le_one (by simpa using hC) hτ h
    norm_num at hResidual
    have hEnvelope' : priceTarget p true M + 14 + 19 * M^(10/9 : ℝ) ≤
        2 * K * M^(5/3 : ℝ) := by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hEnvelope
    refine le_trans ?_ hEnvelope'
    linarith only [hInserted, hResidual, radius_le_level hs]
  have hA := Fields.guardA_bounds c k'
  have hA₀ : 0 ≤ Guard.A c k' :=
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => frequency_nonneg c (k' i))).trans hA.1
  have hA₁ : Guard.A c k' ≤ 2 * K * M^(5/3 : ℝ) := hA.2.1.trans hEnergy
  have hGap : β < α * M^(1/60 : ℝ) := (div_lt_iff₀' hα).mp hMomentLarge
  have hUpperA : Guard.A c k' ^ (3/4 : ℝ) < α * M^(19/15 : ℝ) := calc
    _ ≤ (2 * K * M^(5/3 : ℝ))^(3/4 : ℝ) := Real.rpow_le_rpow hA₀ hA₁ (by norm_num)
    _ = β * M^(5/4 : ℝ) := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * K) hPow, ← Real.rpow_mul hMpos.le,
        show (5/3 : ℝ) * (3/4) = 5/4 by norm_num]
    _ < (α * M^(1/60 : ℝ)) * M^(5/4 : ℝ) :=
      mul_lt_mul_of_pos_right hGap (Real.rpow_pos_of_pos hMpos _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hMpos, show (1/60 : ℝ) + 5/4 = 19/15 by norm_num]
  exact (hUpperA.trans_le hLowerB).not_ge
    ((le_add_of_nonneg_left zero_le_one).trans hGuard.2.1)

end QG.Scalar.Integration.RegisteredEmission
