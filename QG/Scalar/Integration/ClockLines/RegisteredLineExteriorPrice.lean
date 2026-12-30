import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthExterior

/-! One template budget for the exterior powers on both amplitude charts. -/

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry NativePlaneLocality
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private amplitude_translated scalar_part_sub from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

private theorem unprojected_probe_mismatch {z w p : Amp}
    (hz : Amplitude z) (hw : Amplitude w) (hp : Amplitude p) (y : Space3) :
    ‖pairAmp p (scalar (DS.translate y z)) - pairAmp p (scalar (DS.translate y w))‖ ≤
      normAmp p * lpNorm (fun k => z k sc - w k sc) 2 volume := by
  let u := DS.translate y z
  let v := DS.translate y w
  have hu : Amplitude u := amplitude_translated hz y
  have hv : Amplitude v := amplitude_translated hw y
  have h₁ := amplitude_scalar_part hu
  have h₂ := amplitude_scalar_part hv
  have hSub : pairAmp p (scalar u) - pairAmp p (scalar v) = pairAmp p (scalar (u - v)) := by
    rw [scalar_part_sub, ← ampLp_inner hp h₁, ← ampLp_inner hp h₂,
      ← ampLp_inner hp (amplitude_sub h₁ h₂), ampLp_sub h₁ h₂, inner_sub_right]
  change ‖pairAmp p (scalar u) - pairAmp p (scalar v)‖ ≤ _
  rw [hSub]
  refine (pair_bound hp (amplitude_scalar_part (amplitude_sub hu hv))).trans_eq ?_
  rw [normAmp_scalar_eq_lpNorm (amplitude_sub hu hv)]
  exact congrArg (normAmp p * ·) (scalar_L2_distance_translate hz hw y)

/-- Outside the same active band, the template's matched probe list has
power at most half the edge on both the projected and full amplitude. -/
theorem lineExterior_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s₀ : Schedule} {j₀ : ℕ} (T : Stage s₀ j₀) :
    ∃ W ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      (hCount : S.count = T.count),
      (∀ q, S.probe q = T.probe (Fin.cast hCount q)) → S.edge = T.edge →
      1 ≤ s.m j → W ≤ s.band j → W ≤ r j →
      (∀ z : Amp, Amplitude z →
        scalar (S.project z) = scalar (nativeRadialPhysicalProject s j z)) →
      ReferenceActivationCost a s 10 j (2 * s.band j) →
      ∀ {R : ℝ}, active R j → ∀ (i : Bool) {z : Amp}, Amplitude z →
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => z k sc - native R j (referencePath a i t) k sc) 2 volume ≤ 1 / s.band j →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower S.probe (S.project (DS.translate y z)) ≤ S.edge / 2 ∧
        probePower S.probe (DS.translate y z) ≤ S.edge / 2 := by
  classical
  obtain ⟨Wproj, hWproj, hProjected⟩ := regularHeatScheduledTube_template_exterior_price a T
  choose C hC hTail using fun q : Fin T.count => regularHeatScheduledTube_reference_probe_tail (T.probes q).1
  let A q := 2 * C q + normAmp (T.probe q)
  let E := (T.count : ℝ) * (∑ q, A q) ^ 2
  let W := max Wproj (2 * E / T.edge)
  refine ⟨W, hWproj.trans (le_max_left _ _), ?_⟩
  intro s j S hc hp he hm hBand hR hProj hRef R hActive i z hz t ht hErr y hy
  refine ⟨hProjected S hc hp he hm ((le_max_left _ _).trans hBand)
    ((le_max_left _ _).trans hR) hProj hRef hActive i hz t ht hErr y hy, ?_⟩
  let b := s.band j
  let w := native R j (referencePath a i t)
  let evolution := (a.ref i).evolution
  let time := evolution.launch 8 + t
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hB : 0 ≤ 2 * b := by positivity
  have hyBand : b < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
  have hw : Amplitude w := amplitude_native (active_real_pos hActive) j (evolution.lift time).2.2.1
  obtain ⟨hDecay, _⟩ := hRef i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hActive)⟩
  have hA (q : Fin T.count) : 0 ≤ A q := add_nonneg (mul_nonneg (by norm_num) (hC q)) (Real.sqrt_nonneg _)
  have hEach (q : Fin S.count) :
      ‖pairAmp (S.probe q) (scalar (DS.translate y z))‖ ≤ (∑ l, A l) / b := by
    let l := Fin.cast hc q
    let p := T.probe l
    have hAnnular := (T.probes l).1
    have hRead : b ^ 2 * ‖pairAmp p (scalar (DS.translate y w))‖ ≤ C l * (2 * b) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb₀.le hyBand.le 2) (norm_nonneg _)).trans
        (hTail l evolution time hB (hDecay 0 (by decide)) (hDecay 1 (by decide)) R j hActive y)
    have hReference : ‖pairAmp p (scalar (DS.translate y w))‖ ≤ 2 * C l / b := by
      apply (le_div_iff₀ hb₀).mpr
      apply le_of_mul_le_mul_left (a := b) _ hb₀
      nlinarith only [hRead]
    let u := pairAmp p (scalar (DS.translate y z))
    let v := pairAmp p (scalar (DS.translate y w))
    rw [hp q]
    change ‖u‖ ≤ _
    calc
      ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ normAmp p * (1 / b) + 2 * C l / b := add_le_add
        ((unprojected_probe_mismatch hz hw hAnnular.1 y).trans
          (mul_le_mul_of_nonneg_left hErr (Real.sqrt_nonneg _))) hReference
      _ = A l / b := by dsimp only [A, p]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun q _ => hA q) (Finset.mem_univ l)) hb₀.le
  calc
    _ ≤ ∑ _q : Fin S.count, ((∑ l, A l) / b) ^ (2 : ℕ) :=
      Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hEach q) 2
    _ = E / b ^ (2 : ℕ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc, E, div_pow, mul_div_assoc]
    _ ≤ S.edge / 2 := by
      have hPrice : 2 * E / T.edge ≤ b ^ (2 : ℕ) :=
        ((le_max_right _ _).trans hBand).trans (le_self_pow₀ hb (by decide))
      have hEE := (div_le_iff₀ T.edgePositive).mp hPrice
      rw [he]
      apply (div_le_iff₀ (pow_pos hb₀ _)).mpr
      linarith only [hEE]

end QG.Scalar.Integration.RegisteredClockBlocks
