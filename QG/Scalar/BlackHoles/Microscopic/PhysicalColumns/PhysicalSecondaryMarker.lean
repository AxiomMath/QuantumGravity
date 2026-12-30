import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkerRead
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingMarker

/-! The secondary triple on the original physical stationary mass scale. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Binding QG.Scalar.Laboratory
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalSecondaryMarker

open QG.Canonical.BodyPlacement (Supported nearestScale)
open PrivateMarkerScale (bank stretch stretch_pos)
open PhysicalFillingExterior (exteriorMass exteriorShell positionCoefficient test_exteriorMass)
open PhysicalMaskedFillingCutGraph (length_pos)
open PressureFillingOccupationLocalization (test)
open PhysicalFillingRestored (integrable_of_energy)
open private scaled_total from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateFockMarker
open private primary primary_eq primaryWindow secondary_bounds from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private markerCentre from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

variable {c : Constants} {a τ : ℝ}

/-- This is the actual binding secondary triple, with its narrower momentum radius. -/
structure Triple (x : Realized c) (a τ : ℝ) where
  vector : x.H.E
  norm_eq : ‖vector‖ = 1
  sector : x.F.wave 3 vector =ᵐ[volume] PrivateFockMarker.wave c false a τ
  off : ∀ n, n ≠ 3 → x.F.wave n vector =ᵐ[volume] 0
  support : ∀ k σ, PrivateFockMarker.wave c false a τ k σ ≠ 0 →
    (∀ i, Body.secondMarker a (frequency c (k i)) ∧ σ i = sc) ∧
      ‖Body.momentum c k‖ ≤ a ^ (-1 + 4 * τ / 5 : ℝ)

theorem eventually_triple (x : Realized c) (hτ : 0 < τ) (hτ' : τ ≤ 1/8) :
    ∀ᶠ a : ℝ in atTop, Nonempty (Triple x a τ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), PrivateFockMarker.eventually_unit x false hτ',
    PrivateFockMarker.eventually_support c false hτ hτ',
    (PrivateMarkerScale.bank_atTop false).eventually (oneDateMarkerRadius_eventually hτ')]
    with a ha hU hS hBank
  obtain ⟨_, _, u, _, hUnit, hOn, hOff⟩ := hU
  let s := stretch false a
  have hs : 0 < s := stretch_pos false ha
  refine ⟨⟨PressureFillingDilation.momentumDilation x s⁻¹ u, hUnit, hOn, hOff, ?_⟩⟩
  intro k σ hn
  obtain ⟨hA, hρ, hw, _⟩ := hBank
  have hne : oneDateMarkerPhysical c (bank false a) (bank false a ^ (-1+τ))
      (s • k) σ ≠ 0 := right_ne_zero_of_mul hn
  have hP := (oneDateMarkerPhysical_support c hA hρ hw hne).2.1
  rw [scaled_total, norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at hP
  have hEq : bank false a ^ (-1+τ) / s = a ^ (-1 + 4 * τ / 5 : ℝ) := by
    change (a^(4/5:ℝ))^(-1+τ) / a^(1/5:ℝ) = _
    rw [← Real.rpow_mul ha.le, ← Real.rpow_sub ha]
    congr 1
    ring
  refine ⟨fun i => ⟨(hS k σ hn).2 i, congrFun (PrivateFockMarker.scalar _ _ _ _ k σ hn) i⟩, ?_⟩
  exact ((lt_div_iff₀ hs).mpr hP).le.trans_eq hEq

namespace Triple

variable {x : Realized c} (S : Triple x a τ)

theorem supported : Supported x S.vector (fun n k σ => n = 3 ∧
    (∀ i, Body.secondMarker a (frequency c (k i)) ∧ σ i = sc) ∧
      ‖Body.momentum c k‖ ≤ a ^ (-1 + 4 * τ / 5 : ℝ)) := by
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [S.sector] with k hk σ hσ
    exact ⟨rfl, S.support k σ (by rwa [← hk])⟩
  · filter_upwards [S.off n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

theorem energy_supported : Supported x S.vector (fun n k _ =>
    n = 3 ∧ Body.energy c k ≤ 3 * (a ^ (-3/5:ℝ) + a ^ (-3/5:ℝ) / 30)) := by
  intro n
  refine (S.supported n).mono fun k hk σ hσ => ?_
  obtain ⟨hn, hl, _⟩ := hk σ hσ
  refine ⟨hn, ?_⟩
  subst n
  unfold Body.energy
  calc
    _ ≤ ∑ _ : Fin 3, (a ^ (-3/5:ℝ) + a ^ (-3/5:ℝ)/30) :=
      Finset.sum_le_sum fun j _ => (secondary_bounds.mp (hl j).1).2
    _ = _ := by simp; ring

theorem eq_of_marker {lower r δ : ℝ} (M : PrivateMarkerRead.Marker x false a τ lower r δ) :
    S.vector = M.vector := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro j
  by_cases hj : j = 3
  · subst j
    exact S.sector.trans M.sector.symm
  · exact (S.off j hj).trans (M.off j hj).symm

end Triple

/-- The secondary window lies below the original shifted primary window. -/
theorem eventually_apart : ∀ᶠ a : ℝ in atTop,
    ∀ h : ℝ, Body.secondMarker a h → Body.marker a true h = 0 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (2:ℝ)]
      with a ha hBig h hS
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hLt : a ^ (-3/5:ℝ) + a ^ (-3/5:ℝ)/30 < a ^ (-1/2:ℝ) := by
    have hPow : a ^ (-1/2:ℝ) = a ^ (-3/5:ℝ) * a ^ (1/10:ℝ) := by
      rw [← Real.rpow_add ha₀]
      congr 1
      norm_num
    rw [hPow]
    have hMul := mul_le_mul_of_nonneg_left hBig (Real.rpow_nonneg ha₀.le (-3/5))
    linarith [Real.rpow_pos_of_pos ha₀ (-3/5)]
  by_contra hn
  have hP : h ∈ primary a := hn
  rw [primary_eq ha₀] at hP
  have hLow : a ^ (-1/2:ℝ) ≤ h := by
    have hp := hP.1
    change markerCentre a true - a ^ (-3/4:ℝ)/20 < h at hp
    simp only [markerCentre, ite_true] at hp
    linarith [Real.rpow_nonneg ha₀.le (-3/4)]
  exact ((secondary_bounds.mp hS).2.trans_lt hLt).not_ge hLow

/-- Transport the rapid physical exterior to the Cartesian radius of the microscopic
placement. The literal sector read makes this uniform over realizations. -/
theorem eventually_physical_test (x : Realized c) {β : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hβ : 0 < β) (N : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ S : Triple x (nearestScale m) τ,
      ‖test x (length_pos x) (β*m) 3 S.vector‖ ≤ m ^ (-(N:ℝ)) := by
  obtain ⟨C, hC, hMarker⟩ := PrivateMarkerRead.eventually_marker x false hτ hτ'
    (lower := 1) (r := β/2) one_pos (half_pos hβ) (N+1)
  have hc := length_pos x
  let K := C * (2:ℝ) ^ (N+1)
  have hScale : Tendsto nearestScale atTop atTop := by
    apply tendsto_atTop_mono' atTop
      ((PhysicalCopyTrueMarker.nearestScale_bounds).mono fun m hm => hm.1)
    exact tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hScale.eventually hMarker, PhysicalCopyTrueMarker.nearestScale_bounds,
    eventually_ge_atTop (max 1 K)] with m hM hNear hm S
  let a := nearestScale m
  have hm₁ := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have ha : 0 < a := (half_pos hm₀).trans_le hNear.1
  have hChart : 0 < a * c.length := mul_pos ha hc
  let M := hM.some
  have hIn (σ : Spins 3) : Integrable (fun k => x.F.wave 3 S.vector k σ) :=
    integrable_of_energy x ((S.energy_supported 3).mono fun _ hk i hi => (hk i hi).2) σ
  have hA := test_exteriorMass x hc 3 (β*m) S.vector hIn
  have hB := test_exteriorMass x hChart 3 (β/2) S.vector hIn
  have hId : c.length * (β*m) / c.length = β*m := by field_simp [hc.ne']
  rw [hId] at hA
  have hMargin : (a*c.length) * (β/2) / c.length ≤ β*m := by
    calc
      _ = a*(β/2) := by field_simp [hc.ne']
      _ ≤ β*m := by linarith [mul_le_mul_of_nonneg_right hNear.2 (half_pos hβ).le]
  have hMass : exteriorMass (β*m) (positionCoefficient x 3 S.vector) ≤
      exteriorMass ((a*c.length)*(β/2)/c.length) (positionCoefficient x 3 S.vector) := by
    unfold exteriorMass
    exact Finset.sum_le_sum fun _ _ => lintegral_mono_set fun _ ⟨i, hi⟩ => ⟨i, hMargin.trans hi⟩
  rw [← hA, ← hB] at hMass
  have hTest := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hMass)
  refine hTest.trans ?_
  rw [S.eq_of_marker M]
  refine (M.exterior hChart (by rw [one_mul])).trans ?_
  have hK : K ≤ m := (le_max_right _ _).trans hm
  calc
    _ ≤ C / (m/2)^(N+1) :=
      div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) hNear.1 _)
    _ = K / m^(N+1) := by unfold K; rw [div_pow, div_div_eq_mul_div]
    _ ≤ m / m^(N+1) := div_le_div_of_nonneg_right hK (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast]
      nth_rw 1 [← Real.rpow_one m]
      rw [← Real.rpow_sub hm₀]
      congr 1
      push_cast
      ring

end QG.Scalar.Microscopic.PhysicalSecondaryMarker
