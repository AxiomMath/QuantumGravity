import QG.Scalar.Geometry.ForwardRates.ForwardWeightedLinearRows
import QG.Scalar.Geometry.ForwardRates.ForwardWeightedWordTime
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardPhysicalRows

/-! The accepted nonlinear difference and its linear error use the same
forced energy, with one spatial Taylor remainder on both paths. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private bounded_factor_price from QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget
open private radial_centre_sqrt_weight_joint from QG.Scalar.Geometry.Radial.Regularity.RadialWeightTimeContinuity

set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev Slot := RadialEnergySlot 3
private abbrev sqrtW (A : Canonical.BH.Continuation g J) (t : ℝ) {m : ℕ} (i : RadialEnergySlot m) (x : Space3) :=
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)

private theorem weight_apply_norm {H : ℝ} {b : Function3}
    (hb : AEStronglyMeasurable b volume) (hB : ∀ x, ‖b x‖ ≤ H) (V W : PhysicalL2)
    (hW : ⇑W =ᵐ[volume] fun x => b x * V x) : ‖W‖ ≤ H * ‖V‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hW, toReal_eLpNorm, Lp.norm_def, toReal_eLpNorm]
  exact (bounded_factor_price hb hB (Lp.memLp V)).2

/-- With the no-loss linear commutator bound, a physical
square-summable Taylor force supplies the full weighted energy rows.
The same uniform bounds apply to the nonlinear difference and its error. -/
theorem radial_forward_forced_rows_of_weak_time_at_order
    (A : Canonical.BH.Continuation g J) (a T : ℝ) {m : ℕ} (hm : m ≤ 6) {B C : ℝ} (hB : 0 ≤ B):
    ∃ L ≥ (0 : ℝ), ∀ t ≤ T, ∀ (u : ℝ → Amp) (source : ℝ → ℝ)
      (force : ℝ → RadialEnergySlot m → PhysicalL2),
      (∀ s ∈ Icc (-t) t, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-t) t, ∀ c q (l : List Axis), l.length ≤ m →
        ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m (u s) ∧
          ⇑R =ᵐ[volume] spatialDerivative
            (radialPhysicalField (radialSignedGenerator A (a+s) (u s)) c q) l -
            radialFrozenPhysicalRow A (a+s) (u s) c q l) →
      (∀ s ∈ Icc (-t) t, 0 ≤ source s) →
      (∀ s ∈ Icc (-t) t, (∑ i, ‖force s i‖ ^ 2) ≤ C * source s) →
      (∀ s ∈ Icc (-t) t, ∀ i, RadialForwardWeakSlope
        (fun r => radialRawProfileCLM i (coordinates m (u r)))
        (radialRawProfileCLM i (coordinates m (radialSignedGenerator A (a+s) (u s))) + force s i) s) →
      Nonempty (RadialForwardRowsOn A a t L hm u source) := by
  classical
  let K := Icc (a-T) (a+T)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨b,hb,H,hH,hWeight⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨D,hD,hDot⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A hK
  obtain ⟨E,hE,hLinear⟩ := radial_forward_weighted_linear_remainder_at_order A hK (m := m) hB
  let μ := b * (2 / (2 : ℝ)^m)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let N : ℝ := Fintype.card (RadialEnergySlot m)
  let L₁ := 2 * (N * (E + 2 * D)^2 / μ)
  let L₂ := 2 * (Real.sqrt H)^2 * C
  let L := max L₁ L₂
  refine ⟨L, le_trans (by dsimp only [L₁]; positivity) (le_max_left _ _), ?_⟩
  intro t ht u source force hu hLow hSource hForce hPath
  let I := Icc (-t) t
  have hDate (s : ℝ) (hs : s ∈ I) : a+s ∈ K :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let U (s : ℝ) (i : RadialEnergySlot m) := radialRawProfileCLM i (coordinates m (u s))
  let G (s : ℝ) (i : RadialEnergySlot m) := radialRawProfileCLM i (coordinates m (radialSignedGenerator A (a+s) (u s)))
  have hU (s : ℝ) (hs : s ∈ I) (i : RadialEnergySlot m) :
      ⇑(U s i) =ᵐ[volume] rawRadialProfile (u s) i := radial_raw_profile_clm_ae (hu s hs) i
  choose M hM hSlope using fun i : RadialEnergySlot m => radial_weighted_L2_path_weakSlope A a i.1.2 i.2
  let W (s : ℝ) (i : RadialEnergySlot m) := M i s (U s i)
  choose V hV hRep using fun s (hs : s ∈ I) i =>
    hSlope i s (fun r => U r i) (G s i + force s i) (hPath s hs i)
  let rate (s : ℝ) (i : RadialEnergySlot m) := if hs : s ∈ I then V s hs i else 0
  have hW (s : ℝ) (hs : s ∈ I) (i : RadialEnergySlot m) :
      ⇑(W s i) =ᵐ[volume] radialForwardProfile A (a+s) (u s) i := by
    filter_upwards [hM i s (U s i),hU s hs i] with x hx hu
    rw [show W s i x = _ from hx,hu]
    rfl
  have hWV (s : ℝ) (hs : s ∈ I) (i : RadialEnergySlot m) :=
    show RadialForwardWeakSlope (fun r => W r i) (rate s i) s by
      rw [show rate s i = V s hs i from dite_eq_left hs]
      exact hV s hs i
  have hSpatial (s : ℝ) (hs : s ∈ I) := hLinear (a+s) (hDate s hs) (u s) (hu s hs) (hLow s hs)
    (fun i => M i s) (fun i f => hM i s f)
  choose Q hQB hQ using fun s (hs : s ∈ I) => (hSpatial s hs).2
  let hRate (s : ℝ) (i : RadialEnergySlot m) (x : Space3) :=
    deriv (fun t => sqrtW A t i x) (a+s)
  have hTime (s : ℝ) (hs : s ∈ I) (i : RadialEnergySlot m) :
      MemLp (fun x => hRate s i x * U s i x) 2 volume ∧
      lpNorm (fun x => hRate s i x * U s i x) 2 volume ≤ D * lpNorm (U s i : Function3) 2 volume :=
    bounded_factor_price (hDot (a+s) (hDate s hs) i.1.2 i.2).1
      (hDot (a+s) (hDate s hs) i.1.2 i.2).2 (Lp.memLp _)
  let timePart (s : ℝ) (hs : s ∈ I) (i : RadialEnergySlot m) := (hTime s hs i).1.toLp _
  let Z (s : ℝ) (i : RadialEnergySlot m) :=
    if hs : s ∈ I then Q s hs i + timePart s hs i + M i s (force s i) else 0
  refine ⟨⟨W,rate,Z,fun s hs i => ⟨hWV s hs i,hW s hs i⟩,
    fun s hs i => (hSpatial s hs).1 i, ?_, ?_⟩⟩
  · intro s hs i
    rw [show Z s i = Q s hs i + timePart s hs i + M i s (force s i) from dite_eq_left hs]
    rw [show rate s i = V s hs i from dite_eq_left hs]
    filter_upwards [hRep s hs i,
      Lp.coeFn_add (G s i) (force s i), (hTime s hs i).1.coeFn_toLp,
      hM i s (G s i), hM i s (force s i), hQ s hs i,
      Lp.coeFn_add (Q s hs i) (timePart s hs i),
      Lp.coeFn_add (Q s hs i + timePart s hs i) (M i s (force s i))]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simp only [Pi.add_apply] at h₂ h₇ h₈
    have he : M i s (G s i) x =
        Q s hs i x + ∑ k, ∑ j, radialForwardPrincipal A (a+s) hm k x i j *
          partialD (radialForwardProfile A (a+s) (u s) j) k x := h₆
    rw [h₁,h₂,h₈,h₇,h₅,mul_add,← h₄,he]
    change _ + hRate s i x * U s i x = _
    rw [show timePart s hs i x = _ from h₃]
    ring
  · intro s hs
    let S := ∑ i, ‖W s i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBudget : xNorm m (u s)^2 ≤ S / μ :=
      (le_div_iff₀ hμ).mpr (by
        simpa only [μ,S,mul_comm] using (radial_forward_symmetrized_norm_comparison A (a+s) m
          (hu s hs) hb.le (hWeight (a+s) (hDate s hs)) (W s) (fun i => hW s hs i)).1)
    have hUbound (i : RadialEnergySlot m) : ‖U s i‖ ≤ 2 * xNorm m (u s) :=
      ((radialRawProfileCLM i).le_opNorm _).trans
        (mul_le_mul (radial_raw_profile_clm_norm i) (coordinates_norm_le_xNorm (hu s hs m))
          (norm_nonneg _) (by norm_num))
    have hTbound (i : RadialEnergySlot m) : ‖timePart s hs i‖ ≤ D * (2 * xNorm m (u s)) := by
      rw [Lp.norm_toLp, toReal_eLpNorm]
      exact (hTime s hs i).2.trans (mul_le_mul_of_nonneg_left (by
        rw [← toReal_eLpNorm, ← Lp.norm_def]; exact hUbound i) hD)
    have hQT (i : RadialEnergySlot m) : ‖Q s hs i + timePart s hs i‖ ≤ (E + 2 * D) * xNorm m (u s) := by
      refine (norm_add_le _ _).trans ((add_le_add (hQB s hs i) (hTbound i)).trans_eq ?_)
      ring
    have hF (i : RadialEnergySlot m) : ‖M i s (force s i)‖ ≤ Real.sqrt H * ‖force s i‖ := by
      have hMeas : AEStronglyMeasurable (sqrtW A (a+s) i) volume :=
        ((radial_centre_sqrt_weight_joint A i.1.2 i.2 1).continuous.comp
          (continuous_const.prodMk continuous_id : Continuous (fun x : Space3 => (a+s,x)))).aestronglyMeasurable
      apply weight_apply_norm hMeas _ _ _ (hM i s _)
      intro x
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hWeight (a+s) (hDate s hs) x i.1.2 i.2).2
    calc
      (∑ i, ‖Z s i‖ ^ 2) ≤ ∑ i, 2 * (((E + 2 * D) * xNorm m (u s))^2 +
          (Real.sqrt H * ‖force s i‖)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show Z s i = (Q s hs i + timePart s hs i) + M i s (force s i) from dite_eq_left hs]
        exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le).trans
          (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hQT i) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (hF i) 2)) zero_le_two)
      _ = 2 * (N * (E + 2 * D)^2 * xNorm m (u s)^2 +
          (Real.sqrt H)^2 * ∑ i, ‖force s i‖^2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_pow, N]
        rw [Finset.mul_sum]
        ring
      _ ≤ L₁ * S + L₂ * source s := by
        refine (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hBudget (by positivity))
          (mul_le_mul_of_nonneg_left (hForce s hs) (sq_nonneg _))) zero_le_two).trans_eq ?_
        simp only [L₁,L₂,div_eq_mul_inv]
        ring
      _ ≤ L * S + L * source s := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hSource s hs))

/-- With the order-three no-loss linear commutator bound, a physical
square-summable Taylor force supplies the full weighted energy rows.
The same uniform bounds apply to the nonlinear difference and its error. -/
theorem radial_forward_forced_rows_of_weak_time
    (A : Canonical.BH.Continuation g J) (a T : ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hLow : ∀ t ∈ Icc (a-T) (a+T), ∀ u, SmoothEnergy u →
      ∀ c q (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) :
    ∃ L ≥ (0 : ℝ), ∀ t ≤ T, ∀ (u : ℝ → Amp) (source : ℝ → ℝ)
      (force : ℝ → Slot → PhysicalL2),
      (∀ s ∈ Icc (-t) t, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-t) t, 0 ≤ source s) →
      (∀ s ∈ Icc (-t) t, (∑ i, ‖force s i‖ ^ 2) ≤ C * source s) →
      (∀ s ∈ Icc (-t) t, ∀ i, RadialForwardWeakSlope
        (fun r => radialRawProfileCLM i (coordinates 3 (u r)))
        (radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A (a+s) (u s))) + force s i) s) →
      Nonempty (RadialForwardRowsOn A a t L (by decide : 3 ≤ 6) u source) := by
  obtain ⟨L,hL,hRows⟩ := radial_forward_forced_rows_of_weak_time_at_order A a T
    (by decide : 3 ≤ 6) (C := C) hB
  refine ⟨L,hL,fun t ht u source force hu hSource hForce hPath => ?_⟩
  refine hRows t ht u source force hu (fun s hs => hLow (a+s) ?_ (u s) (hu s hs)) hSource hForce hPath
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

end QG.Scalar.Geometry.Dirichlet
