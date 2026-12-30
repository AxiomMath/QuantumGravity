import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedRows
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedRemoval
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkFixedBound

/-! Physical absolute integrability and the square-root count estimate for a marked slot. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_mixedFibreDensity from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing
open private lift_prefactor_le from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkFixedBound
open private card_embeddings from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkWaveWeight

private theorem phaseTwo_mass_ne_top : phaseTwo univ ≠ ⊤ := by
  let : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact measure_ne_top _ _

private theorem occupationPair_mass_le (Q : Four) :
    occupationFibreMeasure 0 Q univ ≤ phaseTwo univ := by
  by_cases hQ : Q ∈ futureCone
  · have hp : Measurable (boostedRestPair Q) :=
      (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
    rw [occupationFibreMeasure, ite_eq_left hQ, Measure.map_apply hp MeasurableSet.univ, preimage_univ]
  · simp [occupationFibreMeasure, hQ]

private theorem enorm_sqrt_cast_eq {r : ℝ} (hr : 0 ≤ r) :
    ‖(Real.sqrt r : ℂ)‖ₑ = ENNReal.ofReal r ^ (1/2 : ℝ) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hr (by norm_num)]

private theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem multiply_marked_budget {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f)
    {d B : ℝ≥0∞} (H : d * (∫⁻ q, w q * f q ∂μ) ≤ B) (C : ℝ≥0∞) :
    d * (∫⁻ q, (C * w q) * f q ∂μ) ≤ C * B := by
  simp only [mul_assoc C]
  have hg : Measurable (fun q => w q * f q) := hw.mul hf
  rw [lintegral_const_mul _ hg, mul_left_comm d]
  exact mul_le_mul_of_nonneg_left H (by positivity)

private theorem wick_marked_bound (n : ℕ) :
    Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
      (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ)) ≤
      Real.sqrt (Fintype.card (Fin 2 ↪ Fin (2+(0+n))) : ℝ) *
      Real.sqrt (Fintype.card (Fin 3 ↪ Fin (2+(1+n))) : ℝ) := by
  rw [Nat.zero_add, show 2+(1+n) = 3+n by omega, card_embeddings 2 n, card_embeddings 3 n]
  exact lift_prefactor_le n

set_option maxHeartbeats 1000000 in
/-- A normalized marked slot with its actual squared two-to-three row
has integrable entries at arbitrary spectator occupation. The exact Wick
factor retains only the square root of the spectator count. -/
theorem fixedTotalMarkedSlot_entry_bound (M : BlockLaw) (i : Spins 2) (j : Spins 3)
    (σ : Equiv.Perm (Fin 3)) (K : Shell 2 × Shell 3 → ℂ) (hK : Measurable K)
    (hM : Measurable (fun z : Shell 2 × Shell 3 => M 2 3 z.1 z.2 i j))
    (heq : ∀ (p : Shell 2) (q : Shell 3), total p ∈ futureCone → total p = total q →
      M 2 3 p q i j = K (p,q) * ((Real.sqrt (hardEnergyProduct p 0 1) : ℂ) *
        (Real.sqrt (hardEnergyProduct q (σ 0) (σ 1)) : ℂ)))
    {D : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hrow : FixedTotalMarkedSquareRow K D C)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) :
    let f := fixedTotalEntry M 0 1 n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) i j
    let μ := fixedTotalSpectatorMeasure 0 1 n P
    Integrable f μ ∧
      (Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))) *
          ‖∫ z, f z ∂μ‖ ≤
        Real.sqrt (C.toReal * (phaseTwo univ).toReal) * P.1 ^ 2 *
          Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖ := by
  intro f μ
  let U := fixedTotalOccupationSumWave u
  let V := fixedTotalOccupationSumWave v
  let A (p : Shell 2) := ENNReal.ofReal (hardEnergyProduct p 0 1)
  let B (q : Shell 3) := ENNReal.ofReal (hardEnergyProduct q (σ 0) (σ 1))
  let L (z : Shell 2 × Shell 3) := ‖K z‖ₑ ^ 2 * A z.1
  let R (z : Shell 2 × Shell 3) := B z.2
  let Z := phaseTwo univ
  have hA : Measurable A := (measurable_hardEnergyProduct 0 1).ennreal_ofReal
  have hB : Measurable B := (measurable_hardEnergyProduct (σ 0) (σ 1)).ennreal_ofReal
  have hL : Measurable L := (hK.enorm.pow_const 2).mul (hA.comp measurable_fst)
  have hR : Measurable R := hB.comp measurable_snd
  have hfactor : ∀ᵐ z ∂μ,
      let p := spectatorActiveShell 0 n z.1
      let q := spectatorActiveShell 1 n z.2
      ‖M 2 3 p q i j‖ₑ ≤ L (p,q) ^ (1/2 : ℝ) * R (p,q) ^ (1/2 : ℝ) := by
    have htim := (fixedTotalSpectatorMeasure_fst_quasi 0 1 n P).ae
      (ae_occupationFibre_activePair_future (0+n) P)
    filter_upwards [htim, ae_fixedTotalSpectatorMeasure_active_total 0 1 n P] with z hzt hz
    let p := spectatorActiveShell 0 n z.1
    let q := spectatorActiveShell 1 n z.2
    have hp : total p ∈ futureCone := by
      simpa only [p, spectatorActiveShell_quartic_eq] using hzt
    change ‖M 2 3 p q i j‖ₑ ≤ (‖K (p,q)‖ₑ ^ 2 * A p) ^ (1/2 : ℝ) * B q ^ (1/2 : ℝ)
    rw [heq p q hp hz, enorm_mul, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      sq_rpow_half, enorm_sqrt_cast_eq (hardEnergyProduct_nonneg p 0 1),
      enorm_sqrt_cast_eq (hardEnergyProduct_nonneg q (σ 0) (σ 1)), mul_assoc]
  have hleft (Q : Four) (hQD : Q.1 ≤ D) : ∀ᵐ p ∂occupationFibreMeasure 0 Q,
      (∫⁻ q, L (p,q) ∂occupationFibreMeasure 1 Q) ≤ C * A p := by
    filter_upwards [hrow Q hQD] with p hp
    have hW : Measurable (fun q : Shell 3 => ‖K (p,q)‖ₑ ^ 2) :=
      (hK.comp (measurable_prodMk_left (x := p))).enorm.pow_const 2
    simp only [L, lintegral_mul_const'' _ hW.aemeasurable]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hright (Q : Four) (_ : Q.1 ≤ D) : ∀ᵐ q ∂occupationFibreMeasure 1 Q,
      (∫⁻ p, R (p,q) ∂occupationFibreMeasure 0 Q) ≤ Z * B q :=
    ae_of_all _ fun q => by
      simp only [R, lintegral_const]
      rw [mul_comm (B q)]
      exact mul_le_mul_of_nonneg_right (occupationPair_mass_le Q) (by positivity)
  let FL := mixedFibreDensity (U (0+n))
  let FR := mixedFibreDensity (V (1+n))
  have hu := measurable_fixedTotalOccupationWave (u (0+n))
  have hv := measurable_fixedTotalOccupationWave (v (1+n))
  let I := ∫⁻ z, ‖f z‖ₑ ∂μ
  let IL := ∫⁻ q, C * A (spectatorActiveShell 0 n q) * FL q ∂occupationFibreMeasure (0+n) P
  let IR := ∫⁻ q, Z * B (spectatorActiveShell 1 n q) * FR q ∂occupationFibreMeasure (1+n) P
  have hI : I ≤ IL ^ (1/2 : ℝ) * IR ^ (1/2 : ℝ) :=
    fixedTotalOccupationEntry_weighted_bound M 0 1 n hPD U V i j hL hR hfactor
      (measurable_const.mul hA) (measurable_const.mul hB) hleft hright hu hv
  let dL := Fintype.card (Fin 2 ↪ Fin (2+(0+n)))
  let dR := Fintype.card (Fin 3 ↪ Fin (2+(1+n)))
  let BL := C * (ENNReal.ofReal (P.1 ^ 2) * ENNReal.ofReal (‖u (0+n)‖ ^ 2))
  let BR := Z * (ENNReal.ofReal (((n+1 : ℕ) : ℝ) * P.1 ^ 2) * ENNReal.ofReal (‖v (1+n)‖ ^ 2))
  have hbL : (dL : ℝ≥0∞) * IL ≤ BL :=
    multiply_marked_budget (hA.comp (measurable_spectatorActiveShell 0 n))
      (measurable_mixedFibreDensity hu) (fixedTotalMarkedIncoming_budget n hP u) C
  have hbR : (dR : ℝ≥0∞) * IR ≤ BR :=
    multiply_marked_budget (hB.comp (measurable_spectatorActiveShell 1 n))
      (measurable_mixedFibreDensity hv) (fixedTotalMarkedOutgoing_budget n hP v σ) Z
  let J := (dL : ℝ≥0∞) ^ (1/2 : ℝ) * (dR : ℝ≥0∞) ^ (1/2 : ℝ)
  have hJI : J * I ≤ BL ^ (1/2 : ℝ) * BR ^ (1/2 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans ?_
    calc
      J * (IL ^ (1/2 : ℝ) * IR ^ (1/2 : ℝ)) =
          ((dL : ℝ≥0∞) * IL) ^ (1/2 : ℝ) * ((dR : ℝ≥0∞) * IR) ^ (1/2 : ℝ) := by
        simp only [J, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ))]
        ac_rfl
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hbL (by norm_num))
        (ENNReal.rpow_le_rpow hbR (by norm_num))
  have hZ : Z ≠ ⊤ := phaseTwo_mass_ne_top
  have hBL : BL ≠ ⊤ := ENNReal.mul_ne_top hC (by finiteness)
  have hBR : BR ≠ ⊤ := ENNReal.mul_ne_top hZ (by finiteness)
  have hT : (BL ^ (1/2 : ℝ) * BR ^ (1/2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBL)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBR)
  have hdL : 1 ≤ dL := Fintype.card_pos_iff.mpr ⟨Fin.castAddEmb (0+n)⟩
  have hdR : 1 ≤ dR := Fintype.card_pos_iff.mpr ⟨by
    rw [show 2+(1+n) = 3+n by omega]
    exact Fin.castAddEmb n⟩
  have hJ : 1 ≤ J := by
    let f (x : ℝ≥0∞) := x ^ (1/2 : ℝ)
    have h1 (d : ℕ) (hd : 1 ≤ d) : 1 ≤ f d := by
      simpa only [f, ENNReal.one_rpow] using
        ENNReal.rpow_le_rpow (show (1 : ℝ≥0∞) ≤ d by exact_mod_cast hd) (by norm_num : 0 ≤ (1/2 : ℝ))
    exact (by simpa only [one_mul] using mul_le_mul' (h1 dL hdL) (h1 dR hdR))
  have hIle : I ≤ J * I := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (by positivity)
  have hIf : I ≠ ⊤ := ((hIle.trans hJI).trans_lt hT.lt_top).ne
  have hpq := ((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell 1 n).comp measurable_snd)
  have hf : Measurable f := by
    unfold f fixedTotalEntry
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((Complex.continuous_conj.measurable.comp ((hv _).comp measurable_snd)).mul
      (hM.comp hpq)).mul ((hu _).comp measurable_fst)
  refine ⟨⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hIf.lt_top⟩, ?_⟩
  have hboch : ‖∫ z, f z ∂μ‖ ≤ I.toReal := by
    have hh := ENNReal.toReal_mono hIf (enorm_integral_le_lintegral_enorm (μ := μ) f)
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hh
  have hcalc := ENNReal.toReal_mono hT hJI
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hcalc
  have hlead := wick_marked_bound n
  have hKreal :
      Real.sqrt BL.toReal * Real.sqrt BR.toReal =
        Real.sqrt (C.toReal * Z.toReal) * P.1 ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖ := by
    have hP₀ : 0 ≤ P.1 := (norm_nonneg _).trans hP.le
    simp only [BL, BR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (show 0 ≤ (((n+1 : ℕ) : ℝ) * P.1 ^ 2) by positivity)]
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) * P.1 ^ 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ)),
      Real.sqrt_mul ENNReal.toReal_nonneg]
    simp only [Real.sqrt_sq hP₀, Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [hKreal] at hcalc
  dsimp only [J] at hcalc
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ENNReal.toReal_natCast] at hcalc
  exact (mul_le_mul hlead hboch (norm_nonneg _) (by positivity)).trans hcalc

end QG.Scalar.Scattering
