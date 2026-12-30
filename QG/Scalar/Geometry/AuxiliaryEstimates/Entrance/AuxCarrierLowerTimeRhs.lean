import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-! Ninth-order control of the exact spatial right side of the compressed
carrier equations. The shifted derivative consumes the tenth word slot. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cylinderRescaledCutJet_shifted_split {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (n : ℕ) (i : Axis) (I : Fin 9 → Option Index) (w : CylinderL2) :
    cylinderRescaledCutJet ε I n (cylinderCutDerivative Q n i w) =
      ((ε⁻¹ : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w +
        ((Q * kr i 2 : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w := by
  let X := cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w
  let Y := cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w
  let D := cylinderCutDerivative Q n i w
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε I n D, cylinderCutDerivative_ae Q n i w,
    cylinderRescaledCutJet_ae ε (Fin.snoc I (some i.succ)) n w,
    cylinderRescaledCutJet_ae ε (Fin.snoc I (some 0)) n w,
    Lp.coeFn_add (((ε⁻¹ : ℝ) : ℂ) • X) (((Q * kr i 2 : ℝ) : ℂ) • Y),
    Lp.coeFn_smul (((ε⁻¹ : ℝ) : ℂ)) X, Lp.coeFn_smul (((Q * kr i 2 : ℝ) : ℂ)) Y]
    with p hJ hD hX hY hAdd hSX hSY
  change _ = ((((ε⁻¹ : ℝ) : ℂ) • X + ((Q * kr i 2 : ℝ) : ℂ) • Y : CylinderL2) p)
  rw [hJ,hAdd,Pi.add_apply,hSX,hSY,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ = _ * X p + _ * Y p
  change X p = _ at hX
  change Y p = _ at hY
  rw [hX,hY]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem hp,cylinderEnvelopeDifferentiated,
      Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    change D p = _ at hD
    rw [hD,Set.indicator_of_mem hp]
    have hm : auxModeMultiplier Q i p.1 p.2 =
        ((ε⁻¹ : ℝ) : ℂ) * cylinderEnvelopeEnergySymbol ε (some i.succ) p +
          ((Q * kr i 2 : ℝ) : ℂ) * cylinderEnvelopeEnergySymbol ε (some 0) p := by
      simp only [cylinderEnvelopeEnergySymbol,Option.elim_some,Fin.cases_succ,Fin.cases_zero]
      rw [← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hε.ne',Complex.ofReal_one,one_mul]
      simp only [cylinderEnvelopeSymbol,Fin.cases_zero,Fin.cases_succ,auxModeMultiplier,
        zero_mul, add_zero,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
      ring
    rw [hm]
    ring
  · simp only [Set.indicator_of_notMem hp,mul_zero,add_zero]

private theorem enorm_cylinderRescaledCutJet_le_weight (ε : ℝ) (n r : ℕ)
    (I : Fin (2*r) → Option Index) (w : CylinderL2) :
    ‖cylinderRescaledCutJet ε I n w‖ₑ ≤
      eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ)))
        2 phaseFrequencyMeasure := by
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,← sum_enorm_sq_cylinderRescaledCutJet]
  exact Finset.single_le_sum
    (f := fun W : Fin (2*r) → Option Index => ‖cylinderRescaledCutJet ε W n w‖ₑ^2)
    (fun _ _ => zero_le) (Finset.mem_univ I)

/-- The shifted spatial derivative in any ninth-order word costs
`ε⁻¹ + |Q|` times the tenth-order norm, uniformly in the cutoff. -/
theorem norm_cylinderRescaledCutJet_nine_shifted_le {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (n : ℕ) (i : Axis) (I : Fin 9 → Option Index) (w : CylinderL2) {E : ℝ}
    (hE : 0 ≤ E)
    (hw : eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) :
    ‖cylinderRescaledCutJet ε I n (cylinderCutDerivative Q n i w)‖ ≤ (ε⁻¹ + |Q|) * E := by
  have hWord (a : Index) : ‖cylinderRescaledCutJet ε (Fin.snoc I (some a)) n w‖ ≤ E := by
    rw [← ENNReal.ofReal_le_ofReal_iff hE, ofReal_norm]
    exact (enorm_cylinderRescaledCutJet_le_weight ε n 5 _ w).trans hw
  rw [cylinderRescaledCutJet_shifted_split hε]
  have hQ : ‖((Q * kr i 2 : ℝ) : ℂ)‖ ≤ |Q| := by
    by_cases hi : i = 2 <;> simp [kr,hi]
  calc
    _ ≤ ‖((ε⁻¹ : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some i.succ)) n w‖ +
        ‖((Q * kr i 2 : ℝ) : ℂ) • cylinderRescaledCutJet ε (Fin.snoc I (some 0)) n w‖ :=
      norm_add_le _ _
    _ ≤ ε⁻¹ * E + |Q| * E := by
      rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hWord i.succ) (inv_nonneg.mpr hε.le))
        (mul_le_mul hQ (hWord 0) (norm_nonneg _) (abs_nonneg _))
    _ = _ := (add_mul _ _ _).symm

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-- Ninth-order bound on the spatial and quadratic right side of the
undivided system. Only the shifted derivative of the projected rate
uses a tenth word slot. The sum has the exact block indices. -/
theorem exists_norm_cylinderRescaledCutJet_undividedRhs_nine_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (Q : ℝ) (n : ℕ)
      (A : Axis → Index → Index → CylinderL1) (A₀ : Axis → Index → Index → ℝ)
      (w : Index → CylinderL2) (F : CylinderL2) {E H F₉ : ℝ},
      0 ≤ E → 0 ≤ H → 0 ≤ F₉ →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (w k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
      (∀ i b k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => A i b k (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal H) →
      (∀ i b k, ∀ {d : ℕ}, d ≤ 9 → ∀ (W : Fin d → Index) S,
        modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε W S (fun l ξ => A i b k (l,ξ))) < ∞) →
      (∀ I : Fin 9 → Option Index, ‖cylinderRescaledCutJet ε I n F‖ ≤ F₉) →
      ∀ (I : Fin 9 → Option Index) (b : Index),
        let J := cylinderRescaledCutJet ε I n
        let D := (ε⁻¹ + |Q|) * E
        ‖J ((∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (A i b k)
            (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
          (∑ i : Axis, ∑ k : Index, (A₀ i b k : ℂ) • cylinderCutDerivative Q n i (w k)) +
          (if b = 0 then F else 0))‖ ≤
          (∑ i : Axis, ∑ k : Index,
            (‖A i b k‖ + |A₀ i b k| + K * ε ^ (-3/2 : ℝ) * H) * D) + F₉ := by
  obtain ⟨K,hK,hComm⟩ := exists_enorm_cylinderRescaledCutJet_time_commutator_le
  let L : ℝ≥0∞ := 2^9 * K * (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)
  have hL : L < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) (ENNReal.natCast_lt_top _)
  refine ⟨L.toReal,ENNReal.toReal_nonneg,?_⟩
  intro ε hε Q n A A₀ w F E H F₉ hE hH hF hw hA hFin hForce I b J D
  let v (i : Axis) (k : Index) := cylinderCutDerivative Q n i (w k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hV (i : Axis) (T : Fin 9 → Option Index) (k : Index) : ‖cylinderRescaledCutJet ε T n (v i k)‖ ≤ D :=
    norm_cylinderRescaledCutJet_nine_shifted_le hε Q n i T _ hE (hw k)
  have hMax (i : Axis) : cylinderRescaledCutJetMax ε n 9 (v i) ≤ D :=
    Finset.sup'_le _ _ fun p _ => hV i p.2 p.1
  let S := Finset.univ.filter (fun j => (I j).isSome)
  let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
  have hS : S.card ≤ 9 := by simpa using Finset.card_le_univ S
  have hJ : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
  have hP (i : Axis) (k : Index) :
      cylinderCut n (cylinderConvolution (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) =
        cylinderTimePerturbation n (A i b k) (v i k) := by
    change _ = cylinderCut n (cylinderConvolution (A i b k) (cylinderCut n (v i k)))
    rw [cylinderCutDerivative_cut_input,cylinderCut_cutDerivative]
  have hR (i : Axis) (k : Index) :
      ‖J (cylinderTimePerturbation n (A i b k) (v i k)) -
        cylinderTimePerturbation n (A i b k) (J (v i k))‖ ≤ L.toReal * ε ^ (-3/2 : ℝ) * H * D := by
    have hB := hA i b k
    have hZ := (eLpNorm_cylinderRescaledMode_four_le_timeWordMax ε n (v i) k).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hMax i)))
    have h := (hComm hε hS W n (A i b k) (v i k) (hFin i b k hS W)).trans
      (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (mul_le_mul'
        (mul_le_mul' le_rfl hB) hZ))
    have h' : ‖J (cylinderTimePerturbation n (A i b k) (v i k)) -
        cylinderTimePerturbation n (A i b k) (J (v i k))‖ₑ ≤
        L * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal H * ENNReal.ofReal D := by
      rw [hJ]
      refine h.trans_eq ?_
      dsimp only [L]
      ac_rfl
    have hFinite : L * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal H * ENNReal.ofReal D < ∞ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le _),
      ENNReal.toReal_ofReal hH,ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono hFinite.ne h'
  have hPrincipal (i : Axis) (k : Index) :
      ‖J (cylinderTimePerturbation n (A i b k) (v i k))‖ ≤
        (‖A i b k‖ + L.toReal * ε ^ (-3/2 : ℝ) * H) * D := by
    let T := cylinderTimePerturbation n (A i b k)
    have hT : ‖T (J (v i k))‖ ≤ ‖A i b k‖ * D := ((T.le_opNorm _).trans
      (mul_le_mul (cylinderTimePerturbation_norm_le n _) (hV i I k) (norm_nonneg _) (norm_nonneg _)))
    have hEq : J (T (v i k)) = T (J (v i k)) + (J (T (v i k)) - T (J (v i k))) := by abel
    rw [hEq,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hT (hR i k))
  have hFlat (i : Axis) (k : Index) : ‖J ((A₀ i b k : ℂ) • v i k)‖ ≤ |A₀ i b k| * D := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hV i I k) (abs_nonneg _)
  have hSource : ‖J (if b = 0 then F else 0)‖ ≤ F₉ := by
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      exact hForce I
    · rwa [ite_eq_right hb,map_zero,norm_zero]
  simp only [hP,map_add,map_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hSource)
  calc
    _ ≤ (∑ i : Axis, ∑ k : Index, (‖A i b k‖ + L.toReal * ε ^ (-3/2 : ℝ) * H) * D) +
        (∑ i : Axis, ∑ k : Index, |A₀ i b k| * D) := add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hPrincipal i k)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hFlat i k)))
    _ = _ := by
      simp only [← Finset.sum_add_distrib,← add_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end QG.Scalar.Geometry.AuxiliaryPrice
