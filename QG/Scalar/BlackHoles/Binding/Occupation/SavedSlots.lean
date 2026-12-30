import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedNorms
import QG.Canonical.BlackHoles.Counts
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The same seven-slot register controls every occupied superposition if
its column errors tend rapidly to zero at the three prescribed dates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH hiding HighClock LineFibre analysed blockVector
open QG.Canonical.BH (HighClock LineFibre analysed blockVector)
open QG.Canonical.MovingProduct
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
variable {F : Barrier} {w : Field x} {B : QG.Canonical.BH.System w f J F}

private abbrev letterBasis := EuclideanSpace.basisFun (Fin 3) ℂ

/-- Form the time-line coefficient of the actual superposition by summing
the three supplied line fibres. The identity uses Lebesgue measure and
the original tensor split of the same clock block. -/
theorem occupied_lineFibre (clock : HighClock x f J) (j : ℕ)
    (U : Iso Letters x.H) (v : Letters.E) (y : Fin 3 → ℝ → x.H.E)
    (hy : ∀ k, LineFibre clock j (blockVector clock j (U (ket k))) (y k)) :
    LineFibre clock j (blockVector clock j (U v))
      (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) := by
  constructor
  · exact memLp_finsetSum _ fun k _ => (hy k).1.const_smul ⟪letterBasis k, v⟫_ℂ
  · intro u a
    let coeff := fun k => ⟪letterBasis k, v⟫_ℂ
    have hp : MemLp (fun t => conj (clock.line.Y a t)) 2 volume := by
      simpa only [RCLike.inner_apply, one_mul] using
        ((clock.line.inner a a).1.inner_const (𝕜 := ℂ) (1 : ℂ))
    have hprod (k : Fin 3) : Integrable (fun t => conj (clock.line.Y a t) * ⟪u, y k t⟫_ℂ) :=
      hp.integrable_mul ((hy k).1.const_inner u)
    calc
      _ = ∑ k, coeff k * ⟪(clock.join j).pair u a, blockVector clock j (U (ket k))⟫_ℂ := by
        conv_lhs => rw [← letterBasis.sum_repr' v]
        simp only [blockVector, map_sum, map_smul, inner_sum, inner_smul_right, coeff]
        rfl
      _ = ∑ k, coeff k • ∫ t, conj (clock.line.Y a t) * ⟪u, y k t⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [(hy k).2]
        rfl
      _ = ∫ t, ∑ k, coeff k • (conj (clock.line.Y a t) * ⟪u, y k t⟫_ℂ) := by
        rw [integral_finsetSum]
        · simp only [integral_smul]
        · intro k _
          convert (hprod k).smul (coeff k) using 1
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        simp only [inner_sum, inner_smul_right, Finset.mul_sum, smul_eq_mul, coeff]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- Two representatives of the same clock line agree in Lebesgue measure.
Completeness of the scalar time line tests the scalar coefficient against
itself. Strong measurability provides the separable essential range needed
for the vector conclusion. -/
theorem lineFibre_unique (clock : HighClock x f J) (j : ℕ) {v : (clock.H j).E}
    {y z : ℝ → x.H.E} (hy : LineFibre clock j v y) (hz : LineFibre clock j v z) :
    y =ᵐ[volume] z := by
  let D : ℝ → x.H.E := y-z
  have hD : MemLp D 2 volume := hy.1.sub hz.1
  obtain ⟨T, hT, ht⟩ := hD.aestronglyMeasurable.isSeparable_ae_range
  have hnorm (u : x.H.E) : (fun t => ⟪u,D t⟫_ℂ) =ᵐ[volume] 0 := by
    let g : ℝ → ℂ := fun t => ⟪u,D t⟫_ℂ
    have hg : MemLp g 2 volume := hD.const_inner u
    obtain ⟨a, ha⟩ := clock.line.complete g hg
    have hA : MemLp (fun t => conj (clock.line.Y a t)) 2 volume := by
      simpa only [RCLike.inner_apply, one_mul] using
        ((clock.line.inner a a).1.inner_const (𝕜 := ℂ) (1 : ℂ))
    have hzero : (∫ t, conj (clock.line.Y a t) * g t) = 0 := by
      have hfun : (fun t => conj (clock.line.Y a t) * g t) =
          (fun t => conj (clock.line.Y a t) * ⟪u, y t⟫_ℂ) -
          (fun t => conj (clock.line.Y a t) * ⟪u, z t⟫_ℂ) := by
        funext t
        simp only [g, D, Pi.sub_apply, inner_sub_right, mul_sub]
      have hyIn : Integrable (fun t => conj (clock.line.Y a t) * ⟪u, y t⟫_ℂ) :=
        hA.integrable_mul (hy.1.const_inner u)
      have hzIn : Integrable (fun t => conj (clock.line.Y a t) * ⟪u, z t⟫_ℂ) :=
        hA.integrable_mul (hz.1.const_inner u)
      rw [hfun]
      change (∫ t, conj (clock.line.Y a t) * ⟪u, y t⟫_ℂ -
        conj (clock.line.Y a t) * ⟪u, z t⟫_ℂ) = 0
      rw [integral_sub hyIn hzIn, ← hy.2, ← hz.2, sub_self]
    have hquad : (∫ t, ((‖g t‖ ^ 2 : ℝ) : ℂ)) = 0 := calc
      _ = ∫ t, conj (clock.line.Y a t) * g t := by
        apply integral_congr_ae
        filter_upwards [ha] with t h
        rw [h, Complex.conj_mul', ← Complex.ofReal_pow]
      _ = 0 := hzero
    have hreal : (∫ t, ‖g t‖ ^ 2) = 0 := by
      apply Complex.ofReal_eq_zero.mp
      exact (integral_ofReal (𝕜 := ℂ) (f := fun t => ‖g t‖ ^ 2)).symm.trans hquad
    have heq := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖g t‖)
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)).mp hreal
    filter_upwards [heq] with t h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa only [Pi.zero_apply] using h))
  have hzero : D =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_dual_of_isSeparable ℂ hT (fun L => by
      obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ x.H.E).surjective L
      exact hnorm u) ht
  filter_upwards [hzero] with t h
  exact sub_eq_zero.mp h

def slotTerm (clock : HighClock x f J) (Z : ℝ → Spectrum x.H) (j : ℕ)
    (Q : Op x.H) (b z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :=
  (1-Q) (analysed clock Z j b z y u)

/-- Pointwise the joint vacancy defect has squared norm at most the sum of
squared letter defects on the whole occupied unit ball. -/
theorem slotTerm_sum_le (clock : HighClock x f J) (Z : ℝ → Spectrum x.H)
    (j : ℕ) (Q : Op x.H) (b z : ℝ) (y : Fin 3 → ℝ → x.H.E)
    (v : Letters.E) (hv : ‖v‖ ≤ 1) (u : ℝ) :
    ‖slotTerm clock Z j Q b z (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) u‖ ^ 2 ≤
      ∑ k, ‖slotTerm clock Z j Q b z (y k) u‖ ^ 2 := by
  let D := letterBasis.toBasis.constr ℂ (fun k => slotTerm clock Z j Q b z (y k) u)
  have hcol (k : Fin 3) : D (letterBasis k) = slotTerm clock Z j Q b z (y k) u :=
    letterBasis.toBasis.constr_basis ℂ _ k
  have hdef : slotTerm clock Z j Q b z
      (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) u = D v := by
    conv_rhs => rw [← letterBasis.sum_repr' v]
    rw [map_sum]
    simp only [map_smul, hcol]
    unfold slotTerm analysed
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm (Real.sqrt _)]
  rw [hdef]
  calc
    _ ≤ ‖v‖ ^ 2 * ∑ k, ‖D (letterBasis k)‖ ^ 2 :=
      squared_defect_le_columns letterBasis D v
    _ ≤ _ := by
      simp only [hcol]
      exact mul_le_of_le_one_left (by positivity) (by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2)

/-- The sum of the three column vacancy losses controls the complete
label-summed vacancy reading for the superposition, in the same dyad. -/
theorem slotMissed_sum_le (clock : HighClock x f J) (Z : ℝ → Spectrum x.H)
    (j : ℕ) (Q : Op x.H) (y : Fin 3 → ℝ → x.H.E)
    (v : Letters.E) (hv : ‖v‖ ≤ 1)
    (hy : ∀ k b z, AEMeasurable
      (fun u => ENNReal.ofReal (‖slotTerm clock Z j Q b z (y k) u‖^2)) volume) :
    slotMissed clock Z j Q (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) ≤
      ∑ k, slotMissed clock Z j Q (y k) := by
  classical
  unfold slotMissed
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.tsum_le_tsum
  intro p
  dsimp only
  split_ifs
  · let b := (p.1 : ℝ) * weight clock.s j
    let z := (p.2 : ℝ) * clock.s.ζ j
    let μ := volume.restrict {u | 3 * Δ clock.s j < clockSpeed clock.s j * u}
    let g (k : Fin 3) (u : ℝ) := ENNReal.ofReal (‖slotTerm clock Z j Q b z (y k) u‖^2)
    change (∫⁻ u, ENNReal.ofReal (‖slotTerm clock Z j Q b z
      (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) u‖^2) ∂μ) ≤ ∑ k, ∫⁻ u, g k u ∂μ
    rw [← lintegral_finsetSum' (f := g) Finset.univ
      (fun k _ => (hy k b z).mono_measure Measure.restrict_le_self)]
    apply lintegral_mono
    intro u
    change _ ≤ ∑ k : Fin 3, ENNReal.ofReal (‖slotTerm clock Z j Q b z (y k) u‖^2)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg
      ‖slotTerm clock Z j Q b z (y k) u‖)]
    exact ENNReal.ofReal_le_ofReal (slotTerm_sum_le clock Z j Q _ _ y v hv u)
  · simp

/-- A single register with rapid saved-slot estimates on its three actual
letter columns satisfies the whole canonical saved assertion. The
coefficient measure and the set of dates are unchanged. -/
theorem saved_of_column_bounds (A : QG.Canonical.BH.Occupation B) (r₀ : Body.Reserve B.H)
    (S : Body.RegisterMap x r₀)
    (hColumn : ∀ q > (0 : ℝ), ∀ᶠ R in atTop, ∀ h : R ≥ A.first, ∀ i,
      ∀ t ∈ ({QG.Canonical.BH.startTime B R, Body.mark false*R^3,
        Body.mark true*R^3} : Set ℝ), ∀ j, active R j →
      ∀ k : Fin 3, ∃ y : ℝ → x.H.E,
        LineFibre B.clock j (blockVector B.clock j ((A.cols i R h).atTime t (ket k))) y ∧
        slotMissed B.clock B.Y.Z j (S.Q j) y ≤ ENNReal.ofReal (R^(-q)) ∧
        ∀ b z, AEMeasurable (fun u => ENNReal.ofReal
          (‖slotTerm B.clock B.Y.Z j (S.Q j) b z y u‖^2)) volume) :
    QG.Canonical.BH.Body.saved A r₀ := by
  classical
  refine ⟨S, ?_⟩
  intro q hq
  filter_upwards [eventually_ge_atTop (3 : ℝ), hColumn (q+1) (by linarith)] with R hR hD
  intro h i v hv t ht j hj
  choose y hy hLoss hMeasure using hD h i t ht j hj
  refine ⟨fun u => ∑ k, ⟪letterBasis k,v⟫_ℂ • y k u,
    occupied_lineFibre B.clock j ((A.cols i R h).atTime t) v y hy, ?_⟩
  have hnonneg : 0 ≤ R := by linarith
  have hp : 0 < R := by linarith
  calc
    _ ≤ ∑ k, slotMissed B.clock B.Y.Z j (S.Q j) (y k) :=
      slotMissed_sum_le B.clock B.Y.Z j (S.Q j) y v hv hMeasure
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (R^(-(q+1))) := Finset.sum_le_sum fun k _ => hLoss k
    _ = ENNReal.ofReal (3 * R^(-(q+1))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_nsmul]
      congr 1
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show -(q+1) = -q - 1 by ring, Real.rpow_sub hp, Real.rpow_one]
      calc
        3 * (R ^ (-q) / R) = (3/R) * (R^(-q)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hnonneg _) ((div_le_one hp).mpr hR)

end QG.Scalar.Binding
