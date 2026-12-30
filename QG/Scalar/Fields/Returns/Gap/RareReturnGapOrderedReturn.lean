import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedRowBounds

/-! The downward mixed contraction of the second column from a scalar
single. Both shells act on the original ordered Lebesgue waves. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private fibreCoordinates fibreCoordinates_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapAdjoint
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
variable (c : Constants) (cut : ShearCut) (D : RareGapCut)
variable (a b : ℕ) (i j l m : Axis)

local notation "B₀" => rareReturn_gapMixedBlock ν c cut D a i j
local notation "B₁" => rareReturn_gapMixedBlock ν c cut D b l m

/-- Merging the same pair created by the first block preserves the
total incident momentum exactly. The support implication holds for
any measurable incident test and the original spectator measure. -/
theorem rareReturn_ordered_mixedReturn_support (f : Lp ℂ 2 (incidentMeasure ν))
    {P : Space3 × Y → Prop} (hf : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → P x) :
    ∀ᵐ x ∂incidentMeasure ν, (B₁).adjoint (B₀ f) x ≠ 0 → P x := by
  let K := rareReturn_gapMixedCoefficient c cut D b l m
  have hDown : (B₁).adjoint (B₀ f) =ᵐ[incidentMeasure ν] fun x =>
      ∫ k : Space3, conj (K (k,x.1-k)) * B₀ f ((k,x.1-k),x.2) := by
    unfold rareReturn_gapMixedBlock
    exact rareReturn_splitBlock_adjoint_ae ν _ _ _ _
  have h := (fibreCoordinates_preserving ν).quasiMeasurePreserving.ae
    (rareReturn_gapMixedBlock_ae ν c cut D a i j f)
  filter_upwards [hDown, Measure.ae_ae_of_ae_prod h, hf] with x hx hu hp hout
  apply hp
  intro hzero
  apply hout
  have he : (fun k : Space3 => conj (K (k,x.1-k)) * B₀ f ((k,x.1-k),x.2)) =ᵐ[volume] 0 := by
    filter_upwards [hu] with k hk
    change B₀ f ((k,x.1-k),x.2) =
      rareReturn_gapMixedCoefficient c cut D a i j (k,x.1-k) * f (k+(x.1-k),x.2) at hk
    rw [hk, show k+(x.1-k) = x.1 by abel, hzero, mul_zero, mul_zero]
    rfl
  exact hx.trans ((integral_congr_ae he).trans (integral_zero Space3 ℂ))

/-- The mixed return on two dyads gains two inverse powers of the
laboratory scale. The bound is uniform in both shell indices and spin
coordinates, with the widths displayed explicitly. -/
theorem rareReturn_ordered_mixedReturn_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) (i j l m : Axis) {L R : ℝ},
      0 < L → 0 ≤ R → ∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      ‖(rareReturn_gapMixedBlock ν c cut D b l m).adjoint
          (rareReturn_gapMixedBlock ν c cut D a i j f)‖ ≤
        (64*w^2*v * Real.sqrt (C*w^5) * Real.sqrt (C*v^5)) * (R^2/L^2) * ‖f‖ := by
  obtain ⟨C, hC, hrow⟩ := rareReturn_ordered_mixed_on_radius ν cut D c
  refine ⟨C, hC, ?_⟩
  intro a b i j l m L R hL hR f hf w v
  let U := rareReturn_gapMixedBlock ν c cut D a i j
  let T := rareReturn_gapMixedBlock ν c cut D b l m
  have hR' : 0 ≤ R/L := div_nonneg hR hL.le
  have hw : 0 < w := gapWidth_pos D (cutDyad D.first a)
  have hv : 0 < v := gapWidth_pos D (cutDyad D.first b)
  obtain ⟨hUp, hSupport⟩ := (hrow a i j hR').1 f hf
  change ‖U f‖ ≤ Real.sqrt (C*w^5) * (4*w*(R/L)) * ‖f‖ at hUp
  have hR'' : 0 ≤ 4*w*(R/L) := by positivity
  have hDown := ((hrow b l m hR'').2 (U f) (hSupport.mono fun _ h hz => (h hz).1)).1
  change ‖T.adjoint (U f)‖ ≤ Real.sqrt (C*v^5) * (4*v*(4*w*(R/L))) * ‖U f‖ at hDown
  refine hDown.trans ((mul_le_mul_of_nonneg_left hUp (by positivity)).trans_eq ?_)
  rw [← div_pow]
  ring

/-- The active comoving energy weight on the scalar return costs only
the incident radius. With a trivial spectator this is the full
one-particle norm with weight \((1+L\hbar|k|)^p\). -/
theorem rareReturn_ordered_mixedReturn_weighted {L R p : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hp : 0 ≤ p) (f : Lp ℂ 2 (incidentMeasure ν))
    (hf : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) :
    let P := (B₁).adjoint (B₀ f)
    ∃ z : Lp ℂ 2 (incidentMeasure ν),
      z =ᵐ[incidentMeasure ν] (fun x => ((1 + L*c.hbar*‖x.1‖)^p : ℝ) * P x) ∧
      ‖z‖ ≤ (1+c.hbar*R)^p * ‖P‖ := by
  intro P
  let W (x : Space3 × Y) : ℝ := (1 + L*c.hbar*‖x.1‖)^p
  let Z (x : Space3 × Y) : ℂ := (W x : ℂ) * P x
  let M : ℝ := (1+c.hbar*R)^p
  have hM : 0 ≤ M := by dsimp only [M]; positivity [c.quantum]
  have hW : Measurable W := by unfold W; fun_prop
  have hZ : AEStronglyMeasurable Z (incidentMeasure ν) :=
    hW.complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable P)
  have hS := rareReturn_ordered_mixedReturn_support ν c cut D a b i j l m f hf
  have hYr : ∀ᵐ x ∂incidentMeasure ν, ‖Z x‖ ≤ M * ‖P x‖ := by
    filter_upwards [hS] with x hx
    change P x ≠ 0 → ‖x.1‖ ≤ R/L at hx
    by_cases h : P x = 0
    · simp [Z, h]
    have hm : L * ‖x.1‖ ≤ R := by
      simpa only [mul_comm] using (le_div_iff₀ hL).mp (hx h)
    have hE : L*c.hbar*‖x.1‖ ≤ c.hbar*R := by
      calc
        _ = c.hbar * (L * ‖x.1‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm c.quantum.le
    have hW₀ : 0 ≤ W x := by dsimp only [W]; positivity [c.quantum]
    change ‖(W x : ℂ) * P x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW₀]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity [c.quantum]) (add_le_add_right hE 1) hp) (norm_nonneg _)
  have hDom : ∀ᵐ x ∂incidentMeasure ν, ‖Z x‖ ≤ ‖((M : ℂ) • P) x‖ := by
    filter_upwards [hYr, Lp.coeFn_smul (M : ℂ) P] with x hx hcoef
    calc
      ‖Z x‖ ≤ M * ‖P x‖ := hx
      _ = ‖((M : ℂ) • P) x‖ := by
        rw [hcoef, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  have hLp : MemLp Z 2 (incidentMeasure ν) := (Lp.memLp ((M : ℂ) • P)).norm.mono' hZ hDom
  refine ⟨hLp.toLp Z, hLp.coeFn_toLp, ?_⟩
  have hDom' : ∀ᵐ x ∂incidentMeasure ν, ‖hLp.toLp Z x‖ ≤ ‖((M : ℂ) • P) x‖ := by
    filter_upwards [hLp.coeFn_toLp, hDom] with x hx hdom
    rwa [hx]
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] using Lp.norm_le_norm_of_ae_le hDom'

/-- Summing either colour prefix on each side of the scalar return
costs the two prefix cardinalities and the eighth power of a common
shell-width bound. -/
theorem rareReturn_ordered_mixedReturn_sum_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Finset ℕ) (i j l m : Axis) {L R W : ℝ},
      0 < L → 0 ≤ R → 0 ≤ W →
      (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
      ∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) →
      ‖∑ a ∈ A, ∑ b ∈ B, (rareReturn_gapMixedBlock ν c cut D b l m).adjoint
          (rareReturn_gapMixedBlock ν c cut D a i j f)‖ ≤
        (A.card : ℝ) * (B.card : ℝ) * C * W^8 * (R^2/L^2) * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := rareReturn_ordered_mixedReturn_norm ν c cut D
  refine ⟨64*C, by positivity, ?_⟩
  intro A B i j l m L R W hL hR hW hwidth f hf
  let price := (64*C) * W^8 * (R^2/L^2) * ‖f‖
  let F (a b : ℕ) := (rareReturn_gapMixedBlock ν c cut D b l m).adjoint
    (rareReturn_gapMixedBlock ν c cut D a i j f)
  have hPrice (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ B) : ‖F a b‖ ≤ price := by
    let w := gapStageWidth D (cutDyad D.first a)
    let v := gapStageWidth D (cutDyad D.first b)
    have hw : 0 < w := gapWidth_pos _ _
    have hv : 0 < v := gapWidth_pos _ _
    have hw' : w ≤ W := hwidth a (Finset.mem_union_left B ha)
    have hv' : v ≤ W := hwidth b (Finset.mem_union_right A hb)
    have h := hbound a b i j l m hL hR f hf
    change ‖F a b‖ ≤ (64*w^2*v * Real.sqrt (C*w^5) * Real.sqrt (C*v^5)) *
      (R^2/L^2) * ‖f‖ at h
    have hu : 64*w^2*v * Real.sqrt (C*w^5) * Real.sqrt (C*v^5) ≤
        64*W^2*W * Real.sqrt (C*W^5) * Real.sqrt (C*W^5) := by
      gcongr
    have he : 64*W^2*W * Real.sqrt (C*W^5) * Real.sqrt (C*W^5) = (64*C)*W^8 := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
      ring
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hu.trans_eq he) (by positivity)) (norm_nonneg _))
  change ‖∑ a ∈ A, ∑ b ∈ B, F a b‖ ≤ _
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, ‖F a b‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ B, price :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hPrice a ha b hb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, price]; ring

end QG.Scalar.Fields
