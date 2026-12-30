import QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleGaussian

/-! Off-aperture transfer through both registered receiver maps. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Witness Boson Recognition QG.Spectral
open Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian

open private project_law receiverMass_pos from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {guard : Guard.Cut x s J}

private theorem receiverOffScale_rootPrice {L a : ℝ} (hL : 0 < L) {y z : x.H.E}
    (hz : Graph x.F.energy.root
      (x.F.energy.P {t : ℝ | t/L ∉ Icc (a/2) (2*a)} y) z) :
    let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
    Integrable (Q.indicator (fun t => t/L)) (x.F.energy.law y) ∧
      receiverOffScalePrice x L a y = ‖z‖^2 / c.mass := by
  intro Q
  have hQ : MeasurableSet Q := (measurable_id.div_const L measurableSet_Icc).compl
  have hLaw := project_law x.F.energy hQ y
  have hA := (QG.Boson.freeOrbit x.F c.quantum).positive
  have hI := (rootDom hA _).mp hz.choose
  have hNorm := rootMoment hA hz
  rw [hLaw] at hI hNorm
  refine ⟨(integrable_indicator_iff hQ).mpr (hI.div_const L), ?_⟩
  unfold receiverOffScalePrice
  rw [integral_indicator hQ, integral_div, hNorm]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The actual registered spectral frame retains the two fitted maps.
Their deviation is paid only on the complementary free-energy root
graph and on the very same projected Gaussian columns. -/
theorem registeredReceiverGaussian_offScale (E : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) {p : Prior} {k : ℕ} {U : Tangent}
    (D : Difference p k U) (κ : Density (fockCarrier (S.fock c.hbar) (carrier D)))
    (I : Set ℝ) {L : ℝ} (hL : 0 < L) (g v : Amp) (h : Canonical.BH.Windows guard)
    {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ W)
    (d : ℕ → x.H.E) (hd : Summable (fun i => ‖d i‖^2))
    (hBound :
      let a := selectedReceiverCenterEnergy E L g
      let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
      let y (i : ℕ) := E.W S B g (x.F.D v (selectedReceiverProjectedColumn S D κ I L i))
      (∀ i, Integrable (Q.indicator (fun t => t/L)) (x.F.energy.law (y i))) ∧
        Summable (fun i => receiverOffScalePrice x L a (y i)))
    (hDefect :
      let a := selectedReceiverCenterEnergy E L g
      let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
      let y (i : ℕ) := E.W S B g (x.F.D v (selectedReceiverProjectedColumn S D κ I L i))
      ∀ i, Graph x.F.energy.root (x.F.energy.P Q (x.energyMap (x.J (y i)) - y i)) (d i)) :
    let a := selectedReceiverCenterEnergy E L g
    let y (i : ℕ) := E.W S B g (x.F.D v (selectedReceiverProjectedColumn S D κ I L i))
    let z (i : ℕ) := calibrationReadFrame E S B g v (selectedReceiverProjectedColumn S D κ I L i)
    let P := 2 * (∑' i, receiverOffScalePrice x L a (y i)) + (2 / c.mass) * (∑' i, ‖d i‖^2)
    let F (i j : ℕ) := if s.floor ≤ j ∧ receiverOffScaleRow (L * a / c.mass) j
      then w j * Canonical.BH.corrected h j (z i) else 0
    let K := W * (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h)^2)
    Summable (fun i => receiverOffScalePrice x L a (z i)) ∧
      (∑' i, receiverOffScalePrice x L a (z i)) ≤ P ∧
      Summable (fun q : ℕ × ℕ => |F q.1 q.2|) ∧ (∑' i, ∑' j, |F i j|) ≤ K*P := by
  intro a y z P F K
  let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
  have hQ : MeasurableSet Q := (measurable_id.div_const L measurableSet_Icc).compl
  have hA := (QG.Boson.freeOrbit x.F c.quantum).positive
  have hMass := receiverMass_pos c
  have hNat (i : ℕ) : ∃ u, Graph x.F.energy.root (x.F.energy.P Q (y i)) u := by
    apply graphExists.mp
    apply (rootDom hA _).mpr
    rw [project_law x.F.energy hQ (y i)]
    have hI := (integrable_indicator_iff hQ).mp (hBound.1 i)
    simpa only [smul_eq_mul, mul_div_cancel₀ _ hL.ne'] using hI.const_mul L
  choose u hu using hNat
  have hz (i : ℕ) : Graph x.F.energy.root (x.F.energy.P Q (z i)) (u i + d i) := by
    have hAdd := graphMem.mpr (Submodule.add_mem (x.F.energy.root.graph)
      (graphMem.mp (hu i)) (graphMem.mp (hDefect i)))
    convert hAdd using 2
    change x.F.energy.P Q (x.energyMap (x.J (y i))) =
      x.F.energy.P Q (y i) + x.F.energy.P Q (x.energyMap (x.J (y i)) - y i)
    rw [map_sub]
    abel
  have hyEq (i : ℕ) := (receiverOffScale_rootPrice hL (hu i)).2
  have hzEq (i : ℕ) := (receiverOffScale_rootPrice hL (hz i)).2
  have hPos (i : ℕ) : 0 ≤ receiverOffScalePrice x L a (z i) := by rw [hzEq]; positivity
  let G (i : ℕ) := 2 * receiverOffScalePrice x L a (y i) + (2 / c.mass) * ‖d i‖^2
  have hG : Summable G := (hBound.2.mul_left 2).add (hd.mul_left _)
  have hDom (i : ℕ) : receiverOffScalePrice x L a (z i) ≤ G i := by
    dsimp only [G]
    rw [hyEq, hzEq, ← mul_div_assoc, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hMass.le
    have hN := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (d i)) 2
    exact hN.trans (by nlinarith [sq_nonneg (‖u i‖ - ‖d i‖)])
  have hS := Summable.of_nonneg_of_le hPos hDom hG
  have hRead := hS.tsum_le_tsum hDom hG
  rw [(hBound.2.mul_left 2).tsum_add (hd.mul_left _), tsum_mul_left, tsum_mul_left] at hRead
  have hRows (i : ℕ) : Summable (fun j => |F i j|) ∧
      (∑' j, |F i j|) ≤ K * receiverOffScalePrice x L a (z i) :=
    receiverOffScale_correctedRows h (z i) hL hW w hw (receiverOffScale_rootPrice hL (hz i)).1
  have hRS := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => abs_nonneg (F i j))
    (fun i => (hRows i).2) (hS.mul_left K)
  have hKS : 0 ≤ K := by
    have hRatio : 0 ≤ correctionRatioSup h :=
      (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans
        (correctionRatio_le_sup h (j := s.floor) le_rfl)
    dsimp only [K]
    positivity
  refine ⟨hS, hRead, (summable_prod_of_nonneg (fun q : ℕ × ℕ => abs_nonneg (F q.1 q.2))).mpr
    ⟨fun i => (hRows i).1, hRS⟩, ?_⟩
  have hSum := hRS.tsum_le_tsum (fun i => (hRows i).2) (hS.mul_left K)
  rw [tsum_mul_left] at hSum
  exact hSum.trans (mul_le_mul_of_nonneg_left hRead hKS)

end QG.Scalar.Integration
