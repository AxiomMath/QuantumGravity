import QG.Scalar.Integration.Calibration.CalibrationComovingCount
import QG.Scalar.Fields.Energy.Traces.CorrectedSeries
import QG.Scalar.Fields.Occupation.GuardEnergy

/-! Exact corrected rows on the count-projected receiver density. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH.Composite Boson Recognition QG.Scalar.Fields QG.Spectral
open QG.ScalarModel.BH hiding Windows compressedForm corrected
open QG.Canonical.BH (Windows compressedForm corrected)
open Canonical.BH.Calibration
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- On the actual entered columns, one native corrected row is a
bounded read. Both free windows on each side and the sign of the wide
correction are the ones in the regular form. -/
theorem correctedReceiverRow_read (h : Windows b) (D : Op x.H) (ρ : State x.H) (j : ℕ) :
    let A := (freeWindow x (s.χ j)).comp D
    let W := (freeWindow x (fun t => h.ξ (t / r j))).comp D
    let K := (h.fit j).bounded (fun t => (h.clip j t : ℂ))
    let Q := (r j : ℂ) • A.adjoint.comp (K.comp A) -
      (((r j)⁻¹ : ℝ) : ℂ) • W.adjoint.comp ((h.correction j).comp W)
    HasSum (fun i => corrected h j (D (ρ.vec i))) (ρ.read Q).re := by
  intro A W K Q
  have hRead := (readSum ρ Q).mapL Complex.reCLM
  refine hRead.congr_fun fun i => ?_
  symm
  change (⟪ρ.vec i, Q (ρ.vec i)⟫_ℂ).re = corrected h j (D (ρ.vec i))
  simp only [Q, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, A, W, K, corrected, ev]
  ring

/-- The literal installed guard preserves the free-root domains and
summability required by the row trace. Its output has zero low-window
column, by the existing rounded energy threshold. -/
theorem guardedReceiverColumns (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P G : Op x.H) (hI : GuardInput S b P G) (v : ℕ → x.H.E)
    (hRoot : ∀ i, v i ∈ x.F.energy.root.domain)
    (hPrice : Summable (fun i => freePrice x (v i))) :
    let y (i : ℕ) := G (b.guardOp (P (v i)))
    (∀ i, y i ∈ x.F.energy.root.domain ∧ freeWindow x s.lowχ (y i) = 0) ∧
      Summable (fun i => freePrice x (y i)) := by
  intro y
  have hResult (i : ℕ) := commuting_contraction_freePrice S hF _ hI.normInput
    (fun E hE => by simpa only [hI.rounded] using (hI.events E hE).2) (hRoot i)
  refine ⟨fun i => ⟨(hResult i).1, hI.low_window_zero S hF (v i)⟩,
    Summable.of_nonneg_of_le ?_ (fun i => (hResult i).2) (hPrice.mul_left ((65 / 64 : ℝ) ^ 16))⟩
  intro i
  exact div_nonneg (integral_nonneg_of_ae (positiveAE (freeOrbit x.F c.quantum).positive _))
    (Real.sqrt_nonneg _)

set_option maxHeartbeats 1000000 in
/-- The guarded density pays the full corrected series absolutely, so
the sum of the original dyadic row readings is independent of whether
one sums over the state columns or over the dyadic rows first. -/
theorem correctedReceiverRows (h : Windows b) (y : ℕ → x.H.E)
    (hDomain : ∀ i, y i ∈ x.F.energy.root.domain)
    (hPrice : Summable (fun i => freePrice x (y i))) :
    let A (i j : ℕ) := if s.floor ≤ j then corrected h j (y i) else 0
    Summable (fun p : ℕ × ℕ => |A p.1 p.2|) ∧
      (∑' i, ∑' j, A i j) = ∑' j, ∑' i, A i j := by
  intro A
  let K := 1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2
  have hBound (i : ℕ) : Summable (fun j => |A i j|) ∧
      (∑' j, |A i j|) ≤ K * freePrice x (y i) := corrected_series_le h (hDomain i)
  have hAbs : Summable (fun p : ℕ × ℕ => |A p.1 p.2|) := by
    apply (summable_prod_of_nonneg (fun p : ℕ × ℕ => abs_nonneg (A p.1 p.2))).2
    exact ⟨fun i => (hBound i).1, Summable.of_nonneg_of_le
      (fun i => tsum_nonneg fun j => abs_nonneg (A i j)) (fun i => (hBound i).2)
      (hPrice.mul_left K)⟩
  have hSum : Summable (fun p : ℕ × ℕ => A p.1 p.2) := by
    exact Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  exact ⟨hAbs, (Summable.tsum_comm (f := A) hSum).symm⟩

set_option maxHeartbeats 1400000 in
/-- The exact signed compressed reading can use the installed regular
form on the same count-restricted columns. A signed, summable transfer
defect is retained at its physical scale. The three free terms and
all corrected rows retain the same original weight.
The subtraction uses the fresh vacuum, with its original label. -/
theorem calibrationComovingCountError_eq_correctedRows_of_formRows
    {w : Field x} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (R : ℝ) (ρ : State x.H) (N : ℝ) (s₀ : Amp) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : calibrationMovedEnergyGraph T E sectors basis R s₀
      (fun i => x.F.number.P (Iio N) (ρ.vec i)) z)
    (h : Windows b) (P G : Op x.H) (C : Spectrum x.H) (v : ℕ → x.H.E)
    (hRows : ∀ i,
      let y := G (b.guardOp (P (v i)))
      y ∈ x.F.energy.root.domain ∧
        HasSum (fun j => if s.floor ≤ j then corrected h j y else 0)
          (rawMean C (v i) - freePrice x (P (v i)) + freePrice x y -
            freePrice x (freeWindow x s.lowχ y)))
    (hDefect :
      let f := calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R
      let U := calibrationReadFrame E sectors basis f (dilate (length c R) s₀)
      Summable (fun i => rawMean x.F.energy (U (x.F.number.P (Iio N) (ρ.vec i))) -
        c.mass * rawMean C (v i)))
    (hPrice : Summable (fun i => freePrice x (G (b.guardOp (P (v i)))))) :
    let y (i : ℕ) := G (b.guardOp (P (v i)))
    let B (i : ℕ) := freePrice x (P (v i)) - freePrice x (y i) +
      freePrice x (freeWindow x s.lowχ (y i))
    let f := calibrationReferenceLabel (c := c) R (A.y a)
    let L := length c R
    let U := calibrationReadFrame E sectors basis (f + calibrationMoveLabel T R) (dilate L s₀)
    let D (i : ℕ) := rawMean x.F.energy (U (x.F.number.P (Iio N) (ρ.vec i))) -
      c.mass * rawMean C (v i)
    Summable B ∧
      calibrationComovingCountError T E sectors basis R ρ N z =
        L * c.mass * ((∑' i, B i) + (∑' j, ∑' i, if s.floor ≤ j then corrected h j (y i) else 0)) -
          calibrationComovingGround (x := x) E sectors basis L f -
          c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
            (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
              T.mass.energy (A.y a))) + L * (∑' i, D i) := by
  intro y B f L U D
  let F (i j : ℕ) := if s.floor ≤ j then corrected h j (y i) else 0
  let low := calibrationCountColumns x.F (D := Iio N) measurableSet_Iio (densityColumns ρ)
  let Q (i : ℕ) := ⟪low i, z i⟫_ℂ
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hRaw (i : ℕ) : (Q i).re = c.mass * rawMean C (v i) + D i := by
    have hG : Graph x.F.energy.operator (U (low i)) (U (z i)) := hGraph i
    have hMoment : (Q i).re = rawMean x.F.energy (U (low i)) := by
      simpa only [Q, rawMean, ScalarModel.firstMoment, id_eq, U.inner_map_map] using operatorPair hG
    rw [hMoment]
    change _ = _ + (rawMean x.F.energy (U (low i)) - _)
    ring
  have hQ : Summable Q := lp.summable_inner (𝕜 := ℂ) low z
  have hQre : Summable (fun i => (Q i).re) :=
    hQ.map Complex.reCLM Complex.reCLM.continuous
  have hSeries (i : ℕ) : HasSum (F i) (rawMean C (v i) - B i) := by
    have hEq := (hRows i).2
    change HasSum (F i) (rawMean C (v i) - freePrice x (P (v i)) + freePrice x (y i) -
      freePrice x (freeWindow x s.lowχ (y i))) at hEq
    convert hEq using 1
    dsimp only [B]
    ring
  obtain ⟨hAbs, hSwap⟩ := correctedReceiverRows h y
    (fun i => (hRows i).1) hPrice
  have hfSum : Summable (fun p : ℕ × ℕ => F p.1 p.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hByColumn : Summable (fun i => ∑' j, F i j) := hfSum.prod
  have hD : Summable D := hDefect
  have hColumn (i : ℕ) : (Q i).re = c.mass * (B i + ∑' j, F i j) + D i := by
    rw [(hSeries i).tsum_eq, show B i + (rawMean C (v i) - B i) = rawMean C (v i) by ring, hRaw]
  have hBase : Summable B := by
    refine (((hQre.sub hD).div_const c.mass).sub hByColumn).congr fun i => ?_
    change ((Q i).re - D i) / c.mass - (∑' j, F i j) = B i
    rw [hColumn]
    field_simp
    ring
  refine ⟨hBase, ?_⟩
  change L * (∑' i, Q i).re - _ - _ = _
  rw [show (∑' i, Q i).re = ∑' i, (Q i).re from Complex.reCLM.map_tsum hQ]
  simp_rw [hColumn]
  rw [((hBase.add hByColumn).mul_left c.mass).tsum_add hD,
    tsum_mul_left, hBase.tsum_add hByColumn, hSwap]
  ring

set_option maxHeartbeats 1400000 in
/-- The exact signed compressed reading can use the installed regular
form on the same count-restricted columns. A signed, summable transfer
defect is retained at its physical scale. The three free terms and
all corrected rows retain the same original weight.
The subtraction uses the fresh vacuum, with its original label. -/
theorem calibrationComovingCountError_eq_correctedRows
    {w : Field x} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (R : ℝ) (ρ : State x.H) (N : ℝ) (s₀ : Amp) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : calibrationMovedEnergyGraph T E sectors basis R s₀
      (fun i => x.F.number.P (Iio N) (ρ.vec i)) z)
    (h : Windows b) (P G : Op x.H) (C : Spectrum x.H) (hC : compressedForm h P G C)
    (v : ℕ → x.H.E) (hv : ∀ i, core x (v i))
    (hDefect :
      let f := calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R
      let U := calibrationReadFrame E sectors basis f (dilate (length c R) s₀)
      Summable (fun i => rawMean x.F.energy (U (x.F.number.P (Iio N) (ρ.vec i))) -
        c.mass * rawMean C (v i)))
    (hPrice : Summable (fun i => freePrice x (G (b.guardOp (P (v i)))))) :
    let y (i : ℕ) := G (b.guardOp (P (v i)))
    let B (i : ℕ) := freePrice x (P (v i)) - freePrice x (y i) +
      freePrice x (freeWindow x s.lowχ (y i))
    let f := calibrationReferenceLabel (c := c) R (A.y a)
    let L := length c R
    let U := calibrationReadFrame E sectors basis (f + calibrationMoveLabel T R) (dilate L s₀)
    let D (i : ℕ) := rawMean x.F.energy (U (x.F.number.P (Iio N) (ρ.vec i))) -
      c.mass * rawMean C (v i)
    Summable B ∧
      calibrationComovingCountError T E sectors basis R ρ N z =
        L * c.mass * ((∑' i, B i) + (∑' j, ∑' i, if s.floor ≤ j then corrected h j (y i) else 0)) -
          calibrationComovingGround (x := x) E sectors basis L f -
          c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
            (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
              T.mass.energy (A.y a))) + L * (∑' i, D i) :=
  calibrationComovingCountError_eq_correctedRows_of_formRows T E sectors basis R ρ N s₀ z hGraph
    h P G C v (fun i => ⟨(hC.2.2.2.1 (v i) (hv i)).2.1, (hC.2.2.2.1 (v i) (hv i)).2.2.2⟩)
    hDefect hPrice

end QG.Scalar.Integration
