import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledReturn
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairFibre

/-! Labelled rows on the original Fock count measure, with both count-window factors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Scalar.Scattering

abbrev AnnularLabelSpace (V : Set Space3) (p q : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)

section Rows

variable {c : Constants} {x : Realized c} {V : Set Space3} (hV : MeasurableSet V)

private theorem labelledInput_project (p q : ℕ) :
    (trialAnnularFockLabelledInput x.F hV p q).comp (trialAnnularProjection x.F hV p q) =
      trialAnnularFockLabelledInput x.F hV p q := by
  ext v : 1
  let L := trialAnnularFockLabelledInput x.F hV p q
  let P := trialAnnularProjection x.F hV p q
  change L (P v) = L v
  have hz : P (v - P v) = 0 := by
    rw [map_sub, show P (P v) = P v from trialAnnularProjection_idempotent x.F hV p q v, sub_self]
  have hn := (trialAnnularFockLabelledInput_norm_sq x.F hV p q (v - P v)).trans
    (trialAnnularProjection_norm_sq x.F hV p q (v - P v)).symm
  change ‖L (v - P v)‖ ^ 2 = ‖P (v - P v)‖ ^ 2 at hn
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  have he := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

private theorem labelledReturn_project (p q : ℕ) :
    (trialAnnularProjection x.F hV p q).comp (trialAnnularFockLabelledInput x.F hV p q).adjoint =
      (trialAnnularFockLabelledInput x.F hV p q).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (labelledInput_project (x := x) hV p q)
  rwa [ContinuousLinearMap.adjoint_comp, (trialAnnularProjection_selfAdjoint x.F hV p q).adjoint_eq] at h

/-- The labelled kernels and their genuine Hilbert adjoints share a uniform
bound. The count indexing leaves the complete inactive count untouched. -/
structure AnnularLabelledRows (V : Set Space3) (o i : ℕ) where
  kernel : ∀ z : ℕ × ℕ, AnnularLabelSpace V (z.1 + i) z.2 →L[ℂ] AnnularLabelSpace V (z.1 + o) z.2
  bound : ℝ
  nonnegative : 0 ≤ bound
  norm_le : ∀ z, ‖kernel z‖ ≤ bound

namespace AnnularLabelledRows

variable {o i : ℕ} (A : AnnularLabelledRows V o i)

/-- Restrict the actual input, apply the labelled kernel and use the
Hilbert adjoint of the normalized original Fock restriction at the output. -/
def physical (z : ℕ × ℕ) : Op x.H :=
  (trialAnnularFockLabelledInput x.F hV (z.1+o) z.2).adjoint.comp
    ((A.kernel z).comp (trialAnnularFockLabelledInput x.F hV (z.1+i) z.2))

theorem physical_supported (z : ℕ × ℕ) (v : x.H.E) :
    trialAnnularProjection x.F hV (z.1+o) z.2 (A.physical hV z v) = A.physical hV z v :=
  DFunLike.congr_fun (labelledReturn_project (x := x) hV (z.1+o) z.2) _

theorem physical_bound (z : ℕ × ℕ) (v : x.H.E) :
    ‖A.physical hV z v‖ ^ 2 ≤ A.bound ^ 2 * ‖trialAnnularProjection x.F hV (z.1+i) z.2 v‖ ^ 2 := by
  let L := trialAnnularFockLabelledInput x.F hV (z.1+i) z.2
  let R := (trialAnnularFockLabelledInput x.F hV (z.1+o) z.2).adjoint
  have hR : ‖R‖ ≤ 1 := by
    dsimp only [R]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialAnnularFockLabelledInput_norm_le x.F hV (z.1+o) z.2
  have hL : ‖L v‖ = ‖trialAnnularProjection x.F hV (z.1+i) z.2 v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (trialAnnularFockLabelledInput_norm_sq x.F hV (z.1+i) z.2 v).trans
      (trialAnnularProjection_norm_sq x.F hV (z.1+i) z.2 v).symm
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖A.physical hV z v‖ = ‖R (A.kernel z (L v))‖ := rfl
    _ ≤ ‖A.kernel z (L v)‖ := R.le_of_opNorm_le hR _
      |>.trans_eq (one_mul _)
    _ ≤ A.bound * ‖L v‖ := (A.kernel z).le_of_opNorm_le (A.norm_le z) _
    _ = _ := congrArg (A.bound * ·) hL

def reverse : AnnularLabelledRows V i o where
  kernel z := (A.kernel z).adjoint
  bound := A.bound
  nonnegative := A.nonnegative
  norm_le z := by rw [ContinuousLinearMap.adjoint.norm_map]; exact A.norm_le z

theorem physical_adjoint (z : ℕ × ℕ) :
    (A.physical (x := x) hV z).adjoint = A.reverse.physical hV z := by
  simp only [physical, reverse, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- The norm-convergent orthogonal count sum on the same Fock space. -/
def closed : Op x.H :=
  trialCountShiftSum x.F hV o i (A.physical hV) A.nonnegative (A.physical_supported hV) (A.physical_bound hV)

theorem closed_norm : ‖A.closed (x := x) hV‖ ≤ A.bound :=
  trialCountShiftSum_norm_le x.F hV o i _ _ _ _

theorem closed_adjoint : (A.closed (x := x) hV).adjoint = A.reverse.closed hV :=
  trialCountShiftSum_adjoint x.F hV o i _ _ _ _ _ _ _ _ (A.physical_adjoint hV)


/-- The recovered output count is the normalized Bose extension when its
labelled kernel output satisfies the physical spin screens. -/
theorem closed_output_wave (z : ℕ × ℕ) (v : x.H.E)
    (hScreen :
      let p := z.1+o
      let q := z.2
      let g := A.kernel z (trialAnnularFockLabelledInput x.F hV (z.1+i) q v)
      ∀ᵐ k ∂(volume.restrict (trialActivePattern V (trialAnnularPattern p q))),
        ∀ (i : Spins (p+q)) (j : Fin (p+q)), Screen (k j) fun a =>
          g ((trialAnnularAppend p q).symm k)
            (fun l => Function.update i j a (l.castAdd q), fun l => Function.update i j a (l.natAdd p))) :
    let p := z.1+o
    let q := z.2
    let g := A.kernel z (trialAnnularFockLabelledInput x.F hV (z.1+i) q v)
    let w := trialAnnularProjection x.F hV p q (A.closed hV v)
    (x.F.wave (p+q) w =ᵐ[volume] trialAnnularExtend V (fun y i => g y i)) ∧
      ∀ n, p+q ≠ n → x.F.wave n w =ᵐ[volume] 0 := by
  dsimp only
  rw [closed, trialCountShiftSum_projection]
  exact trialAnnularFockLabelledInput_adjoint_extend x hV _ _ _ hScreen

/-- The same physical active-count multiplier acts before and after the
closed row. -/
def windowed (f : ℝ → ℝ) (r : ℝ) : Op x.H :=
  trialAnnularCountWindow x.F hV f r * A.closed hV * trialAnnularCountWindow x.F hV f r

theorem windowed_adjoint (f : ℝ → ℝ) (r : ℝ) (hf : ∀ u, |f u| ≤ 1) :
    (A.windowed (x := x) hV f r).adjoint = A.reverse.windowed hV f r := by
  let W := trialAnnularCountWindow x.F hV f r
  have hW : star W = W := (trialAnnularCountWindow_selfAdjoint x.F hV f r hf).star_eq
  have hA : star (A.closed (x := x) hV) = A.reverse.closed hV := A.closed_adjoint hV
  change star (W * A.closed hV * W) = W * A.reverse.closed hV * W
  rw [star_mul, star_mul, hW, hA, mul_assoc]

theorem windowed_hasSum (f : ℝ → ℝ) (r : ℝ) (hf : ∀ u, |f u| ≤ 1) (v : x.H.E) :
    HasSum (fun z : ℕ × ℕ => (f (((z.1+o : ℕ) : ℝ) / r^2) : ℂ) •
      ((f (((z.1+i : ℕ) : ℝ) / r^2) : ℂ) • A.physical hV z v)) (A.windowed hV f r v) :=
  trialAnnularCountWindow_sum x.F hV f r hf o i _ _ _ _ v

/-- Reading an original output count of the windowed sum retains both
literal multipliers. -/
theorem windowed_projection (f : ℝ → ℝ) (r : ℝ) (hf : ∀ u, |f u| ≤ 1)
    (z : ℕ × ℕ) (v : x.H.E) :
    trialAnnularProjection x.F hV (z.1+o) z.2 (A.windowed hV f r v) =
      (f (((z.1+o : ℕ) : ℝ) / r^2) : ℂ) •
        ((f (((z.1+i : ℕ) : ℝ) / r^2) : ℂ) • A.physical hV z v) := by
  let W := trialAnnularCountWindow x.F hV f r
  change trialAnnularProjection x.F hV (z.1+o) z.2 (W (A.closed hV (W v))) = _
  rw [trialAnnularProjection_window x.F hV f r hf, closed, trialCountShiftSum_projection]
  congr 1
  rw [← trialCountShift_inputProjection x.F hV i (A.physical hV) (A.physical_bound hV) z (W v),
    trialAnnularProjection_window x.F hV f r hf, map_smul,
    trialCountShift_inputProjection x.F hV i (A.physical hV) (A.physical_bound hV)]


/-- A uniform bound is against the exact physical input count distribution.
At fixed switch and radial scale the strong slice limit survives both switches. -/
theorem windowed_tendsto {α : Type*} {l : Filter α}
    (rows : α → AnnularLabelledRows V o i)
    (f : ℝ → ℝ) (r : ℝ) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ t, (rows t).bound ≤ B)
    (v : x.H.E)
    (hlimit : ∀ z (w : x.H.E), Tendsto (fun t => (rows t).physical hV z w) l (𝓝 0)) :
    Tendsto (fun t => (rows t).windowed hV f r v) l (𝓝 0) := by
  let W := trialAnnularCountWindow x.F hV f r
  have hs (t : α) (z : ℕ × ℕ) (w : x.H.E) :
      ‖(rows t).physical hV z w‖ ^ 2 ≤ B^2 * ‖trialAnnularProjection x.F hV (z.1+i) z.2 w‖ ^ 2 :=
    ((rows t).physical_bound hV z w).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rows t).nonnegative (hbound t) 2) (sq_nonneg _))
  have he (t : α) :
      (rows t).closed (x := x) hV (W v) =
        trialCountShiftSum x.F hV o i ((rows t).physical hV) hB
          ((rows t).physical_supported hV) (hs t) (W v) :=
    ((trialCountShiftSum_hasSum x.F hV o i _ _ _ _ _).1).unique
      ((trialCountShiftSum_hasSum x.F hV o i _ _ _ _ _).1)
  have ht := trialCountShiftSum_tendsto x.F hV o i hB (fun t => (rows t).physical hV)
    (fun t => (rows t).physical_supported hV) hs (W v) (fun z => hlimit z (W v))
  have hclosed : Tendsto (fun t => (rows t).closed hV (W v)) l (𝓝 0) :=
    ht.congr fun t => (he t).symm
  change Tendsto (fun t => W ((rows t).closed hV (W v))) l (𝓝 0)
  have hwindow : Tendsto (fun t => W ((rows t).closed hV (W v))) l (𝓝 (W 0)) :=
    (W.continuous.tendsto (0 : x.H.E)).comp hclosed
  rwa [map_zero] at hwindow

end AnnularLabelledRows
end Rows


section SplitPhase

variable {c : Constants} {x : Realized c} {Y : Type*} [MeasurableSpace Y]
  (μ : Measure Y) [SFinite μ]
  (firstNegative secondNegative : Bool) {a b : Y → Space3} {ω : Y → ℝ}
  (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)

/-- A matched Cartesian split row has a strong zero limit in the original
Fock space. Matching and the opposite-sign nondegeneracy concern this
measured relative coordinate. -/
theorem annular_split_physical_tendsto (ϑ : Canonical.LogMass.Cutoff)
    (hPair : ∀ᵐ y ∂μ, firstNegative ≠ secondNegative → b y + a y ≠ 0)
    (T : Lp ℂ 2 (μ.prod (volume : Measure Space3)) →L[ℂ] x.H.E) (hCompact : IsCompactOperator T)
    (v : Lp ℂ 2 (μ.prod (volume : Measure Space3))) (column : ℝ → x.H.E)
    (hMatch : ∀ t, column t = T (splitPairFibrePhase μ firstNegative secondNegative ha hb hω t v)) :
    Tendsto column (cocompact ℝ) (𝓝 0) :=
  (compact_splitPairFibrePhase_tendsto μ ϑ firstNegative secondNegative ha hb hω
    hPair T hCompact v).congr (fun t => (hMatch t).symm)

end SplitPhase

end QG.Scalar.Integration
