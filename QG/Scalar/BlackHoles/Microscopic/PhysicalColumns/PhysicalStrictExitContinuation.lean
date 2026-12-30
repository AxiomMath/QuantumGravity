import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictHistoryPlacement
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison

/-! Compare the actual interpolated terminal slot with the native exit
and carry its finite word expansion through the original departing feed. -/

noncomputable section

open Filter MeasureTheory Matrix
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Feed seed travelling fieldContinued)
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalStrictExitContinuation

open private fractionalCompletion lastInclusion column_zero_gram completion_gram
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 650000

section Interpolation

private theorem lastTurn_first (χ : ℝ → ℝ) (l u : ℝ) (i : Fin 3) :
    (∑ j : Fin 2, lastTurn χ l u i j * fractional χ l u j 0) =
      if i = 0 then (1 : ℂ) else 0 := by
  let A := fractionalCompletion (fun j => fractional χ l u j 0)
  let B := lastInclusion (fun j => fractional χ (2*l) u j 0)
  have hcol (j : Fin 2) : A j 0 = fractional χ l u j 0 := by
    fin_cases j <;> rfl
  have hA : Aᴴ * A = 1 := completion_gram _ (column_zero_gram χ l u)
  calc
    _ = ((B * Aᴴ) * A) i 0 := by
      rw [Matrix.mul_apply]
      simp only [hcol]
      rfl
    _ = B i 0 := by
      rw [Matrix.mul_assoc, hA, Matrix.mul_one]
    _ = _ := by fin_cases i <;> rfl

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (W : PartnerWalk.Data Y P)

/-- On the exited field the two exact fractional multipliers cancel
in the first terminal sector, with zero in the other two. -/
theorem lastSector_free_sum {χ : ℝ → ℝ} (hχ : Measurable χ) (l : ℝ) (i : Fin 3)
    (y : x.H.E) :
    (∑ j : Fin 2, Y.emitted.bounded (fun u => lastTurn χ l u i j)
      (Y.emitted.bounded (fun u => fractional χ l u j 0) y)) =
      if i = 0 then y else 0 := by
  let a (j : Fin 2) := fun u => lastTurn χ l u i j
  let b (j : Fin 2) := fun u => fractional χ l u j 0
  have ha (j : Fin 2) := visitLastTurn_boundedBorel hχ l i j
  have hb (j : Fin 2) := visitFractional_boundedBorel hχ l j 0
  simp only [Fin.sum_univ_two]
  change Y.emitted.bounded (a 0) (Y.emitted.bounded (b 0) y) +
    Y.emitted.bounded (a 1) (Y.emitted.bounded (b 1) y) = _
  rw [boundedMul _ (ha 0) (hb 0), boundedMul _ (ha 1) (hb 1),
    ← boundedAdd _ (bbMul (ha 0) (hb 0)) (bbMul (ha 1) (hb 1))]
  have h : a 0 * b 0 + a 1 * b 1 = fun _ => if i = 0 then (1 : ℂ) else 0 := by
    funext u
    change a 0 u * b 0 u + a 1 u * b 1 u = _
    simpa only [Fin.sum_univ_two] using lastTurn_first χ l u i
  rw [h]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    have he : Y.emitted.bounded (fun _ => (1 : ℂ)) = 1 := by
      change Y.emitted.bounded 1 = 1
      simpa only [ind, Set.indicator_univ] using
        (boundedInd Y.emitted (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))).trans Y.emitted.unit
    rw [he, one_apply_eq_self]
  · simp only [hi, ite_false]
    have hz : Y.emitted.bounded (fun _ => (0 : ℂ)) = 0 :=
      norm_le_zero_iff.mp (boundedNorm Y.emitted (bbConst 0) le_rfl (fun _ => norm_zero.le))
    rw [hz, _root_.zero_apply]

private theorem adjoint_empty_norm_le (v : W.K.E) :
    ‖W.empty.toContinuousLinearMap.adjoint v‖ ≤ ‖v‖ := by
  have h : ‖W.empty.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact W.empty.norm_toContinuousLinearMap_le
  exact (W.empty.toContinuousLinearMap.adjoint.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans_eq (one_mul _))

/-- A finite window of native extractions supplies the real-time departing
sector. The estimate pays the original absolute interpolation tail
on the launched input and the proposed native exit. -/
theorem lastSector_of_extraction_window {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (n : ℤ) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (window : Finset ℤ)
    (v : W.K.E) (y : x.H.E) (ε : ℝ)
    (hwindow : ∀ q ∈ window,
      ‖W.empty.toContinuousLinearMap.adjoint (partnerSignedIterate W.U (n+q) v) -
          partnerSignedIterate Y.S (n+q) y‖ ≤ ε) :
    ‖∑ j : Fin 2, Y.emitted.bounded (fun u => lastTurn χ ((n : ℝ)+l) u i j)
          (W.empty.toContinuousLinearMap.adjoint
            (W.circle.bounded (fun u => fractional χ ((n : ℝ)+l) u j 0) v)) -
        (if i = 0 then y else 0)‖ ≤
      ∑ j : Fin 2,
        ((∑ q ∈ window, ‖visitFourierCoeff (fun u => fractional χ l u j 0) q‖) * ε +
          (∑' q : {q : ℤ // q ∉ window},
              ‖visitFourierCoeff (fun u => fractional χ l u j 0) q.val‖) * (‖v‖ + ‖y‖)) := by
  let f (j : Fin 2) := fun u => fractional χ ((n : ℝ)+l) u j 0
  let L (j : Fin 2) := Y.emitted.bounded (fun u => lastTurn χ ((n : ℝ)+l) u i j)
  let E := W.empty.toContinuousLinearMap.adjoint
  let a (j : Fin 2) := visitFourierCoeff (fun u => fractional χ l u j 0)
  have hm : Measurable χ := (hχ.2.1 0).continuous.measurable
  rw [← lastSector_free_sum hm ((n : ℝ)+l) i y, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  change ‖L j (E (W.circle.bounded (f j) v)) - L j (Y.emitted.bounded (f j) y)‖ ≤ _
  have hb : ‖L j‖ ≤ 1 := boundedNorm _ (visitLastTurn_boundedBorel hm _ i j)
    zero_le_one (fun u => visitLastTurn_entry_norm_le χ _ u i j)
  rw [← map_sub]
  refine ((L j).le_of_opNorm_le hb _).trans_eq (one_mul _) |>.trans ?_
  let v₀ := ∑ q ∈ window, a j q • partnerSignedIterate W.U (n+q) v
  let y₀ := ∑ q ∈ window, a j q • partnerSignedIterate Y.S (n+q) y
  have hv : ‖E (W.circle.bounded (f j) v) - E v₀‖ ≤
      (∑' q : {q : ℤ // q ∉ window}, ‖a j q.val‖) * ‖v‖ := by
    rw [← map_sub]
    exact (adjoint_empty_norm_le W _).trans
      (partnerTurn_truncation W.circle W.U W.spectral.1 W.spectral.2 hχ n l hl j window v)
  have hy : ‖Y.emitted.bounded (f j) y - y₀‖ ≤
      (∑' q : {q : ℤ // q ∉ window}, ‖a j q.val‖) * ‖y‖ :=
    partnerTurn_truncation Y.emitted Y.S Y.dispersed.1 Y.dispersed.2 hχ n l hl j window y
  have hp : ‖E v₀ - y₀‖ ≤ (∑ q ∈ window, ‖a j q‖) * ε := by
    dsimp only [v₀, y₀]
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [map_smul, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (hwindow q hq) (norm_nonneg _)
  have htri := norm_sub_le_norm_sub_add_norm_sub (E (W.circle.bounded (f j) v)) (E v₀)
    (Y.emitted.bounded (f j) y)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (E v₀) y₀ (Y.emitted.bounded (f j) y)
  rw [norm_sub_rev y₀] at htri'
  rw [mul_add]
  linarith only [htri, htri', hv, hp, hy]

/-- The finite native error is weighted by the kept Fourier mass. The
omitted absolute Fourier mass is weighted by the two input norms. -/
def windowCost (χ : ℝ → ℝ) (d : Mesh s) (t : ℝ) (window : Finset ℤ)
    (ε mass : ℝ) : ℝ :=
  let l := Int.fract (t / period d)
  ∑ j : Fin 2,
    ((∑ q ∈ window, ‖visitFourierCoeff (fun u => fractional χ l u j 0) q‖) * ε +
      (∑' q : {q : ℤ // q ∉ window},
          ‖visitFourierCoeff (fun u => fractional χ l u j 0) q.val‖) * mass)

/-- At real age the bound applies on the exact installed interpolant.
The extraction premise is in native co-moving coordinates at each
sample in the finite Fourier window. -/
theorem lastSector_of_native_window {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (t : ℝ) (i : Fin 3) (window : Finset ℤ) (v : W.K.E) (y : x.H.E) (ε : ℝ)
    (hwindow : ∀ q ∈ window,
      let n := ⌊t / period d⌋ + q
      ‖W.empty.toContinuousLinearMap.adjoint (partnerSignedIterate W.U n v) -
          partnerSignedIterate Y.S n y‖ ≤ ε) :
    ‖W.lastSector χ t i v - (if i = 0 then y else 0)‖ ≤
      windowCost χ d t window ε (‖v‖ + ‖y‖) := by
  let n : ℤ := ⌊t / period d⌋
  let l := Int.fract (t / period d)
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hcount : (n : ℝ) + l = t / period d := by
    unfold n l Int.fract
    ring
  have he := lastSector_of_extraction_window W hχ n l hl i window v y ε hwindow
  rw [hcount] at he
  exact he

open private iterate_unitary_isometry iterate_unitary_cancel from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

/-- At a native prefix from which the empty-body part propagates freely,
the co-moving extraction differs from the exact strong exit by at
most the remaining live-body norm. -/
theorem native_extraction_error (v : W.K.E) (n : ℕ)
    (hfree : ∀ k : ℕ, W.U^[k]
      (W.empty (W.empty.toContinuousLinearMap.adjoint (W.U^[n] v))) =
        W.empty (Y.S^[k] (W.empty.toContinuousLinearMap.adjoint (W.U^[n] v)))) :
    ‖W.empty.toContinuousLinearMap.adjoint (W.U^[n] v) - Y.S^[n] (W.out v)‖ ≤
      ‖liveResidual W.empty (W.U^[n] v)‖ := by
  have hlim : Tendsto (fun k => visitExitAt W.U Y.S W.empty k v) atTop (𝓝 (W.out v)) :=
    (W.exitWave v).congr (fun _ => (visitExitAt_apply _ _ _ _ _).symm)
  have h := visitExitAt_error_le W.U Y.S W.empty W.out v n hlim hfree
  rw [← norm_sub_rev] at h
  rw [← dist_eq_norm, ← (iterate_unitary_isometry Y.S.symm n).dist_eq,
    iterate_unitary_cancel, dist_eq_norm, ← visitExitAt_apply]
  exact h

/-- A nonnegative native window with a freely propagating extracted
component at each visit compares the installed real-time slot to the
original strong exit. Only the live-body residuals enter the finite
window bound. -/
theorem lastSector_of_residual_window {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (t : ℝ) (i : Fin 3) (window : Finset ℤ) (v : W.K.E) (ε : ℝ)
    (hnonneg : ∀ q ∈ window, 0 ≤ ⌊t / period d⌋ + q)
    (hfree : ∀ q ∈ window,
      let n := (⌊t / period d⌋ + q).toNat
      ∀ k : ℕ, W.U^[k]
        (W.empty (W.empty.toContinuousLinearMap.adjoint (W.U^[n] v))) =
          W.empty (Y.S^[k] (W.empty.toContinuousLinearMap.adjoint (W.U^[n] v))))
    (hresidual : ∀ q ∈ window,
      let n := (⌊t / period d⌋ + q).toNat
      ‖liveResidual W.empty (W.U^[n] v)‖ ≤ ε) :
    ‖W.lastSector χ t i v - (if i = 0 then W.out v else 0)‖ ≤
      windowCost χ d t window ε (‖v‖ + ‖W.out v‖) := by
  apply lastSector_of_native_window W hχ
  intro q hq
  dsimp only
  let n := ⌊t / period d⌋ + q
  have hn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (hnonneg q hq)
  change ‖W.empty.toContinuousLinearMap.adjoint (partnerSignedIterate W.U n v) -
    partnerSignedIterate Y.S n (W.out v)‖ ≤ ε
  rw [← hn]
  exact (native_extraction_error W v n.toNat (hfree q hq)).trans (hresidual q hq)

end Interpolation

section Departure

open private restore_le free_le op_le_apply oldEnvelope oldEnvelope_nonneg
  lifted_action forward_continuous restore_continuous pair_aestronglyMeasurable
  seedBound seedBound_nonneg seed_le seed_stronglyMeasurable
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private envelope_norm_le from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b} (G : Feed p P)

private def joinOld {V : Hilbert} (S : Split x.H x.H V) (old : x.H.E) : Between x.H V :=
  let A : x.H.E →ₗ[ℂ] V.E := {
    toFun := S.pair old
    map_add' := fun u v => by
      apply eqByTotal (QG.Witness.pairTotal S)
      rintro ⟨a,b⟩
      simp [S.inner, mul_add]
    map_smul' := fun k v => by
      apply eqByTotal (QG.Witness.pairTotal S)
      rintro ⟨a,b⟩
      simp [S.inner, mul_left_comm] }
  A.mkContinuous ‖old‖ fun u =>
    le_of_eq (QG.Witness.pairNorm S old u)

abbrev nativeOld (v : x.H.E) (q : Four) (j : Fin P.orient) : x.H.E :=
  BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q)

/-- The actual linear operation on a departing new component after
the seed's native last sector has been read. The date projection,
new free flight, rotation, old join, packing and restoration stay
in their original order. -/
def departedTerm (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Four) (j : Fin P.orient) : Op x.H :=
  let age := q.1 - opens s
  (restore x 0 q.2).comp ((G.place (.departed i outcome) none).comp
    ((P.join.mix age).comp ((joinOld P.join.joint (nativeOld G v q j)).comp
      ((unitaryOp (P.axes.rotate g e)).comp ((x.F.free (c.length * age)).comp
        (G.E.Z outcome))))))

/-- On a departed slot only the delivered branch appears. The exact
existing feed is the sum of the old-orientation placements of the
actual native last-sector vectors. -/
theorem fieldContinued_departed_eq (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Four) :
    fieldContinued G v g e (.departed i outcome) q =
      ∑ j, departedTerm G v g e i outcome q j
        (P.transport.lastSector P.turn (q.1 - opens s) i (seed G g e j)) := by
  unfold QG.Canonical.BH.IdleLaw.fieldContinued
  rw [Finset.sum_eq_single (none : Option P.partnerFrame.Index)]
  · unfold QG.Canonical.BH.IdleLaw.travelling
    dsimp only
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  · intro a _ ha
    cases a with
    | none => exact (ha rfl).elim
    | some k =>
      unfold QG.Canonical.BH.IdleLaw.travelling
      dsimp only
      have hz (j : Fin P.orient) : QG.Canonical.BH.IdleLaw.moving P G.E
          (.departed i outcome) (q.1 - opens s) (some k) (seed G g e j) = 0 := rfl
      simp only [hz, map_zero]
      have hpair (old : x.H.E) : P.join.joint.pair old 0 = 0 :=
        (joinOld P.join.joint old).map_zero
      simp only [hpair, map_zero, Finset.sum_const_zero]
  · simp

/-- A finite history sum at the native last sector is transported
coherently through the actual departing feed at each recoil point. -/
theorem fieldContinued_departed_sum {ι : Type*} [Fintype ι]
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Four)
    (column : Fin P.orient → ι → x.H.E) (coef : Fin P.orient → ι → ℂ)
    (residual : Fin P.orient → x.H.E)
    (hcolumn : ∀ j, P.transport.lastSector P.turn (q.1 - opens s) i (seed G g e j) =
      residual j + ∑ l, coef j l • column j l) :
    fieldContinued G v g e (.departed i outcome) q =
      (∑ j, departedTerm G v g e i outcome q j (residual j)) +
      ∑ j, ∑ l, coef j l • departedTerm G v g e i outcome q j (column j l) := by
  rw [fieldContinued_departed_eq]
  simp only [hcolumn, map_add, map_sum, map_smul, Finset.sum_add_distrib]

/-- The old precut envelope is the exact multiplicative price of the
native error through both waves and the placed departing column. -/
theorem departedTerm_norm_le (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Four) (j : Fin P.orient) (y : x.H.E) :
    ‖departedTerm G v g e i outcome q j y‖ ≤
      ‖G.place (.departed i outcome) none‖ * ‖nativeOld G v q j‖ * ‖y‖ := by
  let age := q.1 - opens s
  let z := Slot.departed i outcome
  let Z := G.E.Z outcome
  let y₀ := x.F.free (c.length * age) (Z y)
  let y₁ := P.axes.rotate g e y₀
  let pair := P.join.joint.pair (nativeOld G v q j) y₁
  change ‖restore x 0 q.2 (G.place z none (P.join.mix age pair))‖ ≤ _
  have hZ : IsStarProjection Z := ⟨(G.E.resolve.1 outcome).2, (G.E.resolve.1 outcome).1⟩
  have hy : ‖y₁‖ ≤ ‖y‖ := by
    rw [(P.axes.rotate g e).norm_map]
    exact (free_le _ _).trans (op_le_apply Z hZ.norm_le y)
  refine (restore_le _ _).trans (((G.place z none).le_opNorm _).trans ?_)
  have hp := op_le_apply (P.join.mix age) (P.join.Γ age).1 pair
  rw [QG.Witness.pairNorm] at hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _)

/-- The pointwise error with the actual original feed, before recoil
Fourier and the measured chart. Only the sum of old-column norms,
weighted by the native error of each orientation, is paid. -/
theorem fieldContinued_departed_error (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Four) (y : Fin P.orient → x.H.E)
    (ε : Fin P.orient → ℝ)
    (hy : ∀ j, nativeOld G v q j ≠ 0 →
      ‖P.transport.lastSector P.turn (q.1 - opens s) i (seed G g e j) - y j‖ ≤ ε j) :
    ‖fieldContinued G v g e (.departed i outcome) q -
      ∑ j, departedTerm G v g e i outcome q j (y j)‖ ≤
      ‖G.place (.departed i outcome) none‖ * ∑ j, ‖nativeOld G v q j‖ * ε j := by
  rw [fieldContinued_departed_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← map_sub, ← mul_assoc]
  refine (departedTerm_norm_le G v g e i outcome q j _).trans ?_
  by_cases h : nativeOld G v q j = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hy j h) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- A uniform native approximation on the supported old fields produces
a product L² error for the original continued field. The Haar law is
the probability measure of the opening. -/
theorem fieldContinued_departed_L2_error (v : x.H.E) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ)
    (y : Mat3 × Four → Fin P.orient → x.H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hactual : MemLp (fun q : Mat3 × Four =>
      fieldContinued G v q.1 e (.departed i outcome) q.2) 2 (P.frame.μ.prod volume))
    (happrox : MemLp (fun q : Mat3 × Four =>
      ∑ j, departedTerm G v q.1 e i outcome q.2 j (y q j)) 2 (P.frame.μ.prod volume))
    (hwindow : ∀ᵐ q : Mat3 × Four ∂P.frame.μ.prod (volume : Measure Four), ∀ j,
      nativeOld G v q.2 j ≠ 0 →
      ‖P.transport.lastSector P.turn (q.2.1 - opens s) i (seed G q.1 e j) - y q j‖ ≤ ε) :
    ‖hactual.toLp _ - happrox.toLp _‖ ≤
      ‖G.place (.departed i outcome) none‖ * ε * ((∑ j, ‖G.old j‖) * ‖v‖) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let ν : Measure Four := volume
  let hEnv : MemLp (oldEnvelope G v) 2 ν :=
    memLp_finsetSum (f := fun j q => ‖G.precut.apply (G.old j v) q‖)
      Finset.univ (fun j _ => (Lp.memLp (G.precut.apply (G.old j v))).norm)
  let E := hEnv.toLp (oldEnvelope G v)
  let hπ : MeasurePreserving Prod.snd (P.frame.μ.prod ν) ν := measurePreserving_snd
  let V := Lp.compMeasurePreserving Prod.snd hπ E
  let C := ‖G.place (.departed i outcome) none‖ * ε
  have hV : ⇑V =ᵐ[P.frame.μ.prod ν] fun q => oldEnvelope G v q.2 :=
    (Lp.coeFn_compMeasurePreserving E hπ).trans (hπ.quasiMeasurePreserving.ae_eq_comp hEnv.coeFn_toLp)
  have hNormE : ‖E‖ ≤ (∑ j, ‖G.old j‖) * ‖v‖ := envelope_norm_le G v
  have hB : ‖hactual.toLp _ - happrox.toLp _‖ ≤ C * ‖V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hwindow, hactual.coeFn_toLp, happrox.coeFn_toLp, hV,
      Lp.coeFn_sub (hactual.toLp _) (happrox.toLp _)] with q hq ha hb hc hd
    rw [hd, Pi.sub_apply, ha, hb, hc, Real.norm_of_nonneg (oldEnvelope_nonneg G v q.2)]
    have he := fieldContinued_departed_error G v q.1 e i outcome q.2 (y q) (fun _ => ε) hq
    have hold : (∑ j, ‖nativeOld G v q.2 j‖) ≤ oldEnvelope G v q.2 := by
      unfold oldEnvelope
      exact Finset.sum_le_sum fun j _ => free_le _ _
    rw [← Finset.sum_mul, ← mul_assoc, mul_right_comm _ _ ε] at he
    exact he.trans (mul_le_mul_of_nonneg_left hold (mul_nonneg (norm_nonneg _) hε))
  rw [Lp.norm_compMeasurePreserving E hπ] at hB
  exact hB.trans (mul_le_mul_of_nonneg_left hNormE (mul_nonneg (norm_nonneg _) hε))

/-- Replace only the last-sector vector by its original co-moving strong
exit in the first sector. The old feed and every subsequent placement
are the actual maps of the opening. -/
def departedStrongExitField (v : x.H.E) (e : PartnerFrame.Signs)
    (i : Fin 3) (outcome : Option ℕ) (q : Mat3 × Four) : x.H.E :=
  ∑ j, departedTerm G v q.1 e i outcome q.2 j
    (if i = 0 then P.transport.out (seed G q.1 e j) else 0)

/-- The reference strong-exit field is square integrable on the same
Haar × recoil law as the original feed. -/
theorem departedStrongExitField_memLp (M : PhysicalPackedContinuationL2.MeasurableInputs G)
    (v : x.H.E) (e : PartnerFrame.Signs) (i : Fin 3) (outcome : Option ℕ) :
    MemLp (departedStrongExitField G v e i outcome) 2 (P.frame.μ.prod (volume : Measure Four)) := by
  let ν := P.frame.μ.prod (volume : Measure Four)
  let age (q : Mat3 × Four) := q.2.1 - opens s
  let z := Slot.departed i outcome
  let y (q : Mat3 × Four) (j : Fin P.orient) :=
    if i = 0 then P.transport.out (seed G q.1 e j) else 0
  have ht : Measurable age := measurable_snd.fst.sub measurable_const
  have hY (j : Fin P.orient) : AEStronglyMeasurable (fun q => y q j) ν := by
    by_cases hi : i = 0
    · simpa only [y, hi, ite_true, Function.comp_apply] using P.transport.out.continuous.comp_aestronglyMeasurable
        ((seed_stronglyMeasurable G M e j).comp_measurable measurable_fst).aestronglyMeasurable
    · simp [y, hi, aestronglyMeasurable_const]
  have hm : AEStronglyMeasurable (departedStrongExitField G v e i outcome) ν := by
    unfold departedStrongExitField
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    have hOld : AEStronglyMeasurable (fun q : Mat3 × Four => nativeOld G v q.2 j) ν :=
      lifted_action (T := fun u t => x.F.free (c.length * t) u)
        (fun _ => ContinuousLinearMap.continuous _)
        (fun u => ((forward_continuous x.F.energy c.hbar u).comp
          (continuous_const.mul continuous_id)).stronglyMeasurable)
        measurable_snd.fst (Lp.aestronglyMeasurable _).comp_snd
    have hNew : AEStronglyMeasurable
        (fun q => P.axes.rotate q.1 e (x.F.free (c.length * age q) (G.E.Z outcome (y q j)))) ν :=
      lifted_action (T := fun u g => P.axes.rotate g e u)
        (fun g => (P.axes.rotate g e).continuous) (M.angular e) measurable_fst
        (lifted_action (T := fun u t => x.F.free (c.length * t) u)
          (fun _ => ContinuousLinearMap.continuous _)
          (fun u => ((forward_continuous x.F.energy c.hbar u).comp
            (continuous_const.mul continuous_id)).stronglyMeasurable) ht
          ((G.E.Z outcome).continuous.comp_aestronglyMeasurable (hY j)))
    exact lifted_action (T := fun u X => restore x 0 X u)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun u => (restore_continuous u).stronglyMeasurable) measurable_snd.snd
      ((G.place z none).continuous.comp_aestronglyMeasurable
        (lifted_action (T := fun u t => P.join.mix t u)
          (fun _ => ContinuousLinearMap.continuous _) M.join ht
          (pair_aestronglyMeasurable P.join.joint hOld hNew)))
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hL : MemLp (oldEnvelope G v) 2 (volume : Measure Four) :=
    memLp_finsetSum Finset.univ (fun j _ => (Lp.memLp (G.precut.apply (G.old j v))).norm)
  let C := ‖G.place z none‖ * seedBound P
  have hC : MemLp (fun q : Mat3 × Four => C * oldEnvelope G v q.2) 2 ν :=
    (hL.const_smul C).comp_snd P.frame.μ
  refine hC.mono' hm ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P.frame.μ)
    (ν := (volume : Measure Four))).ae P.frame.uniform.2.1] with q hq
  unfold departedStrongExitField
  refine (norm_sum_le _ _).trans ?_
  rw [oldEnvelope, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (departedTerm_norm_le G v q.1 e i outcome q.2 j _).trans ?_
  have hseed : ‖y q j‖ ≤ seedBound P := by
    by_cases hi : i = 0
    · simpa only [y, hi, ite_true, P.transport.out.norm_map] using seed_le G hq e j
    · simpa only [y, hi, ite_false, norm_zero] using seedBound_nonneg P
  dsimp only [C]
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hseed (norm_nonneg _)) (free_le _ _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (seedBound_nonneg P))

end Departure

section Charge

open private restore_wave restore_inverse from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open PhysicalPolygonRead (jointCut jointCut_wave)
open PhysicalStrictSectionGram (timedWordProjection)

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting}

/-- A literal charge cut can only remove Cartesian Fock support, so any
actual vacant band or unreserved-support predicate survives the cut. -/
theorem jointCut_supported {S : Set Four} (hS : MeasurableSet S) {v : x.H.E}
    {A : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v A) :
    BodyPlacement.Supported x (jointCut (s := s) hS v) A := by
  intro n
  filter_upwards [hv n, jointCut_wave (s := s) hS n v] with k hk hc σ hn
  apply hk σ
  intro hz
  exact hn (by rw [hc, hz]; split_ifs <;> rfl)

/-- Spatial restoration and the physical carrier-charge restriction
commute because both act by Cartesian sector multipliers. -/
theorem jointCut_restore (X : Space3) {S : Set Four} (hS : MeasurableSet S) (v : x.H.E) :
    jointCut (s := s) hS (restore x 0 X v) = restore x 0 X (jointCut (s := s) hS v) := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [jointCut_wave (s := s) hS n (restore x 0 X v), restore_wave X v n,
    restore_wave X (jointCut (s := s) hS v) n, jointCut_wave (s := s) hS n v] with k hp hr hr' hp'
  funext σ
  rw [hp, hr, hr', hp']
  split_ifs <;> simp

variable {H : Harmonics} {d : Mesh s} (hs : 0 < spacing s)

/-- Transport a timed occupation read through the actual spatial
restoration. The time and mode bases before restoration are untouched. -/
def restoredWord (X : Space3) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word) : Op x.H :=
  (restore x 0 X).comp ((timedWordProjection (d := d) x H hs test words).comp (restore x 0 (-X)))

/-- The charge-cut word commutes through restoration using the translated
mode read. The charge projection needs no conjugation. -/
theorem restoredWord_jointCut (X : Space3) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word)
    {S : Set Four} (hS : MeasurableSet S) (v : x.H.E) :
    restoredWord (H := H) (d := d) hs X test words (jointCut (s := s) hS (restore x 0 X v)) =
      restore x 0 X (timedWordProjection (d := d) x H hs test words (jointCut (s := s) hS v)) := by
  rw [jointCut_restore X hS]
  unfold restoredWord
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, restore_inverse]

/-- Given the native fixed word after charge selection, use of the
untranslated word on the restored component is exactly the vanishing
of the two word operators' difference on that reached component. -/
theorem originalWord_after_restore_iff (X : Space3) (test : Set QG.Scalar.Evaporation.SlotMode)
    (words : ℕ → IdleLaw.Word) {S : Set Four} (hS : MeasurableSet S) (v : x.H.E)
    (hfixed : timedWordProjection (d := d) x H hs test words (jointCut (s := s) hS v) =
      jointCut (s := s) hS v) :
    let W := timedWordProjection (d := d) x H hs test words
    let W' := restoredWord (H := H) (d := d) hs X test words
    let y := jointCut (s := s) hS (restore x 0 X v)
    W y = y ↔ (W - W' : Op x.H) y = 0 := by
  dsimp only
  rw [_root_.sub_apply, sub_eq_zero, restoredWord_jointCut, hfixed, jointCut_restore X hS]

end Charge

end QG.Scalar.Microscopic.PhysicalStrictExitContinuation
