import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockColumn
import QG.Scalar.Fields.Transfers.MovingHardSpectatorMixedBounds

/-! Two-sided screened Fock blocks for mixed Cartesian collisions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Canonical.LogMass
open private hardMomentumEvent_measurable from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

variable {H : Hilbert} {h : ℝ} (F : Fock H h)

/-- The input column sees its literal number eigenprojection at the
given labelled occupation, including the vacuum sector. -/
theorem hardFockColumn_count (j n : ℕ) (v : H.E) :
    hardFockColumn F j (F.number.P {(n : ℝ)} v) = if j = n then hardFockColumn F j v else 0 := by
  apply Lp.ext
  have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae
    (F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) j v)
  filter_upwards [hardFockColumn_ae F j (F.number.P {(n : ℝ)} v), hardFockColumn_ae F j v,
    Lp.coeFn_zero ℂ 2 (dm j), hW] with p h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  by_cases hj : j = n
  · simp only [hj, mem_singleton_iff, ite_eq_left, h₂]
  · have hNot : (j : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := by simpa using hj
    simp only [ite_eq_right hNot, ite_eq_right hj, h₃, Pi.zero_apply]

/-- The Fock transfer has exactly the two labelled occupations as its
incoming and outgoing sharp number supports. -/
theorem hardFockCollision_count {o i : ℕ} (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o)) :
    (F.number.P {(o : ℝ)}).comp (hardFockCollision F A) = hardFockCollision F A ∧
      (hardFockCollision F A).comp (F.number.P {(i : ℝ)}) = hardFockCollision F A := by
  have hin (j : ℕ) : (hardFockColumn F j).comp (F.number.P {(j : ℝ)}) = hardFockColumn F j :=
    ContinuousLinearMap.ext fun v => by simpa only [ContinuousLinearMap.comp_apply, ite_true] using hardFockColumn_count F j j v
  have hout (j : ℕ) : (F.number.P {(j : ℝ)}).comp (hardFockColumn F j).adjoint =
      (hardFockColumn F j).adjoint := by
    have he := congrArg ContinuousLinearMap.adjoint (hin j)
    have hP : (F.number.P {(j : ℝ)}).adjoint = F.number.P {(j : ℝ)} :=
      F.number.symm _ (measurableSet_singleton _)
    rw [ContinuousLinearMap.adjoint_comp, hP] at he
    exact he
  constructor
  · simp only [hardFockCollision, ← ContinuousLinearMap.comp_assoc, hout]
  · simp only [hardFockCollision, ContinuousLinearMap.comp_assoc, hin]

/-- The actual Fock compression preserves total spatial momentum
whenever both ambient ends see the same physical momentum event. -/
theorem hardFockCollision_momentum {o i : ℕ} (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o))
    {B : Set Space3} (hB : MeasurableSet B)
    (hA : ∀ u, A (hardMomentumCut hB h i u) = hardMomentumCut hB h o (A u)) :
    Commute (hardFockCollision F A) (F.charge.P (Prod.snd ⁻¹' B)) := by
  let P := F.charge.P (Prod.snd ⁻¹' B)
  let Pj j := hardMomentumCut hB h j
  have hIn (j : ℕ) : (hardFockColumn F j).comp P = (Pj j).comp (hardFockColumn F j) :=
    ContinuousLinearMap.ext (hardFockColumn_momentum F j hB)
  have hOut : P.comp (hardFockColumn F o).adjoint =
      (hardFockColumn F o).adjoint.comp (Pj o) := by
    have he := congrArg ContinuousLinearMap.adjoint (hIn o)
    change (ContinuousLinearMap.adjoint _) = _ at he
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at he
    have hp : P.adjoint = P := F.charge.symm _ (measurable_snd hB)
    have hj : (Pj o).adjoint = Pj o :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hardModeCut_selfAdjoint (hardMomentumEvent_measurable hB h o))
    rw [hp, hj] at he
    exact he
  have hMiddle : A.comp (Pj i) = (Pj o).comp A := ContinuousLinearMap.ext hA
  ext v : 1
  change hardFockCollision F A (P v) = P (hardFockCollision F A v)
  simpa only [hardFockCollision, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (show ((hardFockColumn F o).adjoint.comp (A.comp (hardFockColumn F i))).comp P =
      P.comp ((hardFockColumn F o).adjoint.comp (A.comp (hardFockColumn F i))) by
      simp only [ContinuousLinearMap.comp_assoc, hIn, ← ContinuousLinearMap.comp_assoc A, hMiddle]
      rw [← ContinuousLinearMap.comp_assoc P, hOut, ContinuousLinearMap.comp_assoc]) v

variable {a b l : ℕ}

/-- The separated mixed block with the hard binomial coefficient.
The left and right projections and the soft divided-ladder coefficient
belong to the surrounding physical shell. -/
def hardMixedCollisionBlock (r : ℝ) (I : Finset (Fin (a+1))) (O : Finset (Fin (b+1)))
    (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l) : Op H :=
  (↑(Real.sqrt (((I.card+l).choose I.card : ℝ) * ((O.card+l).choose O.card : ℝ))) : ℂ) •
    hardFockCollision F ((hardMixedSeparatedProduct O r).comp (A.comp (hardMixedSeparatedProduct I r)))

/-- Reversal swaps the hard groups and takes the adjoint of the same
compact active row. The hard binomial factors and both spectator words
are retained. -/
theorem hardMixedCollisionBlock_adjoint (r : ℝ) (I : Finset (Fin (a+1)))
    (O : Finset (Fin (b+1))) (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l) :
    (hardMixedCollisionBlock F r I O A).adjoint = hardMixedCollisionBlock F r O I A.adjoint := by
  have hI := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (hardMixedSeparatedProduct_selfAdjoint (l := l) I r)
  have hO := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (hardMixedSeparatedProduct_selfAdjoint (l := l) O r)
  simp only [hardMixedCollisionBlock, map_smulₛₗ, Complex.conj_ofReal, hardFockCollision_adjoint,
    ContinuousLinearMap.adjoint_comp, hI, hO, ContinuousLinearMap.comp_assoc]
  rw [mul_comm]

/-- At each bounded hard occupation the complete labelled word has a
radius-independent price, with the same norm bound on the physical space. -/
theorem hardMixedCollisionBlock_norm (r : ℝ) (I : Finset (Fin (a+1)))
    (O : Finset (Fin (b+1))) (A : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 b l) :
    ‖hardMixedCollisionBlock F r I O A‖ ≤
      Real.sqrt (((I.card+l).choose I.card : ℝ) * ((O.card+l).choose O.card : ℝ)) *
        ((1 + ∫ q, ‖hardSpectatorAngularEta q‖)^(l+l) * ‖A‖) := by
  let C := (1 + ∫ q, ‖hardSpectatorAngularEta q‖)^l
  have hI := hardMixedSeparatedProduct_norm (l := l) I r
  have hO := hardMixedSeparatedProduct_norm (l := l) O r
  simp only [hardMixedCollisionBlock, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((hardFockCollision_norm F _).trans ?_) (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖hardMixedSeparatedProduct (l := l) O r‖ *
        (‖A‖ * ‖hardMixedSeparatedProduct (l := l) I r‖) :=
      ((hardMixedSeparatedProduct O r).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _))
    _ ≤ C * (‖A‖ * C) := by gcongr
    _ = _ := by rw [pow_add]; dsimp [C]; ring

variable {m n : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}

/-- Both free limits of the Cartesian block on the full physical Fock
space. No conjugation or density approximation changes its incident
sector. -/
theorem hardMixedCollisionBlock_decay (c : Constants) (G : Fock H c.hbar) (hE : Measurable E)
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (r : ℝ) (ϑ : Cutoff) (I : Finset (Fin (n+2))) (O : Finset (Fin (m+1))) (v : H.E) :
    Tendsto (fun t => hardMixedCollisionBlock G r I O
          (hardSpectatorCartesianRow c hE hR hmK hC hK) (G.free t v))
      (cocompact ℝ) (𝓝 0) := by
  let Q := hardMixedSeparatedProduct (l := l) O r
  let A := hardSpectatorCartesianRow c hE hR hmK hC hK
  have hD w := hardMixedCartesianRow_separated_decay c hE hR hmK hC hK r ϑ I w
  have hR w := (Q.continuous.tendsto 0).comp (hD w)
  have h := hardFockCollision_decay c G (Q.comp (A.comp (hardMixedSeparatedProduct I r)))
    (fun w => by simpa only [A, Function.comp_def, ContinuousLinearMap.comp_apply, map_zero] using hR w) v
  let κ : ℂ := ↑(Real.sqrt (((I.card+l).choose I.card : ℝ) * ((O.card+l).choose O.card : ℝ)))
  simpa only [κ, A, Q, hardMixedCollisionBlock, smul_apply, smul_zero] using h.const_smul κ

end QG.Scalar.Fields
