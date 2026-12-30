import QG.Scalar.Fields.Peierls.WaitAuxiliaryPotentialFirstVariation
import QG.Scalar.Fields.Peierls.WaitAuxiliaryActionBridge
import QG.Scalar.Geometry.Dirichlet.FirstVariationAction
import QG.Scalar.Geometry.Dirichlet.WeakResidualTest

/-! Split the actual compact auxiliary variation into its canonical
Hamiltonian and multiplier tests. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private potentialVariation_valid potentialVariation_smooth from QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
open private compactPlane_action_calculus from QG.Scalar.Geometry.Dirichlet.FirstVariationAction

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem offshellPotentialDirection {c : Constants} {y : Amp} {a : Aux} {v : Potentials}
    (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hv : CompactPotential v) (x : Space3) :
    direction c (fun _ => Energy.data y) (fun t => Energy.potentials (a + t • potentialVariation v)) x =
      ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩ := by
  let b := potentialVariation v
  let z := Energy.data y
  have hb := potentialVariation_smooth hv.1.2 (fun i => (hv.2 i).2)
  have hmetric (t : ℝ) := congrArg DensityValues.metric (densityValues_affine c z a b t x)
  have hmomentum (t : ℝ) := congrArg DensityRates.momentum
    (densityRates_affine c z a b t x
      (fun f hf => (ha f hf 1).differentiable one_ne_zero x)
      (fun f hf => (hb f hf 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x))
  have hm (i j : Axis) :
      (fun t : ℝ => z.metric c (Energy.potentials (a+t • b)) x i j) =
        (fun t : ℝ => z.metric c (Energy.potentials a) x i j + t * (v.u x * kr i j)) :=
    funext fun t => congrArg (fun M : Mat3 => M i j) (hmetric t)
  have hP (i j : Axis) :
      (fun t : ℝ => z.momentum c (Energy.potentials (a+t • b)) x i j) =
        (fun t : ℝ => z.momentum c (Energy.potentials a) x i j + t * longitudinal v.Y i j x) :=
    funext fun t => congrArg (fun M : Mat3 => M i j) (hmomentum t)
  unfold direction
  congr 1
  · ext i j
    change deriv (fun t => z.metric c (Energy.potentials (a+t • b)) x i j) 0 = v.u x * kr i j
    rw [hm]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · ext i j
    change deriv (fun t => z.momentum c (Energy.potentials (a+t • b)) x i j) 0 =
      longitudinal v.Y i j x
    rw [hP]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · exact deriv_const _ _
  · exact deriv_const _ _

/-- The first variation of the actual zero-source action against a
compact auxiliary test, including both multiplier slots. -/
theorem compactAuxiliaryActionDerivative_eq_residualPair {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hfinite : Energy.finite c y 0 a) {b : TestAux} (hb : compactAux b) :
    let z := Energy.data y
    let p := Energy.potentials a
    let e := testAux b
    let X := generator c z p (1+a.2.1) a.2.2
    compactAuxiliaryActionDerivative c y a b =
      (∫ x, pairing (X x) ⟨e.1.1 x • (1 : Mat3), longitudinalAt e.1.2 x, 0, 0⟩) +
      ∫ x, e.2.1 x * scalarResidual c z p x + shiftDensity c z p e.2.2 x := by
  intro z p e X
  let v : Potentials := ⟨e.1.1,e.1.2⟩
  let A := potentialVariation v
  let B := multiplierVariation e.2.1 e.2.2
  have hv : CompactPotential v := ⟨hb _ (auxiliarySlot_mem e (false,none)),
    fun i => hb _ (auxiliarySlot_mem e (false,some i))⟩
  have hA : QG.ScalarModel.variation A := potentialVariation_valid hv
  have hB : QG.ScalarModel.variation B := by
    intro f hf
    obtain ⟨⟨b, i⟩,rfl⟩ := mem_auxFields_iff.mp hf
    cases b
    · cases i <;> change HasCompactSupport (0 : Function3) ∧ _
      all_goals exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
    · cases i with
      | none => exact hb _ (auxiliarySlot_mem e (true,none))
      | some i => exact hb _ (auxiliarySlot_mem e (true,some i))
  have hSplit : A + B = e := by
    change (e.1 + 0, 0 + e.2) = e
    simp
  let P := ∫ x, pairing (X x) ⟨e.1.1 x • (1 : Mat3), longitudinalAt e.1.2 x, 0, 0⟩
  let C := ∫ x, e.2.1 x * scalarResidual c z p x + shiftDensity c z p e.2.2 x
  have hPot : HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • A)) P 0 := by
    have h := compactPotential_firstVariation hy hr ha hfinite hv
    dsimp only at h
    simp_rw [offshellPotentialDirection hr ha hv] at h
    exact h
  have hMul : HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • B)) C 0 := by
    have h := zeroSource_action_firstVariation hr hy ha hfinite hB
    change HasDerivAt _ (weakVariation c y a B) 0 at h
    have hm : HasCompactSupport e.2.1 ∧ ∀ n : ℕ, ContDiff ℝ n e.2.1 :=
      hb _ (auxiliarySlot_mem e (true,none))
    have hV (i : Axis) : HasCompactSupport (e.2.2 i) ∧ ∀ n : ℕ, ContDiff ℝ n (e.2.2 i) :=
      hb _ (auxiliarySlot_mem e (true,some i))
    change HasDerivAt _ (weakVariation c y a (multiplierVariation e.2.1 e.2.2)) 0 at h
    rw [(weakVariation_multiplier_data hr hy (fun f hf => ha f hf 1)
      (hm.2 2) hm.1 (fun i => (hV i).2 2) (fun i => (hV i).1)).2] at h
    exact h
  obtain ⟨L,hL⟩ := (show ∃ L, HasFDerivAt
      (fun p : ℝ × ℝ => Energy.action c y 0 (a + p.1 • A + p.2 • B)) L 0 from
    ⟨_, (compactPlane_action_calculus hr hy (fun f hf => ha f hf 2) hfinite hA hB).1⟩)
  have hAline : HasDerivAt (fun s : ℝ => ((s,0) : ℝ × ℝ)) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have hBline : HasDerivAt (fun s : ℝ => ((0,s) : ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id' 0)
  have hDiag : HasDerivAt (fun s : ℝ => ((s,s) : ℝ × ℝ)) (1,1) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_id' 0)
  have hP : L (1,0) = P := by
    apply HasDerivAt.unique _ hPot
    simpa only [Function.comp_def, zero_smul, add_zero] using hL.comp_hasDerivAt_of_eq 0 hAline rfl
  have hC : L (0,1) = C := by
    apply HasDerivAt.unique _ hMul
    simpa only [Function.comp_def, zero_smul, add_zero] using hL.comp_hasDerivAt_of_eq 0 hBline rfl
  have h := hL.comp_hasDerivAt_of_eq 0 hDiag rfl
  change HasDerivAt (fun s => Energy.action c y 0 (a + s • A + s • B)) (L (1,1)) 0 at h
  simp_rw [add_assoc, ← smul_add, hSplit] at h
  rw [show ((1,1) : ℝ × ℝ) = (1,0) + (0,1) by simp, map_add, hP, hC] at h
  exact h.deriv

end QG.Scalar.Fields
