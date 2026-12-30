import QG.Scalar.Fields.Peierls.WaitAuxiliaryActionBridge

/-! The compact Euler pairing and the remaining off-shell first variation. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

/-- The Euler density contracted against a possibly parameter-dependent
slice probe, before differentiating in the perturbation parameter. -/
def compactEulerPairDensity (c : Constants) (g : ℝ → Metric4) (φ : ℝ → Function4)
    (W : ℝ → Source) (t : ℝ) (sr : ℝ × Space3) : ℝ :=
  let p : ScalarModel.Four := (t,sr.2)
  let E := fieldEq c (g sr.1) (φ sr.1) p
  (contract E.1 ((W sr.1).1 p) + E.2 * (W sr.1).2 p) * massElement (g sr.1 p)

/-- A zero background Euler expression leaves the probe and volume fixed
in the pointwise first derivative, including for a nonzero source. -/
theorem compactEulerPairDensity_hasDerivAt_source (c : Constants) {g : ℝ → Metric4} {φ : ℝ → Function4}
    {W : ℝ → Source} {D : Source} {t : ℝ} {r : Space3}
    (hZero : fieldEq c (g 0) (φ 0) (t,r) = (0,0))
    (hD : HasDerivAt (fun s => fieldEq c (g s) (φ s) (t,r)) (D.1 (t,r),D.2 (t,r)) 0)
    (hWM : ∀ i j, DifferentiableAt ℝ (fun s : ℝ => (W s).1 (t,r) i j) 0)
    (hWS : DifferentiableAt ℝ (fun s : ℝ => (W s).2 (t,r)) 0)
    (hρ : DifferentiableAt ℝ (fun s : ℝ => massElement (g s (t,r))) 0) :
    HasDerivAt (fun s => compactEulerPairDensity c g φ W t (s,r))
      ((contract (D.1 (t,r)) ((W 0).1 (t,r)) + D.2 (t,r) * (W 0).2 (t,r)) *
        massElement (g 0 (t,r))) 0 := by
  let E (s : ℝ) := fieldEq c (g s) (φ s) (t,r)
  have hM (i j : Index) : HasDerivAt (fun s => (E s).1 i j) (D.1 (t,r) i j) 0 := by
    let entry : Tensor →L[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_id.matrix_elem i j }
    let L := entry.comp (ContinuousLinearMap.fst ℝ Tensor ℝ)
    exact L.hasFDerivAt.comp_hasDerivAt 0 hD
  have hS : HasDerivAt (fun s => (E s).2) (D.2 (t,r)) 0 :=
    (ContinuousLinearMap.snd ℝ Tensor ℝ).hasFDerivAt.comp_hasDerivAt 0 hD
  have hM₀ (i j : Index) : (E 0).1 i j = 0 := by simp [E, hZero]
  have hS₀ : (E 0).2 = 0 := congrArg Prod.snd (hZero)
  have hPairM :
      HasDerivAt (fun s => contract (E s).1 ((W s).1 (t,r)))
        (contract (D.1 (t,r)) ((W 0).1 (t,r))) 0 := by
    unfold contract
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => by
      simpa only [hM₀, zero_mul, add_zero] using (hM i j).fun_mul (hWM i j).hasDerivAt
  have hPairS :
      HasDerivAt (fun s => (E s).2 * (W s).2 (t,r))
        (D.2 (t,r) * (W 0).2 (t,r)) 0 := by
    simpa only [hS₀, zero_mul, add_zero] using hS.fun_mul (hWS).hasDerivAt
  have hPair₀ : contract (E 0).1 ((W 0).1 (t,r)) + (E 0).2 * (W 0).2 (t,r) = 0 := by
    simp only [contract, hM₀, hS₀, zero_mul, Finset.sum_const_zero, add_zero]
  change HasDerivAt (fun s => (contract (E s).1 ((W s).1 (t,r)) +
    (E s).2 * (W s).2 (t,r)) * massElement (g s (t,r)))
    ((contract (D.1 (t,r)) ((W 0).1 (t,r)) + D.2 (t,r) * (W 0).2 (t,r)) *
      massElement (g 0 (t,r))) 0
  simpa only [hPair₀, zero_mul, add_zero] using (hPairM.fun_add hPairS).fun_mul hρ.hasDerivAt

/-- At a zero Euler background, differentiating the compact slice pairing
leaves the background probe and density fixed. -/
theorem compactEulerPair_hasDerivAt (c : Constants) {g : ℝ → Metric4} {φ : ℝ → Function4}
    {W : ℝ → Source} {D : Source} {t : ℝ} {K : Set Space3} (hK : IsCompact K)
    (hOff : ∀ s r, r ∉ K → compactEulerPairDensity c g φ W t (s,r) = 0)
    (hC : ∀ᶠ s : ℝ in 𝓝 0, ∀ r, ContDiffAt ℝ 1 (compactEulerPairDensity c g φ W t) (s,r))
    (hZero : ∀ r : Space3, fieldEq c (g 0) (φ 0) (t,r) = (0,0))
    (hD : ∀ r : Space3, HasDerivAt (fun s => fieldEq c (g s) (φ s) (t,r))
      (D.1 (t,r),D.2 (t,r)) 0)
    (hWM : ∀ r : Space3, ∀ i j, DifferentiableAt ℝ (fun s => (W s).1 (t,r) i j) 0)
    (hWS : ∀ r : Space3, DifferentiableAt ℝ (fun s => (W s).2 (t,r)) 0)
    (hρ : ∀ r : Space3, DifferentiableAt ℝ (fun s => massElement (g s (t,r))) 0) :
    HasDerivAt (fun s => ∫ r, compactEulerPairDensity c g φ W t (s,r))
      (sourcePairAt (g 0) D (W 0) t) 0 := by
  apply integral_joint_derivative hK hC hOff
  intro r
  exact compactEulerPairDensity_hasDerivAt_source c (hZero r) (hD r) (hWM r) (hWS r) (hρ r)

/-- The exact off-shell first-order identity needed from the ADM comparison.
It concerns the actual spatial action and the unlinearized covariant
Euler pairing on the same perturbed fields. A first-order equality is
enough, so the affine chart ray need only satisfy the linearized Legendre
velocity conditions. -/
def CompactAuxiliaryADMFirstVariation (c : Constants) (y v : Amp)
    (a w : Auxiliary 2) (b : TestAux) (g : ℝ → Metric4) (φ : ℝ → Function4)
    (W : ℝ → Source) (t : ℝ) : Prop :=
  HasDerivAt (fun s : ℝ =>
    compactAuxiliaryActionDerivative c (y + s • v) (realizeAux (a + s • w)) b +
      (∫ r, compactEulerPairDensity c g φ W t (s,r))) 0 0

/-- The off-shell first-order ADM identity implies the stated weak
auxiliary identity. The joined ray and probe are used only through their
value and derivative on the target slice. -/
theorem stationaryAuxiliaryLegendre_of_compact_ADM_firstVariation {c : Constants}
    (B : StationaryEnergy c) {y v : ℝ → Amp} {w : ℝ → Auxiliary 2} {I : Set ℝ}
    {g : Metric4} {φ : Function4} {U : Source} {V : ℝ → FieldInput}
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hv : ∀ t ∈ I, SmoothEnergy (v t))
    (hw : ∀ t ∈ I, ∀ f ∈ auxFields (realizeAux (w t)), ∀ n : ℕ, ContDiff ℝ n f)
    (hV : ∀ t ∈ I, V t = (coordinates 2 (v t),w t))
    (hADM : ∀ t ∈ I, ∀ b : TestAux, compactAux b →
      ∃ (g' : ℝ → Metric4) (φ' : ℝ → Function4) (W' : ℝ → Source),
        g' 0 = g ∧ W' 0 = stationarySliceReadDirection B y (fun _ => (0, includeAux 2 b)) ∧
        CompactAuxiliaryADMFirstVariation c (y t) (v t) (B.w (coordinates 2 (y t))) (w t)
          b g' φ' W' t ∧
        HasDerivAt (fun s => ∫ r, compactEulerPairDensity c g' φ' W' t (s,r))
          (sourcePairAt g (covariantEulerVariation c g φ U) (W' 0) t) 0) :
    StationaryAuxiliaryLegendre B y I g φ U V := by
  intro b hb Z W η _ _ hη
  have hAt (t : ℝ) (ht : t ∈ I) :
      fderiv ℝ (fderiv ℝ B.A) (coordinates 2 (y t), B.w (coordinates 2 (y t))) (V t) Z +
        sourcePairAt g (covariantEulerVariation c g φ U) W t = 0 := by
    obtain ⟨g', φ', W', _, hW, hOff, hPair⟩ := hADM t ht b hb
    have hBase := (B.constrained (y t) (hy t ht).1 (hy t ht).2).1
    have hA := compactAuxiliaryActionDerivative_hasDerivAt B (hy t ht).2 (hv t ht)
      (B.graph_in_action (y t) (hy t ht).1) (fun f hf => (hBase.regular f hf).1) (hw t ht) hb
    change W' 0 = W at hW
    rw [hV t ht, ← hW]
    exact (hA.add hPair).unique hOff
  calc
    _ = ∫ t : ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      dsimp only
      by_cases ht : t ∈ I
      · rw [hAt t ht, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hη h)), zero_mul]
    _ = 0 := integral_zero _ _

end QG.Scalar.Fields
