import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Exact compatibility of the original physical shell across free-energy windows. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert}

/-- Two nested sharp energy windows absorb in either order. -/
theorem wickVertexDyadic_windowAbsorb (E : Spectrum H) {d D : ℝ} (hd : d ≤ D) :
    (E.P (Iic D)).comp (E.P (Iic d)) = E.P (Iic d) ∧
    (E.P (Iic d)).comp (E.P (Iic D)) = E.P (Iic d) := by
  constructor
  · change E.P (Iic D) * E.P (Iic d) = E.P (Iic d)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr hd)]
  · change E.P (Iic d) * E.P (Iic D) = E.P (Iic d)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hd)]

private theorem wickVertexDyadic_windowPhase (E : Spectrum H) {p : Set ℝ}
    (hp : MeasurableSet p) (t : ℝ) (v : H.E) :
    E.P p (E.bounded (wave t) v) = E.bounded (wave t) (E.P p v) := by
  rw [← boundedInd E hp, boundedMul E (indBB hp) (waveBB t), mul_comm,
    boundedMul E (waveBB t) (indBB hp)]

/-- Sharp free-energy windows commute through both physical spectral
averages, with independently chosen input and output projections. -/
theorem wickVertexDyadic_windowAverage_compression (S : Sectors H)
    (ħ wE wSq : ℝ) (T : Op H) {p q : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q) :
    let E := (S.fock ħ).energy
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    let avg (A : Op H) := relativeEntry_countOrderedAverages E Sq wE wSq A
      wickVertexPlateauWindow_integrable
    (E.P p).comp ((avg T).comp (E.P q)) = avg ((E.P p).comp (T.comp (E.P q))) := by
  intro E Sq avg
  unfold avg relativeEntry_countOrderedAverages
  rw [relativeEntry_countAverage_compression _ _ _ _ _ wickVertexPlateauWindow_integrable
    (relativeEntry_countEnergySquare_commutes S hp) (relativeEntry_countEnergySquare_commutes S hq),
    relativeEntry_countAverage_compression _ _ _ _ _ wickVertexPlateauWindow_integrable
      (wickVertexDyadic_windowPhase E hp) (wickVertexDyadic_windowPhase E hq)]

/-- The two-sided compression of a larger upward physical shell is exactly
the smaller operator. The adjoint and both ordered averages obey the same
identity on the original physical observables. -/
theorem wickVertexDyadic_windowCompatibility {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (wE wSq : ℝ) {d D : ℝ} (hd : d ≤ D)
    (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F d u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := E.P (Iic d)
    let avg (X : Op H) := relativeEntry_countOrderedAverages E Sq wE wSq X
      wickVertexPlateauWindow_integrable
    Q.comp (V.comp Q) = U ∧
    Q.comp ((avg (V + V.adjoint)).comp Q) = avg (U + U.adjoint) := by
  intro E Sq Q avg
  have hQ : Q.adjoint = Q := E.symm _ measurableSet_Iic
  have hDU (u : H.E) : E.P (Iic D) (Q u) = Q u :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hd).1 u
  have hUV : Q.comp (V.comp Q) = U := by
    ext v
    apply ext_inner_left ℂ
    intro u
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, hQ, hV, hU]
    unfold wickVertexDyadic_windowForm
    simp only [show (S.fock c.hbar).energy = E from rfl,
      show E.P (Iic d) = Q from rfl, hDU]
  have hAdj : Q.comp (V.adjoint.comp Q) = U.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hUV
    simpa only [ContinuousLinearMap.adjoint_comp, hQ, ContinuousLinearMap.comp_assoc] using h
  refine ⟨hUV, ?_⟩
  change (E.P (Iic d)).comp ((avg (V + V.adjoint)).comp (E.P (Iic d))) = _
  rw [show (E.P (Iic d)).comp ((avg (V + V.adjoint)).comp (E.P (Iic d))) =
      avg (Q.comp ((V + V.adjoint).comp Q)) from
    wickVertexDyadic_windowAverage_compression S c.hbar wE wSq (V + V.adjoint)
      measurableSet_Iic measurableSet_Iic,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hUV, hAdj]

/-- Transfer at radius `w` confines the output of an input window `d`
to the window through `d+w`. -/
theorem wickVertexDyadic_outputWindow (E : Spectrum H) (M : Op H) {w : ℝ}
    (hw : 0 ≤ w)
    (hTransfer : ∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
      (∀ x ∈ p, ∀ y ∈ q, w ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0)
    (d : ℝ) : (E.P (Iic (d+w))).comp (M.comp (E.P (Iic d))) = M.comp (E.P (Iic d)) := by
  have hZero := hTransfer (p := Ioi (d+w)) (q := Iic d) measurableSet_Ioi measurableSet_Iic
    (by
      intro x hx y hy
      change d+w < x at hx
      change y ≤ d at hy
      rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]
      linarith)
  have hInd : ind (Iic (d+w)) + ind (Ioi (d+w)) = (1 : ℝ → ℂ) := by
    ext x
    by_cases hx : x ≤ d+w
    · simp [ind, hx, not_lt.mpr hx]
    · simp [ind, hx, lt_of_not_ge hx]
  ext v
  let u := M (E.P (Iic d) v)
  change E.P (Iic (d+w)) u = u
  have hSplit : E.P (Iic (d+w)) u + E.P (Ioi (d+w)) u = u := by
    rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
      ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioi), hInd, boundedOne]
  have hz : E.P (Ioi (d+w)) u = 0 := DFunLike.congr_fun hZero v
  rwa [hz, add_zero] at hSplit

/-- Once the larger window contains the entire transfer neighbourhood,
the window generators have the same applied operator on the input clip. -/
theorem wickVertexDyadic_windowApplication (E : Spectrum H) (M N : Op H) {d b : ℝ}
    (hdb : d ≤ b)
    (hOut : (E.P (Iic b)).comp (M.comp (E.P (Iic d))) = M.comp (E.P (Iic d)))
    (hComp : (E.P (Iic b)).comp (M.comp (E.P (Iic b))) = N) :
    M.comp (E.P (Iic d)) = N.comp (E.P (Iic d)) := by
  rw [← hComp, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    (wickVertexDyadic_windowAbsorb E hdb).1, hOut]

end QG.Scalar.Fields
