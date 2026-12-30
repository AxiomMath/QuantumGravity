import QG.Scalar.Scattering.Trees.Vertices.JetAction

/-! A finite evaluator for the canonical recursive tree. Its parameters are
ordinary scalar data over a commutative ring. -/

open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

abbrev JetMode (K : Type) := Matrix Index Index K × K

def jetMetric (vertex : K) (u : Finset ι → JetMode K) (A : Finset ι) : Matrix Index Index K :=
  (if A = ∅ then metricEta else 0) + vertex • (u A).1

/-- The scalar `phaseSquare` is 1 when the derivative inputs already include
the imaginary unit. It is −1 for real, covariant momentum inputs. -/
def jetEulerAt (vertex curvatureScale half phaseSquare : K)
    (d : Finset ι → Index → K) (u : Finset ι → JetMode K) (A : Finset ι) : JetMode K :=
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  let Γ := jetChristoffel half d g h
  let φ := fun B => (u B).2
  jetEuler vertex curvatureScale half g h
    (fun B => phaseSquare • jetRicci d Γ B)
    (fun B => phaseSquare • jetGradProduct d φ B)
    (volumeFactorJetWithHalf half (metricDeterminantJet g))
    (fun B => phaseSquare * jetBox d h Γ φ B) A

def jetLagrangianAt (vertex curvatureScale half phaseSquare : K)
    (d : Finset ι → Index → K) (u : Finset ι → JetMode K) (A : Finset ι) : K :=
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  let Γ := jetChristoffel half d g h
  let φ := fun B => (u B).2
  jetLagrangian curvatureScale half h
    (fun B => phaseSquare • jetRicci d Γ B)
    (fun B => phaseSquare • jetGradProduct d φ B)
    (volumeFactorJetWithHalf half (metricDeterminantJet g)) A

def jetDeDonder (half weight : K) (u : JetMode K) : JetMode K :=
  let η : Matrix Index Index K := metricEta
  let trace := ∑ i, ∑ j, η i j * u.1 i j
  weight • (η * u.1 * η - (half * trace) • η, u.2)

variable [Fintype ι]

def jetSeed (u : ι → JetMode K) (A : Finset ι) : JetMode K :=
  ∑ i, if A = {i} then u i else 0

def jetPartialTree (vertex curvatureScale half phaseSquare : K) (d : Finset ι → Index → K)
    (w : Finset ι → K) (u : ι → JetMode K) : ℕ → Finset ι → JetMode K
  | 0 => jetSeed u
  | j + 1 => fun A =>
    let U := jetPartialTree vertex curvatureScale half phaseSquare d w u j
    U A + if A.card = j + 2 then jetDeDonder half (w A)
      (jetEulerAt vertex curvatureScale half phaseSquare d U A) else 0

def jetTree (vertex curvatureScale half phaseSquare : K) (d : Finset ι → Index → K)
    (w : Finset ι → K) (u : ι → JetMode K) : K :=
  jetLagrangianAt vertex curvatureScale half phaseSquare d
    (jetPartialTree vertex curvatureScale half phaseSquare d w u (Fintype.card ι - 3))
    Finset.univ

noncomputable section

omit [DecidableEq ι] in
private theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (ι → ℝ) → Four → E} {X : Four}
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (0, X)) :
    ContDiffAt ℝ ∞ (fun t => F t X) 0 :=
  hF.comp (f := fun t : ι → ℝ => (t, X)) 0 (contDiffAt_id.prodMk contDiffAt_const)

private theorem smooth_wave_origin (k : ι → Four) (B : Finset ι) (u : Mode) :
    ContDiffAt ℝ ∞ (fun t => insertWave k B u t 0) 0 :=
  smooth_insertWave B contDiffAt_const contDiffAt_const contDiffAt_id contDiffAt_const

private theorem coefficient_wave_origin (k : ι → Four) (A B : Finset ι) (u : Mode) :
    coefficient A (fun t => insertWave k B u t 0) = if A = B then u else 0 := by
  simpa only [insertWave, show cis (minkowski (∑ i ∈ B, k i) 0) = 1 by
    simp [cis, minkowski], one_smul] using coefficient_monomial A B u

private theorem plane_mode_projection (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (L : Mode →L[ℝ] ℂ) (hL : ∀ z v, L (z • v) = z * L v) :
    HasPlaneCoefficients k (fun t X => L (partialTree c k u j t X))
      (fun A => L (coefficient A (fun t => partialTree c k u j t 0))) := by
  have h X := smooth_partialTree_space c k u j X
  refine ⟨fun X => L.contDiff.contDiffAt.comp _ (h X), fun A X => ?_⟩
  calc
    _ = L (coefficient A (fun t => partialTree c k u j t X)) :=
      coefficient_clm L A (smooth_slice (h X))
    _ = _ := by rw [partialTree_phase, hL]; rfl

private theorem partialTree_plane_scalar (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) :
    HasPlaneCoefficients k (fun t X => (partialTree c k u j t X).2)
      (fun A => (coefficient A (fun t => partialTree c k u j t 0)).2) :=
  plane_mode_projection c k u j (ContinuousLinearMap.snd ℝ CTensor ℂ) (fun _ _ => rfl)

private theorem partialTree_plane_metric (c : Constants) (k : ι → Four) (u : ι → Mode) (n : ℕ)
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => tensorMetric c (partialTree c k u n t) X i j)
      (fun A => jetMetric (c.vertex : ℂ) (fun B => coefficient B (fun t => partialTree c k u n t 0))
        A i j) := by
  let L : Mode →L[ℝ] ℂ :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ CTensor ℂ)
  have hL : ∀ z v, L (z • v) = z * L v := fun _ _ => rfl
  have h := (HasPlaneCoefficients.const k (eta i j)).add
    ((plane_mode_projection c k u n L hL).scale (c.vertex : ℂ))
  convert h using 1
  · funext t X
    simp only [tensorMetric, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul]
  · funext A
    simp only [jetMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap',
      Matrix.entryLinearMap_apply]
    split <;> rfl

private theorem smooth_partialTree_metric (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (X : Four) :
    ContDiffAt ℝ ∞ (Function.uncurry fun t => tensorMetric c (partialTree c k u j t)) (0, X) :=
  contDiffAt_const.add ((smooth_partialTree_space c k u j X).fst.const_smul c.vertex)

private theorem partialTree_metric_zero (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (X : Four) : tensorMetric c (partialTree c k u j 0) X = eta := by
  simp [tensorMetric, partialTree_zero]

private theorem partialTree_euler_jet (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (A : Finset ι) :
    coefficient A (euler c ∘ partialTree c k u j) =
      jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) (fun B => coefficient B (fun t => partialTree c k u j t 0)) A := by
  simp only [jetEulerAt, one_smul, one_mul]
  rw [← show volumeFactorJet (metricDeterminantJet (jetMetric (c.vertex : ℂ)
      (fun B => coefficient B (fun t => partialTree c k u j t 0)))) =
    volumeFactorJetWithHalf (2 : ℂ)⁻¹ _ from rfl]
  exact coefficient_euler_of_plane c (smooth_partialTree_space c k u j 0)
      (partialTree_zero c k u j 0) (smooth_partialTree_metric c k u j)
      (partialTree_metric_zero c k u j) (partialTree_plane_metric c k u j)
      (partialTree_plane_scalar c k u j) A

private theorem deDonder_jet (p : ℝ) (u : Mode) :
    deDonder p u = jetDeDonder (2 : ℂ)⁻¹ ((p⁻¹ : ℝ) : ℂ) u := by
  simp only [deDonder, jetDeDonder, traceWith, ← Complex.coe_smul, div_eq_inv_mul]
  rfl

theorem coefficient_partialTree_jet (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (A : Finset ι) :
    coefficient A (fun t => partialTree c k u j t 0) =
      jetPartialTree (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) (fun B => ((squareMass k B)⁻¹ : ℝ)) u j A := by
  induction j generalizing A with
  | zero =>
    simp only [partialTree, jetPartialTree, jetSeed]
    rw [coefficient_sum A Finset.univ _ (fun i _ => smooth_wave_origin k {i} (u i))]
    exact Finset.sum_congr rfl fun i _ => coefficient_wave_origin k A {i} (u i)
  | succ j ih =>
    let S := (Finset.univ : Finset ι).powersetCard (j + 2)
    let b (B : Finset ι) := deDonder (squareMass k B) (coefficient B (euler c ∘ partialTree c k u j))
    change coefficient A (fun t => partialTree c k u j t 0 +
      ∑ B ∈ S, insertWave k B (b B) t 0) = _
    rw [coefficient_add A (smooth_slice (smooth_partialTree_space c k u j 0))
        (ContDiffAt.sum fun B _ => smooth_wave_origin k B (b B)),
      coefficient_sum A S _ (fun B _ => smooth_wave_origin k B (b B))]
    simp_rw [coefficient_wave_origin]
    rw [show (∑ B ∈ S, if A = B then b B else 0) = if A ∈ S then b A else 0 by
      simp only [eq_comm (a := A), Finset.sum_ite_eq']]
    rw [ih A, jetPartialTree]
    have hAU : A ∈ S ↔ A.card = j + 2 := by simp [S]
    rw [if_congr hAU rfl rfl]
    congr 1
    dsimp only [b]
    rw [deDonder_jet, partialTree_euler_jet]
    rw [show (fun B => coefficient B (fun t => partialTree c k u j t 0)) =
      jetPartialTree (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) (fun B => ((squareMass k B)⁻¹ : ℝ)) u j from funext ih]

/-- Exact identification with the canonical mixed partial of the recursive action. -/
theorem tree_eq_jetTree (c : Constants) (k : ι → Four) (u : ι → Mode) :
    tree c k u = jetTree (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) (fun B => ((squareMass k B)⁻¹ : ℝ)) u := by
  let j := Fintype.card ι - 3
  have hw := coefficient_lagrangian_of_plane c (smooth_partialTree_metric c k u j)
      (partialTree_metric_zero c k u j) (partialTree_plane_metric c k u j)
      (partialTree_plane_scalar c k u j) Finset.univ
  change coefficient Finset.univ (lagrangian c ∘ partialTree c k u j) = _
  have hdata : (fun B => coefficient B (fun t => partialTree c k u j t 0)) =
      jetPartialTree (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) (fun B => ((squareMass k B)⁻¹ : ℝ)) u j :=
    funext (coefficient_partialTree_jet c k u j)
  unfold jetTree
  rw [← hdata]
  simp only [jetLagrangianAt, one_smul]
  rw [← show volumeFactorJet (metricDeterminantJet (jetMetric (c.vertex : ℂ)
      (fun B => coefficient B (fun t => partialTree c k u j t 0)))) =
    volumeFactorJetWithHalf (2 : ℂ)⁻¹ _ from rfl]
  exact hw

end

end QG.Scalar.Scattering
