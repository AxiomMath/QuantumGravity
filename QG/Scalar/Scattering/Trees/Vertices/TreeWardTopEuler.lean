import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearSymbol
import QG.Scalar.Scattering.Trees.Vertices.TreeWardTopDelta

/-! Dependence of the evaluated Euler coefficient on its own field slot. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι] {A : Finset ι}

private def connectionSymbol (p : Index → ℂ) (H : CTensor) (a i j : Index) : ℂ :=
  (2 : ℂ)⁻¹ * (wardSign a * (p i * H a j + p j * H a i - p a * H i j))

private theorem ricci_from_connectionSymbol (p : Index → ℂ) (H : CTensor)
    (hs : ∀ i j, H i j = H j i) (i j : Index) :
    (∑ b, (p b * connectionSymbol p H b j i - p j * connectionSymbol p H b b i)) =
      linearRicciSymbol p H i j := by
  simp only [linearRicciSymbol, Matrix.of_apply, flatDivergence, flatTrace, waveSquare,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [connectionSymbol, hs j i]
  ring

omit [DecidableEq ι] in
private theorem TopDelta.smul {M : Type} [AddMonoid M] [DistribSMul ℂ M]
    {f' f : Finset ι → M} {df : M} (s : ℂ) (hf : TopDelta A f' f df) :
    TopDelta A (fun B => s • f' B) (fun B => s • f B) (s • df) :=
  hf.map (s • ·) (smul_add s)

private theorem TopDelta.christoffelStep (hA : A.Nonempty)
    {d : Finset ι → Index → ℂ} (hd : ∀ i, d ∅ i = 0)
    {g' g h' h : JetTensor ι ℂ} {dg dh : CTensor}
    (hG : TopDelta A g' g dg) (hH : TopDelta A h' h dh) (hh : h ∅ = metricEta)
    (a i j : Index) :
    TopDelta A (jetChristoffel (2 : ℂ)⁻¹ d g' h' a i j)
      (jetChristoffel (2 : ℂ)⁻¹ d g h a i j) (connectionSymbol (d A) dg a i j) := by
  have hr (b : Index) :=
    (((hG.entry b j).jetD (d := d) i).add ((hG.entry b i).jetD (d := d) j)).sub
      ((hG.entry i j).jetD (d := d) b)
  have hf (b : Index) := (hH.entry a b).jetMul hA (hr b)
  have hs := (TopDelta.sum Finset.univ (fun b _ => hf b)).smul ((2 : ℂ)⁻¹)
  simpa only [TopDelta, AgreeBelow, Scattering.jetChristoffel, Scattering.jetD, hd, zero_mul, add_zero, sub_zero, mul_zero, hh,
    metricEta_apply_sign, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    smul_eq_mul, connectionSymbol] using hs

private theorem TopDelta.ricciStep (hA : A.Nonempty)
    {d : Finset ι → Index → ℂ}
    {Γ' Γ : Index → Index → Index → Finset ι → ℂ} {dg : CTensor}
    (hΓ : ∀ a i j, TopDelta A (Γ' a i j) (Γ a i j) (connectionSymbol (d A) dg a i j))
    (h0 : ∀ a i j, Γ a i j ∅ = 0) (hs : ∀ i j, dg i j = dg j i) :
    TopDelta A (jetRicci d Γ') (jetRicci d Γ) (linearRicciSymbol (d A) dg) := by
  apply TopDelta.matrix
  intro i j
  have hterm (b l : Index) := ((hΓ b b l).jetMul hA (hΓ l j i)).sub
    ((hΓ b j l).jetMul hA (hΓ l b i))
  have hsum (b : Index) := TopDelta.sum Finset.univ (fun l _ => hterm b l)
  have he (b : Index) := (((hΓ b j i).jetD (d := d) b).sub ((hΓ b b i).jetD (d := d) j)).add (hsum b)
  have hf := TopDelta.sum Finset.univ (fun b _ => he b)
  simpa only [jetRicci, Matrix.of_apply, h0, zero_mul, mul_zero, add_zero, sub_zero,
    Finset.sum_const_zero, ricci_from_connectionSymbol _ dg hs] using hf

private theorem TopDelta.gradientStep (hA : A.Nonempty)
    {d : Finset ι → Index → ℂ} (hd : ∀ i, d ∅ i = 0)
    {φ' φ : Finset ι → ℂ} {dp : ℂ} (hφ : TopDelta A φ' φ dp) :
    TopDelta A (jetGradProduct d φ') (jetGradProduct d φ) 0 := by
  apply TopDelta.matrix
  intro i j
  have h := (hφ.jetD (d := d) i).jetMul hA (hφ.jetD (d := d) j)
  simpa only [jetGradProduct, Matrix.of_apply, Matrix.zero_apply, Scattering.jetD, hd, zero_mul, mul_zero,
    add_zero] using h

private theorem TopDelta.boxStep (hA : A.Nonempty)
    {d : Finset ι → Index → ℂ} (hd : ∀ i, d ∅ i = 0)
    {Γ' Γ : Index → Index → Index → Finset ι → ℂ} {dΓ : Index → Index → Index → ℂ}
    {h' h : JetTensor ι ℂ} {dh : CTensor} {φ' φ : Finset ι → ℂ} {dp : ℂ}
    (hh : TopDelta A h' h dh) (h0 : h ∅ = metricEta)
    (hΓ : ∀ a i j, TopDelta A (Γ' a i j) (Γ a i j) (dΓ a i j))
    (hg : ∀ a i j, Γ a i j ∅ = 0) (hφ : TopDelta A φ' φ dp) :
    TopDelta A (jetBox d h' Γ' φ') (jetBox d h Γ φ) (waveSquare (d A) * dp) := by
  have ho (i j : Index) := ((hφ.jetD (d := d) j).jetD (d := d) i).sub
    (TopDelta.sum Finset.univ (fun a _ => (hΓ a i j).jetMul hA (hφ.jetD (d := d) a)))
  have ht (i j : Index) := (hh.entry i j).jetMul hA (ho i j)
  have hs := TopDelta.sum Finset.univ (fun i _ =>
    TopDelta.sum Finset.univ (fun j _ => ht i j))
  have he : (∑ i, wardSign i * (d A i * (d A i * dp))) = waveSquare (d A) * dp := by
    simp only [waveSquare, Finset.sum_mul, mul_assoc]
  simpa only [TopDelta, AgreeBelow, Scattering.jetBox, wardJetMul_empty, Scattering.jetD, hd, hg, zero_mul, mul_zero, add_zero, sub_zero, h0,
    Finset.sum_const_zero, contract_metricEta, he] using hs

private theorem TopDelta.traceStep (hA : A.Nonempty)
    {h' h R' R : JetTensor ι ℂ} {dh dR : CTensor}
    (hh : TopDelta A h' h dh) (h0 : h ∅ = metricEta)
    (hR : TopDelta A R' R dR) (hR₀ : R ∅ = 0) :
    TopDelta A (jetTrace h' R') (jetTrace h R) (flatTrace dR) := by
  have ht (i j : Index) := (hh.entry i j).jetMul hA (hR.entry i j)
  have hs := TopDelta.sum Finset.univ (fun i _ =>
    TopDelta.sum Finset.univ (fun j _ => ht i j))
  have he : (∑ i, ∑ j, (metricEta : CTensor) i j * dR i j) = flatTrace dR :=
    contract_metricEta dR
  simpa only [TopDelta, AgreeBelow, Scattering.jetTrace, h0, hR₀, Matrix.zero_apply, mul_zero, add_zero, he] using hs

private theorem TopDelta.traceAdjust (hA : A.Nonempty)
    {g' g h' h R' R : JetTensor ι ℂ} {dg dh dR : CTensor}
    (hg : TopDelta A g' g dg) (hg₀ : g ∅ = metricEta)
    (hh : TopDelta A h' h dh) (hh₀ : h ∅ = metricEta)
    (hR : TopDelta A R' R dR) (hR₀ : R ∅ = 0) :
    TopDelta A (jetTraceAdjust (2 : ℂ)⁻¹ g' h' R') (jetTraceAdjust (2 : ℂ)⁻¹ g h R)
      (flatTraceReverse dR) := by
  have ht := (hh.traceStep hA hh₀ hR hR₀).smul ((2 : ℂ)⁻¹)
  have he := hR.sub (ht.jetMatrixScale hA hg)
  simpa only [TopDelta, AgreeBelow, Scattering.jetTraceAdjust, smul_eq_mul, Scattering.jetTrace, wardJetMul_empty, hR₀, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_smul, zero_add, hg₀, flatTraceReverse] using he

private theorem TopDelta.euler (hA : A.Nonempty)
    {g' g h' h R' R T' T : JetTensor ι ℂ} {dg dh dR : CTensor} {v' v b' b : Finset ι → ℂ}
    {dv db vertex α : ℂ}
    (hg : TopDelta A g' g dg) (hg₀ : g ∅ = metricEta)
    (hh : TopDelta A h' h dh) (hh₀ : h ∅ = metricEta)
    (hR : TopDelta A R' R dR) (hR₀ : R ∅ = 0)
    (hT : TopDelta A T' T 0) (hT₀ : T ∅ = 0)
    (hv : TopDelta A v' v dv) (hv₀ : v ∅ = 1)
    (hb : TopDelta A b' b db) (hb₀ : b ∅ = 0) :
    TopDelta A (jetEuler vertex α (2 : ℂ)⁻¹ g' h' R' T' v' b')
      (jetEuler vertex α (2 : ℂ)⁻¹ g h R T v b)
      ((-vertex * α) • flatRaise (flatTraceReverse dR), db) := by
  let J := fun B =>
    -α • jetTraceAdjust (2 : ℂ)⁻¹ g h R B + (2 : ℂ)⁻¹ • jetTraceAdjust (2 : ℂ)⁻¹ g h T B
  let J' := fun B =>
    -α • jetTraceAdjust (2 : ℂ)⁻¹ g' h' R' B + (2 : ℂ)⁻¹ • jetTraceAdjust (2 : ℂ)⁻¹ g' h' T' B
  have hJ₀ : J ∅ = 0 := by
    simp [J, jetTraceAdjust, wardJetMatrixScale_empty, Scattering.jetTrace, wardJetMul_empty, hR₀, hT₀]
  have hJ : TopDelta A J' J (-α • flatTraceReverse dR + (2 : ℂ)⁻¹ • flatTraceReverse 0) :=
    ((hg.traceAdjust hA hg₀ hh hh₀ hR hR₀).smul (-α)).add
      ((hg.traceAdjust hA hg₀ hh hh₀ hT hT₀).smul ((2 : ℂ)⁻¹))
  have hmatrix := hv.jetMatrixScale hA (((hh.jetMatrixMul hA hJ).jetMatrixMul hA hh).smul vertex)
  have hmatrix' : TopDelta A
      (Scattering.jetMatrixScale v' (fun B => vertex • Scattering.jetMatrixMul (Scattering.jetMatrixMul h' J') h' B))
      (Scattering.jetMatrixScale v (fun B => vertex • Scattering.jetMatrixMul (Scattering.jetMatrixMul h J) h B))
      ((-vertex * α) • flatRaise (flatTraceReverse dR)) := by
    have he : vertex • ((metricEta : CTensor) * (-α • flatTraceReverse dR) * metricEta) =
        (-vertex * α) • flatRaise (flatTraceReverse dR) := by
      simp only [flatRaise, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_neg, neg_mul]
    rw [← he]
    simpa only [hJ₀, wardJetMatrixMul_empty, hh₀, flatTraceReverse, flatTrace,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_smul, sub_zero, smul_zero,
      add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul, hv₀, one_smul] using hmatrix
  have hscalar : TopDelta A (Scattering.jetMul v' b') (Scattering.jetMul v b) db := by
    simpa only [hv₀, hb₀, one_mul, mul_zero, add_zero] using hv.jetMul hA hb
  exact ⟨fun B hB => Prod.ext (hmatrix'.1 B hB) (hscalar.1 B hB),
    Prod.ext hmatrix'.2 hscalar.2⟩

set_option maxHeartbeats 500000 in
theorem jetEulerAt_topDelta (hA : A.Nonempty) (vertex α : ℂ) (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (u' u : Finset ι → Mode) (hu₀ : u ∅ = 0) (du : Mode)
    (hu : TopDelta A u' u du) (hs : ∀ i j, du.1 i j = du.1 j i) :
    TopDelta A (jetEulerAt vertex α (2 : ℂ)⁻¹ 1 d u') (jetEulerAt vertex α (2 : ℂ)⁻¹ 1 d u)
      ((-vertex * α) • flatRaise (flatTraceReverse (linearRicciSymbol (d A) (vertex • du.1))),
        waveSquare (d A) * du.2) := by
  let g := jetMetric vertex u
  let g' := jetMetric vertex u'
  let h := inverseMetricJet g
  let h' := inverseMetricJet g'
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let Γ' := jetChristoffel (2 : ℂ)⁻¹ d g' h'
  let φ := fun B => (u B).2
  let φ' := fun B => (u' B).2
  have hg : TopDelta A g' g (vertex • du.1) := by
    constructor
    · intro B hB
      simp only [g', g, jetMetric, hu.1 B hB]
    · simp only [g', g, jetMetric, hu.2, Prod.fst_add, smul_add, add_assoc]
  have hg₀ : g ∅ = metricEta := by simp [g, jetMetric, hu₀]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty _
  have hh : TopDelta A h' h (h' A - h A) := hg.1.inverseMetric.delta
  have hΓ₀ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  have hΓ (a i j : Index) := hg.christoffelStep hA hd hh hh₀ a i j
  have hR := TopDelta.ricciStep hA hΓ hΓ₀ (fun i j => congrArg (vertex • ·) (hs i j))
  have hR₀ := jetRicci_flat_empty d hd Γ hΓ₀
  have hφ : TopDelta A φ' φ du.2 := hu.map (fun U : Mode => U.2) (fun _ _ => rfl)
  have hT := hφ.gradientStep hA hd
  have hT₀ := jetGradProduct_flat_empty d hd φ
  have hb := hh.boxStep hA hd hh₀ hΓ hΓ₀ hφ
  have hb₀ := jetBox_flat_empty d hd h Γ φ
  have hv := ((hg.1.metricDeterminant).volume ((2 : ℂ)⁻¹)).delta
  have hv₀ := volumeFactorJetWithHalf_empty (2 : ℂ)⁻¹ (metricDeterminantJet g)
  have he := hg.euler (vertex := vertex) (α := α) hA hg₀ hh hh₀ hR hR₀ hT hT₀ hv hv₀ hb hb₀
  simpa only [TopDelta, AgreeBelow, jetEulerAt, one_smul, one_mul] using he

set_option maxHeartbeats 500000 in
/-- The stationary density's dependence on a field at the same subset is
the flat curvature divergence. In particular it vanishes at zero transfer. -/
theorem jetLagrangianAt_topDelta (hA : A.Nonempty) (vertex α : ℂ) (d : Finset ι → Index → ℂ)
    (hd : ∀ i, d ∅ i = 0) (u' u : Finset ι → Mode) (du : Mode)
    (hu : TopDelta A u' u du) (hs : ∀ i j, du.1 i j = du.1 j i) :
    TopDelta A (jetLagrangianAt vertex α (2 : ℂ)⁻¹ 1 d u')
      (jetLagrangianAt vertex α (2 : ℂ)⁻¹ 1 d u)
      (α * flatTrace (linearRicciSymbol (d A) (vertex • du.1))) := by
  let g := jetMetric vertex u
  let g' := jetMetric vertex u'
  let h := inverseMetricJet g
  let h' := inverseMetricJet g'
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ := fun B => (u B).2
  let φ' := fun B => (u' B).2
  have hg : TopDelta A g' g (vertex • du.1) := by
    constructor
    · intro B hB
      simp only [g', g, jetMetric, hu.1 B hB]
    · simp only [g', g, jetMetric, hu.2, Prod.fst_add, smul_add, add_assoc]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty _
  have hh : TopDelta A h' h (h' A - h A) := hg.1.inverseMetric.delta
  have hΓ₀ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  have hΓ (a i j : Index) := hg.christoffelStep hA hd hh hh₀ a i j
  have hR := TopDelta.ricciStep hA hΓ hΓ₀ (fun i j => congrArg (vertex • ·) (hs i j))
  have hφ : TopDelta A φ' φ du.2 := hu.map (fun U : Mode => U.2) (fun _ _ => rfl)
  have hT := hφ.gradientStep hA hd
  let R := fun B => α • jetRicci d Γ B - (2 : ℂ)⁻¹ • jetGradProduct d φ B
  let R' := fun B =>
    α • jetRicci d (jetChristoffel (2 : ℂ)⁻¹ d g' h') B - (2 : ℂ)⁻¹ • jetGradProduct d φ' B
  have hR₀ : R ∅ = 0 := by
    simp only [R, jetRicci_flat_empty d hd Γ hΓ₀, jetGradProduct_flat_empty d hd φ, smul_zero, sub_zero]
  have hcurv := (hR.smul α).sub (hT.smul ((2 : ℂ)⁻¹))
  have htrace : TopDelta A (jetTrace h' R') (jetTrace h R)
      (α * flatTrace (linearRicciSymbol (d A) (vertex • du.1))) := by
    simpa only [smul_zero, sub_zero, flatTrace_smul] using hh.traceStep hA hh₀ hcurv hR₀
  have htrace₀ : jetTrace h R ∅ = 0 := by
    simp only [jetTrace, wardJetMul_empty, hR₀, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  have hv := ((hg.1.metricDeterminant).volume ((2 : ℂ)⁻¹)).delta
  have he := hv.jetMul hA htrace
  simpa only [TopDelta, AgreeBelow, jetLagrangianAt, jetLagrangian, one_smul,
    htrace₀, mul_zero, add_zero, volumeFactorJetWithHalf_empty, one_mul] using he

end QG.Scalar.Scattering
