import QG.Scalar.Fields.Peierls.WaitCompactVelocityJets
import QG.Scalar.Fields.Peierls.WaitAuxiliaryChartLegendre
import QG.Scalar.Fields.Peierls.WaitMomentumParameterJets

/-! First jets of the actual compact ADM defect densities. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Geometry.SpatialSimilarity QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet
open private add sub mul sum const det coordinate coordinate_smooth
  from QG.Scalar.Fields.Peierls.WaitEulerParameterJets
open private invSpatialEntry from QG.Scalar.Fields.Peierls.WaitMomentumParameterJets
open private sameTangent_congr from QG.Scalar.Fields.Peierls.WaitLegendreMomentum
open private dot3_tangent from QG.Scalar.Fields.Peierls.WaitLegendreResidualJets

set_option maxHeartbeats 2400000

private abbrev Param := ℝ × ScalarModel.Four

private theorem sliceCoordinate_eq {O : Set Param} (hO : IsOpen O) {F : Param → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) (i : Axis) {q : Param} (hq : q ∈ O) :
    d4 (fun x => F (q.1,x)) i.succ q.2 =
      partialD (fun r => F (q.1,(q.2.1,r))) i q.2.2 := by
  have hs : ContDiffAt ℝ ∞ (fun x : ScalarModel.Four => F (q.1,x)) q.2 :=
    (hF.contDiffAt (hO.mem_nhds hq)).comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact d4_space (hs.differentiableAt (by simp)) i

private theorem slicePartial_smooth {O : Set Param} (hO : IsOpen O) {F : Param → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) (i : Axis) :
    ContDiffOn ℝ ∞ (fun q : Param => partialD (fun r => F (q.1,(q.2.1,r))) i q.2.2) O :=
  (coordinate_smooth hO hF i.succ).congr fun _ hq => (sliceCoordinate_eq hO hF i hq).symm

/-- Replacing the two canonical momenta by geometric Legendre momenta
with the same first jets gives the same first jet of the compact defect
density. The momentum-rate slot can likewise be replaced by the
time derivative of the geometric tensor momentum. -/
theorem sameTangent_compactDefectDensity (c : Constants)
    {O : Set Param} (hO : IsOpen O)
    {z : ℝ → ℝ → Fields} {p : ℝ → ℝ → Potentials}
    {N : Param → ℝ} {V : Axis → Param → ℝ} {Q : Param → Mat3} {π : Param → ℝ}
    {R : ℝ → ℝ → Space3 → Direction} (b : TestAux) :
    let H (q : Param) := (z q.1 q.2.1).metric c (p q.1 q.2.1) q.2.2
    let P (q : Param) := (z q.1 q.2.1).momentum c (p q.1 q.2.1) q.2.2
    let Φ (q : Param) := (z q.1 q.2.1).phi q.2.2
    let pScalar (q : Param) := (z q.1 q.2.1).pi q.2.2
    let L (s t : ℝ) (r : Space3) := N (s,(t,r))
    let X (s t : ℝ) (i : Axis) (r : Space3) := V i (s,(t,r))
    let Z (s t : ℝ) := fieldsWithMomenta c (z s t) (p s t) (fun r => Q (s,(t,r)))
      (fun r => π (s,(t,r)))
    let T (s t : ℝ) (r : Space3) : Direction :=
      ⟨0, Matrix.of (fun i j => d4 (fun q => Q (s,q) i j) 0 (t,r)), 0, 0⟩
    (∀ i j, ContDiffOn ℝ ∞ (fun q => H q i j) O) →
    ContDiffOn ℝ ∞ Φ O → ContDiffOn ℝ ∞ N O → (∀ i, ContDiffOn ℝ ∞ (V i) O) →
    (∀ q ∈ O, 0 < (H q).det) →
    (∀ i j, SameParameterTangent O (fun q => P q i j) (fun q => Q q i j)) →
    SameParameterTangent O pScalar π →
    (∀ i j, SameParameterTangent O (fun q => (R q.1 q.2.1 q.2.2).momentum i j)
      (fun q => (T q.1 q.2.1 q.2.2).momentum i j)) →
    SameParameterTangent O
      (fun q => compactAuxiliaryDefectDensity c (z q.1 q.2.1) (p q.1 q.2.1)
        (L q.1 q.2.1) (X q.1 q.2.1) (R q.1 q.2.1) b q.2.2)
      (fun q => compactAuxiliaryDefectDensity c (Z q.1 q.2.1) (p q.1 q.2.1)
        (L q.1 q.2.1) (X q.1 q.2.1) (T q.1 q.2.1) b q.2.2) := by
  intro H P Φ pScalar L X Z T hH hΦ hN hV hPos hP hπ hRate
  let g (s t : ℝ) : Metric3 := (z s t).metric c (p s t)
  let B (q : Param) := (H q)⁻¹
  let vol (q : Param) := Real.sqrt (H q).det
  let a (q : Param) (i : Axis) := partialD ((z q.1 q.2.1).phi) i q.2.2
  let Γ (q : Param) := gamma3 (g q.1 q.2.1) q.2.2
  let Ric (q : Param) := Matrix.of (ricci3 (g q.1 q.2.1) q.2.2)
  let Sc (q : Param) := scalar3 (g q.1 q.2.1) q.2.2
  let Hess (q : Param) := CurvatureChange.hessian (g q.1 q.2.1) (L q.1 q.2.1) q.2.2
  have hHt (i j : Axis) := SameParameterTangent.refl hO (hH i j)
  have hB (i j : Axis) : ContDiffOn ℝ ∞ (fun q => B q i j) O :=
    (invSpatialEntry hHt hPos hPos i j).left
  have hv : ContDiffOn ℝ ∞ vol O := (det hHt).left.sqrt fun q hq => (hPos q hq).ne'
  have hv₀ (q : Param) (hq : q ∈ O) : vol q ≠ 0 := (Real.sqrt_pos.mpr (hPos q hq)).ne'
  have ha (i : Axis) : ContDiffOn ℝ ∞ (fun q => a q i) O := slicePartial_smooth hO hΦ i
  have hΓ (k i j : Axis) : ContDiffOn ℝ ∞ (fun q => Γ q k i j) O := by
    unfold Γ gamma3
    exact (ContDiffOn.sum fun l _ => (hB k l).mul
      (((slicePartial_smooth hO (hH l j) i).add (slicePartial_smooth hO (hH l i) j)).sub
        (slicePartial_smooth hO (hH i j) l))).div_const 2
  have hRic (i j : Axis) : ContDiffOn ℝ ∞ (fun q => Ric q i j) O := by
    simp only [Ric, Matrix.of_apply, ricci3]
    exact ContDiffOn.sum fun k _ =>
      (((slicePartial_smooth hO (hΓ k i j) k).sub (slicePartial_smooth hO (hΓ k i k) j)).add
        (ContDiffOn.sum fun l _ => ((hΓ k k l).mul (hΓ l i j)).sub ((hΓ k j l).mul (hΓ l i k))))
  have hSc : ContDiffOn ℝ ∞ Sc O :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hB i j).mul (hRic i j)
  have hHess (i j : Axis) : ContDiffOn ℝ ∞ (fun q => Hess q i j) O := by
    simp only [Hess, CurvatureChange.hessian, Matrix.of_apply, covHess]
    exact (slicePartial_smooth hO (slicePartial_smooth hO hN j) i).sub
      (ContDiffOn.sum fun k _ => (hΓ k i j).mul (slicePartial_smooth hO hN k))
  have hRaised {A : Param → Mat3} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q => A q i j) O)
      (i j : Axis) : ContDiffOn ℝ ∞ (fun q => raised (B q) (A q) i j) O := by
    simp only [raised, Matrix.of_apply]
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ((hB i k).mul (hB j l)).mul (hA k l)
  have hDot : ContDiffOn ℝ ∞ (fun q => dot3 (B q) (Hess q)) O :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hB i j).mul (hHess i j)
  let F (q : Param) := (vol q / c.gamma) • CurvatureChange.load (g q.1 q.2.1) (L q.1 q.2.1) q.2.2
  have hF (i j : Axis) : ContDiffOn ℝ ∞ (fun q => F q i j) O := by
    simp only [F, CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hv.div_const _).mul ((hN.mul
      ((hRaised hRic i j).sub ((hSc.div_const 2).mul (hB i j)))).add
      ((hDot.mul (hB i j)).sub (hRaised hHess i j)))
  let C (q : Param) := -(vol q / c.gamma * Sc q) +
    vol q / 2 * ∑ i, ∑ j, B q i j * a q i * a q j
  have hC : ContDiffOn ℝ ∞ C O :=
    ((hv.div_const _).mul hSc).neg.add ((hv.div_const 2).mul
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hB i j).mul (ha i)).mul (ha j)))
  have hVcoord (i k : Axis) (q : Param) (hq : q ∈ O) :=
    sliceCoordinate_eq hO (hV i) k hq
  have hPcoord (i j k : Axis) (q : Param) (hq : q ∈ O) :=
    sliceCoordinate_eq hO (hP i j).left k hq
  have hQcoord (i j k : Axis) (q : Param) (hq : q ∈ O) :=
    sliceCoordinate_eq hO (hP i j).right k hq
  have hCon : SameParameterTangent O
      (fun q => scalarResidual c (z q.1 q.2.1) (p q.1 q.2.1) q.2.2)
      (fun q => scalarResidual c (Z q.1 q.2.1) (p q.1 q.2.1) q.2.2) := by
    refine sameTangent_congr hO (sameTangent_scalarConstraint hO c.gamma hH hv hv₀ hC hP hπ) ?_ ?_
    · intro q _
      unfold scalarResidual square C Sc a B vol H P pScalar g
      ring
    · intro q _
      simp only [scalarResidual, Z, fieldsWithMomenta_momentum, fieldsWithMomenta_metric,
        square, C, Sc, a, B, vol, H, g]
      change c.gamma / vol q * (dot3 (Q q) (H q * Q q * H q) -
        (dot3 (H q) (Q q)) ^ 2 / 2) - vol q / c.gamma * Sc q +
        (π q) ^ 2 / (2 * vol q) + vol q / 2 * (∑ i, ∑ j, B q i j * a q i * a q j) = _
      unfold Sc a B vol H g
      ring
  have hShift (i : Axis) : SameParameterTangent O
      (fun q => momentumResidual c (z q.1 q.2.1) (p q.1 q.2.1) q.2.2 i)
      (fun q => momentumResidual c (Z q.1 q.2.1) (p q.1 q.2.1) q.2.2 i) := by
    refine sameTangent_congr hO (sameTangent_momentumConstraint hO hH hΓ ha hP hπ i) ?_ ?_
    · intro q hq
      simp only [momentumResidual, hPcoord _ _ _ q hq, P, pScalar, H, Γ, a, g]
    · intro q hq
      simp only [momentumResidual, Z, fieldsWithMomenta_momentum, fieldsWithMomenta_metric,
        hQcoord _ _ _ q hq, H, Γ, a, g]
      rfl
  have hGen (i j : Axis) : SameParameterTangent O
      (fun q => (generator c (z q.1 q.2.1) (p q.1 q.2.1) (L q.1 q.2.1) (X q.1 q.2.1) q.2.2).momentum i j)
      (fun q => (generator c (Z q.1 q.2.1) (p q.1 q.2.1) (L q.1 q.2.1) (X q.1 q.2.1) q.2.2).momentum i j) := by
    refine sameTangent_congr hO
      (sub (sameTangent_momentumLie hO hV hP i j)
        (add (SameParameterTangent.refl hO (hF i j))
          (mul (SameParameterTangent.refl hO hN) (sameTangent_pressure hO c.gamma hH hB hv hv₀ ha hP hπ i j))))
      ?_ ?_
    · intro q hq
      simp only [generator, Hamiltonian.stress, momentumLie, entryD, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hPcoord _ _ _ q hq, hVcoord _ _ q hq,
        F, P, pScalar, H, vol, a, L, X, g]
    · intro q hq
      simp only [generator, Hamiltonian.stress, momentumLie, entryD, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Z, fieldsWithMomenta_momentum,
        fieldsWithMomenta_metric, hQcoord _ _ _ q hq, hVcoord _ _ q hq, F, H, vol, a, L, X, g]
      rfl
  let e := testAux b
  have hTest (k : AuxiliarySlot) : ContDiffOn ℝ ∞ (fun q : Param => auxiliarySlot e k q.2.2) O := by
    have h : ContDiff ℝ ∞ (auxiliarySlot e k) := by
      rcases k with ⟨(_ | _), (_ | j)⟩
      · exact contDiff_infty.mpr fun n => b.1.1.smooth n
      · exact contDiff_infty.mpr fun n => (b.1.2 j).smooth n
      · exact contDiff_infty.mpr fun n => b.2.1.smooth n
      · exact contDiff_infty.mpr fun n => (b.2.2 j).smooth n
    exact (h.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hTestH (i j : Axis) : ContDiffOn ℝ ∞ (fun q : Param => (e.1.1 q.2.2 • (1 : Mat3)) i j) O := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hTest (false,none)).mul contDiffOn_const
  simp only [compactAuxiliaryDefectDensity, shiftDensity]
  exact add (add (dot3_tangent (fun i j => sub (hRate i j) (hGen i j))
    (fun i j => SameParameterTangent.refl hO (hTestH i j)))
    (mul (SameParameterTangent.refl hO (hTest (true,none))) hCon))
    (sum fun i _ => mul (SameParameterTangent.refl hO (hTest (true,some i))) (hShift i))

end QG.Scalar.Fields
