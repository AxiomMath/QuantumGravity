import QG.Scalar.Fields.Peierls.WaitAuxiliaryDefectJets
import QG.Scalar.Fields.Peierls.WaitRestoredVelocity

/-! The actual compact canonical velocity correction has zero first variation. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet
open private sameTangent_congr from QG.Scalar.Fields.Peierls.WaitLegendreMomentum

private abbrev Param := ℝ × ScalarModel.Four

/-- Matching the chart and geometric tensor momenta to first order is sufficient
to remove the actual compact canonical velocity density at first order. -/
theorem sameTangent_compactVelocityDensity_of_legendre (c : Constants)
    {O : Set Param} (hO : IsOpen O)
    {h : Param → Mat3} {N : Param → ℝ} {V : Axis → Param → ℝ}
    {z : ℝ → ℝ → Fields} {p : ℝ → ℝ → Potentials}
    {R : ℝ → ℝ → Space3 → Direction} (b : TestAux)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun q => h q i j) O)
    (hN : ContDiffOn ℝ ∞ N O) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) O)
    (hPos : ∀ q ∈ O, (h q).PosDef) (hN₀ : ∀ q ∈ O, N q ≠ 0)
    (hChart : ∀ q ∈ O, (z q.1 q.2.1).metric c (p q.1 q.2.1) =
      fun r => h (q.1,(q.2.1,r)))
    (hRate : ∀ q ∈ O, ∀ i j,
      (R q.1 q.2.1 q.2.2).metric i j = d4 (fun x => h (q.1,x) i j) 0 q.2)
    (hP : ∀ i j, SameParameterTangent O
      (fun q => tensorLegendreRate c (fun x => h (q.1,x)) (fun x => N (q.1,x))
        (fun k x => V k (q.1,x)) q.2 i j)
      (fun q => (z q.1 q.2.1).momentum c (p q.1 q.2.1) q.2.2 i j)) :
    SameParameterTangent O
      (fun q => compactAuxiliaryVelocityDensity c (z q.1 q.2.1) (p q.1 q.2.1)
        (fun r => N (q.1,(q.2.1,r))) (fun k r => V k (q.1,(q.2.1,r)))
        (R q.1 q.2.1) b q.2.2)
      (fun _ => 0) := by
  let X (q : Param) := generator c (z q.1 q.2.1) (p q.1 q.2.1)
    (fun r => N (q.1,(q.2.1,r))) (fun k r => V k (q.1,(q.2.1,r))) q.2.2
  let P (q : Param) := (z q.1 q.2.1).momentum c (p q.1 q.2.1) q.2.2
  let L (q : Param) := longitudinalAt (testAux b).1.2 q.2.2
  have hL (i j : Axis) : ContDiffOn ℝ ∞ (fun q => L q i j) O := by
    have hd (i j : Axis) : ContDiff ℝ ∞ (partialD ((testAux b).1.2 i) j) := by
      apply contDiff_infty.mpr
      intro n
      exact partialD_smooth ((b.1.2 i).smooth (n + 1)) j
    change ContDiffOn ℝ ∞ (fun q => partialD ((testAux b).1.2 j) i q.2.2 +
      partialD ((testAux b).1.2 i) j q.2.2 -
      (2 / 3 * kr i j) * ∑ l, partialD ((testAux b).1.2 l) l q.2.2) O
    exact (((hd j i).add (hd i j)).sub
      (contDiff_const.mul (ContDiff.sum fun l _ => hd l l)) |>.comp
        (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hEq (i j : Axis) (q : Param) (hq : q ∈ O) :
      (X q).metric i j = N q * speed c.gamma (h q) (P q) i j +
        (∑ k : Axis, V k q * d4 (fun x => h (q.1,x) i j) k.succ q.2) +
        shiftLower (fun x => h (q.1,x)) (fun k x => V k (q.1,x)) q.2 j i +
        shiftLower (fun x => h (q.1,x)) (fun k x => V k (q.1,x)) q.2 i j := by
    have hSlice {f : Param → ℝ} (hf : ContDiffOn ℝ ∞ f O) :
        DifferentiableAt ℝ (fun x : ScalarModel.Four => f (q.1,x)) q.2 :=
      ((hf.contDiffAt (hO.mem_nhds hq)).comp q.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hSym : (h q).IsSymm := isHermitian_iff_isSymm.mp (hPos q hq).1
    simp only [X, generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      metricLie, Matrix.of_apply, lieMetric, entryD, shiftLower, P]
    rw [hChart q hq]
    simp only [d4_space (hSlice (hh i j)), d4_space (hSlice (hV _)), hSym.apply _ j,
      Finset.sum_add_distrib, add_assoc]
  have hVel (i j : Axis) : SameParameterTangent O (fun q => (X q).metric i j)
      (fun q => (R q.1 q.2.1 q.2.2).metric i j) := by
    have h := sameTangent_metricRate_of_tensorLegendreRate c hO hh hN hV hPos hN₀ hP i j
    have h' := sameTangent_congr hO h (fun q hq => hRate q hq i j)
      (fun q hq => hEq i j q hq)
    exact ⟨h'.right,h'.left,fun q hq => (h'.base q hq).symm,
      fun q hq => by obtain ⟨d,hd,hd'⟩ := h'.rate q hq; exact ⟨d,hd',hd⟩⟩
  exact sameTangent_testedVelocityDefect hO hL hVel

end QG.Scalar.Fields
