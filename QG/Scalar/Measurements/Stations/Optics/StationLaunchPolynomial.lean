import QG.Scalar.Measurements.Stations.Cells.StationCellTaylor
import QG.Scalar.Measurements.Stations.Cells.StationCellWavePull
import Mathlib.LinearAlgebra.Lagrange

/-! Finite polynomial separation of the compact launch residual. -/

noncomputable section

open Polynomial Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open private wavePartial wavePartial_smooth waveOp_eq_partials
  from QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet

set_option autoImplicit false

private def launchPolynomialNode {n : ℕ} (i : Fin n) : ℝ := i.val

private def launchPolynomialBasis (n : ℕ) (i : Fin n) : Polynomial ℝ :=
  Lagrange.basis Finset.univ launchPolynomialNode i

private theorem launchPolynomialNode_injective (n : ℕ) :
    Function.Injective (@launchPolynomialNode n) :=
  fun _ _ he => Fin.ext (Nat.cast_injective (R := ℝ) he)

private theorem launchPolynomialBasis_degree {n : ℕ} (i : Fin n) :
    (launchPolynomialBasis n i).natDegree = n-1 := by
  unfold launchPolynomialBasis
  rw [Lagrange.natDegree_basis (launchPolynomialNode_injective n).injOn (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private theorem launchPolynomial_interpolate {n : ℕ} {P : Polynomial ℝ}
    (hP : P.natDegree < n) (a : ℝ) :
    P.eval a = ∑ i : Fin n, (launchPolynomialBasis n i).eval a * P.eval (launchPolynomialNode i) := by
  have hDegree : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (by exact_mod_cast hP)
  have he := congrArg (Polynomial.eval a)
    (Lagrange.eq_interpolate (launchPolynomialNode_injective n).injOn hDegree)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, launchPolynomialBasis,
    mul_comm] using he

private theorem launchPolynomial_partial_sum {ι : Type} [Fintype ι]
    {L : ι → ℝ × ℝ → ℝ} (hL : ∀ i, ContDiff ℝ ∞ (L i))
    (c : ι → ℝ) (v : ℝ × ℝ) :
    wavePartial v (fun p => ∑ i, c i * L i p) =
      fun p => ∑ i, c i * wavePartial v (L i) p := by
  funext p
  have hd (i : ι) := (hL i).differentiable (by simp) p
  simp only [wavePartial, fderiv_fun_sum (fun i _ => (hd i).const_mul (c i)),
    fderiv_const_mul (hd _), sum_apply, smul_apply,
    smul_eq_mul]

private theorem launchPolynomial_waveOp_sum {ι : Type} [Fintype ι]
    {L : ι → ℝ × ℝ → ℝ} (hL : ∀ i, ContDiff ℝ ∞ (L i))
    (c : ι → ℝ) (R : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    stationCellWaveOp R (fun p => ∑ i, c i * L i p) z =
      ∑ i, c i * stationCellWaveOp R (L i) z := by
  have hSum : ContDiff ℝ ∞ (fun p => ∑ i, c i * L i p) :=
    ContDiff.sum fun i _ => contDiff_const.mul (hL i)
  rw [waveOp_eq_partials hSum, launchPolynomial_partial_sum hL c (1,0),
    launchPolynomial_partial_sum (fun i => wavePartial_smooth (hL i) (1,0)),
    launchPolynomial_partial_sum hL c (0,1),
    launchPolynomial_partial_sum (fun i => wavePartial_smooth (hL i) (0,1))]
  simp_rw [waveOp_eq_partials (hL _)]
  simp only [Finset.mul_sum, mul_add, mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Extend the degree-nine face family and express its degree-ten residual
using eleven compact scalar profiles with zero face jets. -/
theorem stationLaunchPolynomial {b : ℝ} {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    {D : Set ℝ} (hD : IsCompact D) (hΩ : ∀ x ∈ D, (b,x) ∈ Ω)
    {V U : ℝ × ℝ → ℝ} (hV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V z)
    (hU : ∀ z ∈ Ω, ContDiffAt ℝ ∞ U z) {F : ℝ → ℕ → ℝ → ℝ}
    (hReg : ∀ a, ∀ j ≤ 9, ContDiff ℝ ∞ (F a j) ∧ tsupport (F a j) ⊆ D)
    (hPoly : ∀ j ≤ 9, ∀ x, ∃ P : Polynomial ℝ, P.natDegree ≤ 9 ∧ ∀ a, F a j x = P.eval a)
    (hWave : ∀ a, let R := fun z => V z + a*U z; ∀ j < 9, ∀ x,
      2 * deriv (F a (j+1)) x + deriv (deriv (F a j)) x =
        stationCellForce (fun i x => iteratedDeriv i (fun t => R (t,x)) b) (F a) j x) :
    ∃ (P : Fin 11 → Polynomial ℝ) (g : Fin 11 → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ Ω ∧
        ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => g i (t,x)) b = 0) ∧
      ∀ a : ℝ, ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
        tsupport W ⊆ Ω ∧ (∀ x, W (b,x) = F a 0 x) ∧ ∀ z,
          stationCellWaveOp (fun p => V p + a*U p) W z = ∑ i, (P i).eval a * g i z := by
  have hL (i : Fin 10) := stationCellTaylor b 9 (F (launchPolynomialNode i)) hD
    (fun j hj => (hReg _ j hj).1) (fun j hj => (hReg _ j hj).2) ho hΩ
  choose L hLSmooth hLCompact hLSupport hLJet using hL
  let W (a : ℝ) (z : ℝ × ℝ) := ∑ i : Fin 10, (launchPolynomialBasis 10 i).eval a * L i z
  let R (a : ℝ) (z : ℝ × ℝ) := V z + a*U z
  let K : Set (ℝ × ℝ) := ⋃ i, tsupport (L i)
  have hK : IsCompact K := isCompact_iUnion hLCompact
  have hKΩ : K ⊆ Ω := iUnion_subset hLSupport
  have hWSmooth (a : ℝ) : ContDiff ℝ ∞ (W a) :=
    ContDiff.sum fun i _ => contDiff_const.mul (hLSmooth i)
  have hWSupport (a : ℝ) : tsupport (W a) ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    by_contra hOff
    apply hz
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ <|
      image_eq_zero_of_notMem_tsupport fun hi => hOff (mem_iUnion.mpr ⟨i, hi⟩)
  have hWCompact (a : ℝ) : HasCompactSupport (W a) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hWSupport a)
  have hWJet (a : ℝ) (j : ℕ) (hj : j ≤ 9) (x : ℝ) :
      iteratedDeriv j (fun t => W a (t,x)) b = F a j x := by
    have hSlice (i : Fin 10) : ContDiffAt ℝ j
        (fun t => (launchPolynomialBasis 10 i).eval a * L i (t,x)) b :=
      (contDiff_const.mul ((hLSmooth i).comp (contDiff_id.prodMk contDiff_const))).contDiffAt.of_le
        (by simp)
    obtain ⟨p, hp, hEval⟩ := hPoly j hj x
    change iteratedDeriv j (fun t => ∑ i : Fin 10, (launchPolynomialBasis 10 i).eval a * L i (t,x)) b = _
    rw [iteratedDeriv_fun_sum (fun i _ => hSlice i), hEval a]
    simp_rw [iteratedDeriv_const_mul_field, hLJet _ j hj x, hEval]
    exact (launchPolynomial_interpolate (n := 10) (show p.natDegree < 10 by omega) a).symm
  have hRSmooth (a : ℝ) (z : ℝ × ℝ) (hz : z ∈ tsupport (W a)) : ContDiffAt ℝ ∞ (R a) z :=
    (hV z (hKΩ (hWSupport a hz))).add (contDiffAt_const.mul (hU z (hKΩ (hWSupport a hz))))
  let Q (z : ℝ × ℝ) : Polynomial ℝ := ∑ i : Fin 10, launchPolynomialBasis 10 i *
    (C (stationCellWaveOp V (L i) z) + Polynomial.X * C (U z * L i z))
  have hQDegree (z : ℝ × ℝ) : (Q z).natDegree < 11 := by
    apply Nat.lt_succ_of_le
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    apply natDegree_mul_le_of_le (m := 9) (n := 1)
    · rw [launchPolynomialBasis_degree]
    · apply natDegree_add_le_of_degree_le (by simp)
      simpa only [natDegree_X, natDegree_C, add_zero] using
        (natDegree_mul_le (p := (Polynomial.X : Polynomial ℝ))
        (q := C (U z * L i z)))
  have hQEval (a : ℝ) (z : ℝ × ℝ) : (Q z).eval a = stationCellWaveOp (R a) (W a) z := by
    rw [show W a = _ from rfl, launchPolynomial_waveOp_sum hLSmooth]
    simp only [Q, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold stationCellWaveOp R
    ring
  let g (i : Fin 11) := stationCellWaveOp (R (launchPolynomialNode i)) (W (launchPolynomialNode i))
  refine ⟨launchPolynomialBasis 11, g, ?_, ?_⟩
  · intro i
    let a := launchPolynomialNode i
    obtain ⟨hg, hgSupport⟩ := stationCellWaveOp_smooth (hWSmooth a) (hRSmooth a)
    refine ⟨hg, (hWCompact a).of_isClosed_subset (isClosed_tsupport _) hgSupport,
      hgSupport.trans ((hWSupport a).trans hKΩ), fun j hj x => ?_⟩
    exact stationCellWaveJet (hWSmooth a) (hRSmooth a) (hWJet a) (hWave a) j (by omega) x
  · intro a
    refine ⟨W a, hWSmooth a, hWCompact a, (hWSupport a).trans hKΩ, ?_, ?_⟩
    · intro x
      simpa only [iteratedDeriv_zero] using hWJet a 0 (by decide) x
    · intro z
      simpa only [g, hQEval] using launchPolynomial_interpolate (hQDegree z) a

end QG.Scalar.Measurements.Stations
