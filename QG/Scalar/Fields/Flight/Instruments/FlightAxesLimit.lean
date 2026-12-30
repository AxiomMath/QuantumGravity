import QG.Scalar.Fields.Operators.PlaneVacuum

/-! Strong commutation on coordinate axes extends to the whole Weyl plane. -/

noncomputable section

open Filter
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Approximation

set_option autoImplicit false

/-- A sequence that asymptotically commutes with the separate position and momentum axes
also asymptotically commutes with every Weyl operator in the plane. -/
theorem flight_axes_limit {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (U : ℕ → Op H)
    (hq : ∀ (j : Fin n) (t : ℝ) (v : H.E),
      let z : PhaseSpace n := WithLp.toLp 2 (EuclideanSpace.single j t, 0)
      Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0))
    (hp : ∀ (j : Fin n) (t : ℝ) (v : H.E),
      let z : PhaseSpace n := WithLp.toLp 2 (0, EuclideanSpace.single j t)
      Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0)) :
    ∀ z v, Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0) := by
  let comm (z : PhaseSpace n) (i : ℕ) (v : H.E) := U i (A.W z v) - A.W z (U i v)
  let good (z : PhaseSpace n) : Prop := ∀ v, Tendsto (fun i => comm z i v) atTop (𝓝 0)
  have hZero : good 0 := by
    intro v
    simp only [comm, A.zero, sub_self]
    exact tendsto_const_nhds
  have hAdd {a b : PhaseSpace n} (ha : good a) (hb : good b) : good (a + b) := by
    intro v
    let κ := phase 1 ⟪quarter a,b⟫_ℝ
    have hκ : κ ≠ 0 := by
      dsimp [κ]
      rw [phase_temp]
      exact Complex.exp_ne_zero _
    have hTel (i : ℕ) :
        κ • comm (a + b) i v = comm a i (A.W b v) + A.W a (comm b i v) := by
      calc
        _ = U i (A.W a (A.W b v)) - A.W a (A.W b (U i v)) := by
          simp only [comm, A.mul a b, map_smul, smul_sub, κ]
        _ = _ := by
          simp only [comm, map_sub]
          abel
    have hW : Tendsto (fun i => A.W a (comm b i v)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((A.W a).continuous.tendsto 0).comp (hb v)
    have hScaled : Tendsto (fun i => κ • comm (a + b) i v) atTop (𝓝 0) := by
      simpa only [hTel, add_zero] using (ha (A.W b v)).add hW
    simpa only [smul_smul, inv_mul_cancel₀ hκ, one_smul, smul_zero] using
      hScaled.const_smul κ⁻¹
  have hSum (f : Fin n → PhaseSpace n) (hf : ∀ j, good (f j)) (s : Finset (Fin n)) :
      good (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hZero
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hAdd (hf j) ih
  intro z
  let axes (j : Fin n) : PhaseSpace n :=
    WithLp.toLp 2 (EuclideanSpace.single j (z.fst j), EuclideanSpace.single j (z.snd j))
  have hAxes (j : Fin n) : good (axes j) := by
    simpa only [axes, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add] using
      hAdd (a := WithLp.toLp 2 (EuclideanSpace.single j (z.fst j), 0))
        (b := WithLp.toLp 2 (0, EuclideanSpace.single j (z.snd j)))
        (hq j (z.fst j)) (hp j (z.snd j))
  have hCoord (w : EuclideanSpace ℝ (Fin n)) : (∑ j, EuclideanSpace.single j (w j)) = w := by
    have hScale (j : Fin n) : w j • EuclideanSpace.single j (1 : ℝ) =
        EuclideanSpace.single j (w j) := by
      ext k
      simp [PiLp.single_apply]
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, hScale] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  have hDecomp : (∑ j, axes j) = z := by
    simp only [axes, ← WithLp.toLp_sum]
    change WithLp.toLp 2 _ = WithLp.toLp 2 (z.fst, z.snd)
    apply congrArg (WithLp.toLp 2)
    exact Prod.ext (by rw [Prod.fst_sum]; exact hCoord z.fst)
      (by rw [Prod.snd_sum]; exact hCoord z.snd)
  rw [← hDecomp]
  exact hSum axes hAxes Finset.univ

end QG.Scalar.Fields
