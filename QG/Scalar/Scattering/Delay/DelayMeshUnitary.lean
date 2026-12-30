import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces
import QG.Scalar.Scattering.Delay.DelayCirclePiece

/-! Unitary assembly of the disjoint physical pieces. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private abbrev Piece := ℕ × ℤ

private abbrev P (d : Design c M) (i : Piece) : Op x.H := Pna x d i.1 i.2

private def correction (U : Piece → Op x.H) (i : Piece) : Op x.H := U i - 1

private theorem correction_support (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (i : Piece) : P d i * correction U i = correction U i ∧
      correction U i * P d i = correction U i := by
  obtain ⟨hc, hz⟩ := hU i
  rw [sub_mul, one_mul, sub_eq_sub_iff_sub_eq_sub] at hz
  constructor
  · simp only [correction, mul_sub, mul_one]
    exact hz.symm
  · simp only [correction, sub_mul, one_mul, ← hc]
    exact hz.symm

private theorem correction_summable (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (v : x.H.E) : Summable (fun i => correction U i v) := by
  have hf (i : Piece) : P d i (correction U i v) = correction U i v :=
    DFunLike.congr_fun (correction_support d U hP i).1 v
  have hh (i : Piece) : ‖correction U i v‖ ≤ 2 * ‖P d i v‖ := by
    rw [← DFunLike.congr_fun (correction_support d U hP i).2 v]
    change ‖U i (P d i v) - P d i v‖ ≤ _
    have hnorm := (U i).norm_map_of_mem_unitary (hU i) (P d i v)
    simpa only [hnorm, two_mul] using norm_sub_le (U i (P d i v)) (P d i v)
  have hb (i : Piece) : ‖correction U i v‖ ^ 2 ≤ 4 * ‖P d i v‖ ^ 2 := by
    calc
      _ ≤ (2 * ‖P d i v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hh i) 2
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖correction U i v‖) hb
    ((delayPiece_norm_sq_summable x d v).mul_left 4)
  exact (delayPiece_hasSum_normSq x d hf hs).1.summable

private theorem correction_cross (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    {i j : Piece} (hij : i ≠ j) (v : x.H.E) : correction U i (correction U j v) = 0 := by
  have hi (w : x.H.E) : correction U i (P d i w) = correction U i w :=
    DFunLike.congr_fun (correction_support d U hU i).2 w
  have hj (w : x.H.E) : P d j (correction U j w) = correction U j w :=
    DFunLike.congr_fun (correction_support d U hU j).1 w
  rw [← hi, ← hj v, delayPna_disjoint x d hij, map_zero]

/-- The unitary family acts as each selected piece exponential and as
identity on the complement of the union. The correction is a convergent
orthogonal series for every vector, with no bound on the generator needed. -/
def delayMeshIsometry (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i) :
    Iso x.H x.H where
  toFun v := v + ∑' i, correction U i v
  map_add' u v := by
    simp only [map_add, (correction_summable d U hU hP u).tsum_add
      (correction_summable d U hU hP v)]
    abel
  map_smul' a v := by
    simp only [map_smul, (correction_summable d U hU hP v).tsum_const_smul, smul_add,
      RingHom.id_apply]
  norm_map' v := by
    have hn (s : Finset Piece) : ‖v + ∑ i ∈ s, correction U i v‖ = ‖v‖ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hz : correction U i (∑ j ∈ s, correction U j v) = 0 := by
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro j hj
          exact correction_cross d U hP (show i ≠ j from fun e => hi (e.symm ▸ hj)) v
        have he : U i (v + ∑ j ∈ s, correction U j v) =
            v + ∑ j ∈ insert i s, correction U j v := by
          have h₁ : U i = 1 + correction U i := by simp [correction]
          rw [h₁, Finset.sum_insert hi, add_apply,
            one_apply_eq_self, map_add, hz, add_zero]
          abel
        rw [← he]
        exact ((U i).norm_map_of_mem_unitary (hU i) _).trans ih
    apply tendsto_nhds_unique ((tendsto_const_nhds.add
      (correction_summable d U hU hP v).hasSum).norm)
    exact tendsto_const_nhds.congr (fun s => (hn s).symm)

@[simp] theorem delayMeshIsometry_apply (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (v : x.H.E) : delayMeshIsometry d U hU hP v = v + ∑' i, correction U i v := rfl

theorem delayMeshIsometry_piece (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (i : Piece) (v : x.H.E) :
    P d i (delayMeshIsometry d U hU hP v) = U i (P d i v) := by
  have hcross (j : Piece) (hj : j ≠ i) : P d i (correction U j v) = 0 := by
    have h := DFunLike.congr_fun (correction_support d U hP j).1 v
    change P d j (correction U j v) = correction U j v at h
    rw [← h, delayPna_disjoint x d hj.symm]
  rw [delayMeshIsometry_apply, map_add, (P d i).map_tsum (correction_summable d U hU hP v),
    tsum_eq_single i hcross]
  have h := DFunLike.congr_fun (correction_support d U hP i).1 v
  change P d i (correction U i v) = correction U i v at h
  rw [h, ← DFunLike.congr_fun (correction_support d U hP i).2 v]
  change P d i v + (U i (P d i v) - P d i v) = U i (P d i v)
  abel

private theorem delayMeshIsometry_inverse (d : Design c M) (U V : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H)) (hV : ∀ i, V i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (hQ : ∀ i, P d i * V i = V i * P d i ∧ (1 - P d i) * V i = 1 - P d i)
    (hVU : ∀ i, V i * U i = 1) (v : x.H.E) :
    delayMeshIsometry d V hV hQ (delayMeshIsometry d U hU hP v) = v := by
  let w := delayMeshIsometry d U hU hP v
  have hzero (i : Piece) : correction U i v + correction V i w = 0 := by
    have hu := DFunLike.congr_fun (correction_support d U hP i).2 v
    have hv := DFunLike.congr_fun (correction_support d V hQ i).2 w
    change correction U i (P d i v) = correction U i v at hu
    change correction V i (P d i w) = correction V i w at hv
    rw [← hu, ← hv, delayMeshIsometry_piece]
    have hh := DFunLike.congr_fun (hVU i) (P d i v)
    change V i (U i (P d i v)) = P d i v at hh
    change (U i (P d i v) - P d i v) + (V i (U i (P d i v)) - U i (P d i v)) = 0
    rw [hh]
    abel
  change delayMeshIsometry d V hV hQ w = v
  rw [delayMeshIsometry_apply]
  change (v + ∑' j, correction U j v) + ∑' j, correction V j w = v
  rw [add_assoc, ← (correction_summable d U hU hP v).tsum_add
    (correction_summable d V hV hQ w)]
  simp only [hzero, tsum_zero, add_zero]

/-- Surjective unitary assembly when each piece comes with the inverse
on the same piece and identity off it. -/
def delayMeshUnitary (d : Design c M) (U V : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H)) (hV : ∀ i, V i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (hQ : ∀ i, P d i * V i = V i * P d i ∧ (1 - P d i) * V i = 1 - P d i)
    (hUV : ∀ i, U i * V i = 1) : Unitary x.H x.H :=
  LinearIsometryEquiv.ofSurjective (delayMeshIsometry d U hU hP)
    (fun v => ⟨delayMeshIsometry d V hV hQ v, delayMeshIsometry_inverse d V U hV hU hQ hP hUV v⟩)

private def circleMeshPiece (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (s : ℝ) (i : Piece) : Op x.H :=
  exp (s • delayCircleGenerator p A d ϑ i.1 i.2)

/-- The full circle evolution is the orthogonal sum of the exact bounded
circle evolutions. Its inverse uses the opposite evolution parameter. -/
def delayCircleMesh (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) : Unitary x.H x.H :=
  delayMeshUnitary d (circleMeshPiece p A d ϑ s) (circleMeshPiece p A d ϑ (-s))
    (fun i => delayCircleEvolution_unitary p A d ϑ i.1 i.2 s)
    (fun i => delayCircleEvolution_unitary p A d ϑ i.1 i.2 (-s))
    (fun i => delayCircleEvolution_piece p A d ϑ i.1 i.2 s)
    (fun i => delayCircleEvolution_piece p A d ϑ i.1 i.2 (-s))
    (fun i => by
      change exp (s • delayCircleGenerator p A d ϑ i.1 i.2) *
        exp ((-s) • delayCircleGenerator p A d ϑ i.1 i.2) = 1
      rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero])

theorem delayCircleMesh_apply (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (v : x.H.E) :
    delayCircleMesh p A d ϑ s v = v +
      ∑' i : ℕ × ℤ, (exp (s • delayCircleGenerator p A d ϑ i.1 i.2) v - v) := rfl

/-- Strong convergence on each selected piece passes to the full mesh
under unitarity. The proof uses only the squared projection norms of
the original Hilbert column. -/
theorem delayMeshIsometry_tendsto (d : Design c M) {l : Filter ℝ}
    (U : ℝ → Piece → Op x.H) (V : Piece → Op x.H)
    (hU : ∀ t i, U t i ∈ unitary (Op x.H)) (hV : ∀ i, V i ∈ unitary (Op x.H))
    (hP : ∀ t i, P (x := x) d i * U t i = U t i * P d i ∧
      (1 - P d i) * U t i = 1 - P d i)
    (hQ : ∀ i, P d i * V i = V i * P d i ∧ (1 - P d i) * V i = 1 - P d i)
    (v : x.H.E) (hlim : ∀ i, Tendsto (fun t => U t i v) l (𝓝 (V i v))) :
    Tendsto (fun t => delayMeshIsometry d (U t) (hU t) (hP t) v) l
      (𝓝 (delayMeshIsometry d V hV hQ v)) := by
  let f (t : ℝ) (i : Piece) := correction (U t) i v - correction V i v
  have hf (t : ℝ) (i : Piece) : P d i (f t i) = f t i := by
    dsimp only [f]
    rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      (correction_support d (U t) (hP t) i).1, (correction_support d V hQ i).1]
  have hfd (t : ℝ) (i : Piece) : f t i = U t i v - V i v := by
    change (U t i v - v) - (V i v - v) = _
    abel
  have hfv (t : ℝ) (i : Piece) : f t i = U t i (P d i v) - V i (P d i v) := by
    calc
      f t i = correction (U t) i (P d i v) - correction V i (P d i v) := by
        dsimp only [f]
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
          (correction_support d (U t) (hP t) i).2, (correction_support d V hQ i).2]
      _ = _ := by
        change (U t i (P d i v) - P d i v) - (V i (P d i v) - P d i v) = _
        abel
  have hb (t : ℝ) (i : Piece) : ‖f t i‖ ^ 2 ≤ 4 * ‖P d i v‖ ^ 2 := by
    rw [hfv]
    have h := norm_sub_le (U t i (P d i v)) (V i (P d i v))
    rw [(U t i).norm_map_of_mem_unitary (hU t i), (V i).norm_map_of_mem_unitary (hV i)] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  have hh (i : Piece) : Tendsto (fun t => f t i) l (𝓝 0) := by
    simpa only [hfd, sub_self] using (hlim i).sub (tendsto_const_nhds (x := V i v))
  have hsum := delayPiece_sum_tendsto x d hf ((delayPiece_norm_sq_summable x d v).mul_left 4) hb hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hn := hsum.norm
  rw [norm_zero] at hn
  refine hn.congr (fun t => ?_)
  rw [dist_eq_norm, delayMeshIsometry_apply, delayMeshIsometry_apply, add_sub_add_left_eq_sub,
    ← (correction_summable d (U t) (hU t) (hP t) v).tsum_sub
      (correction_summable d V hV hQ v)]

end QG.Scalar.Scattering
