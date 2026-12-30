import QG.Scalar.Scattering.PhaseSpace.CollisionBoostSoftPair
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRelabel

/-! The original marked coefficient on a conserving pair and triple. The
two directions defining the mark rotate by the same residual isometry. -/

noncomputable section
open scoped InnerProductSpace Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private markFrame markFrame_rest markFrame_hard_rest unitDirection_frame from
  QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame
open private reserveRotateFour from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

private theorem originalMark_hard_future (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) (a : Fin 3) (i j : Axis) (hn : originalMark A c p q a i j ≠ 0) :
    total p - nullVec (q a) ∈ futureCone := by
  let q' := q ∘ markedOutputPermutation a
  have hq' : massShell q' := (massShell_perm _ _).mpr hq
  have hc' : total p = total q' := hc.trans (total_perm _ _).symm
  rw [← originalMark_cyclic_slot] at hn
  have h := (pairTripleBranch_of_originalMark_ne_zero A c hp hq' hc' hn).1.2.1
  change total (fun j : Fin 2 => q' (j.castAdd 1)) ∈ futureCone at h
  rw [total, Fin.sum_univ_two] at h
  have he : q a = q' 2 := by simp [q']
  rw [hc', total, Fin.sum_univ_three, he, add_sub_cancel_right]
  exact h

private theorem boost_massShell (L : Lorentz) {n : ℕ} {p : Shell n} (hp : massShell p) :
    massShell (momentumMap L ∘ p) := by
  refine ⟨fun i => momentum_ne_zero L (hp.1 i), ?_⟩
  rw [ordinary_total_momentumMap, lorentz_invariantMass]
  exact hp.2

private def referenceDirection (P : Four) (v : Space3) :=
  unitDirection (rest P (nullVec v)).2

private def secondDirection (P : Four) (k v : Space3) :=
  unitDirection (rest (rest P (P - nullVec k)) (rest P (nullVec v))).2

private theorem referenceDirection_norm {P : Four} (hP : P ∈ futureCone)
    {v : Space3} (hv : v ≠ 0) : ‖referenceDirection P v‖ = 1 :=
  norm_unitDirection_eq_one (momentum_ne_zero (inverseBoost (pairBoost P hP)) hv)

private theorem secondDirection_norm {P : Four} (hP : P ∈ futureCone)
    {k v : Space3} (hH : P - nullVec k ∈ futureCone) (hv : v ≠ 0) :
    ‖secondDirection P k v‖ = 1 := by
  let B := inverseBoost (pairBoost P hP)
  let C := inverseBoost (pairBoost (B.L (P - nullVec k)) (lorentz_mem_futureCone B hH))
  exact norm_unitDirection_eq_one (momentum_ne_zero (composeBoost C B) hv)

private def markFactor (A : CollisionData) (c : Constants) (P : Four) (k : Space3)
    (n n' : Space3) : ℝ :=
  let m := invariantMass P
  let t := m / c.mass
  let b := ⟪n,n'⟫_ℝ
  let r := (1-b)/2
  let d := r*(1-r)
  let tree₄ := (c.vertex*m)^2/8 * (d⁻¹-2+d)
  let ρ := -minkowski P (nullVec k) / m^2
  A.ceiling t * A.χ ((1-b^2)*(1+|Real.log t|)) * tree₄ * A.ratio t ρ / Real.sqrt 3

private def markDifference (c : Constants) (P : Four) (k : Space3) (n n' : Space3) (i j : Axis) :=
  (softSum c P n (unitDirection k) - softSum c P n' (unitDirection k)) i j / ‖k‖

private theorem originalMark_factor (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) :
    let P := total p
    let n := referenceDirection P (p 0)
    let n' := secondDirection P (q a) (q (a+1))
    originalMark A c p q a i j =
      markFactor A c P (q a) n n' * markDifference c P (q a) n n' i j := by
  intro P n n'
  have h (x y u v : ℝ) : x * y / u * v / Real.sqrt 3 = x * v / Real.sqrt 3 * (y/u) := by ring
  exact h _ _ _ _

private theorem markFactor_boost (L : Lorentz) (A : CollisionData) (c : Constants)
    (P : Four) (k : Space3) (R : Space3 ≃ₗᵢ[ℝ] Space3) (n n' : Space3) :
    markFactor A c (L.L P) (momentumMap L k) (R n) (R n') = markFactor A c P k n n' := by
  simp only [markFactor, lorentz_invariantMass, ← momentum_null, L.metric, R.inner_map_map]

theorem originalMark_boost (A : CollisionData) (c : Constants) (L : Lorentz)
    (p : Shell 2) (q : Shell 3) (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) (a : Fin 3) (u v : Axis) :
    (originalMark A c p q a u v : ℂ) =
      ∑ i, ∑ j, (↑(screenMap L (q a) u i * screenMap L (q a) v j) : ℂ) *
        ↑(originalMark A c (momentumMap L ∘ p) (momentumMap L ∘ q) a i j) := by
  have hP := ordinary_total_future_of_mass_pos p hp.2
  by_cases hH : total p - nullVec (q a) ∈ futureCone
  · let P := total p
    let R := markFrame L P hP
    let n := referenceDirection P (p 0)
    let n' := secondDirection P (q a) (q (a+1))
    have hn : referenceDirection (L.L P) (momentumMap L (p 0)) = R n := by
      rw [referenceDirection, ← momentum_null, markFrame_rest L hP]
      exact unitDirection_frame _ _
    have hn' : secondDirection (L.L P) (momentumMap L (q a)) (momentumMap L (q (a+1))) = R n' := by
      rw [secondDirection, markFrame_hard_rest L hP]
      exact unitDirection_frame _ _
    have hd : (markDifference c P (q a) n n' u v : ℂ) =
        ∑ i, ∑ j, (↑(screenMap L (q a) u i * screenMap L (q a) v j) : ℂ) *
          ↑(markDifference c (L.L P) (momentumMap L (q a)) (R n) (R n') i j) :=
      softSum_difference_boost L c hP (hq.1 a) n n' (referenceDirection_norm hP (hp.1 0))
        (secondDirection_norm hP hH (hq.1 _)) u v
    unfold P at hn hn'
    simp only [Complex.ofReal_mul] at hd
    simp only [originalMark_factor, ordinary_total_momentumMap, Function.comp_apply, hn, hn',
      markFactor_boost, Complex.ofReal_mul]
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have hz : originalMark A c p q a u v = 0 :=
      by_contra fun h => hH (originalMark_hard_future A c hp hq hc a u v h)
    have hc' : total (momentumMap L ∘ p) = total (momentumMap L ∘ q) := by
      rw [ordinary_total_momentumMap, ordinary_total_momentumMap, hc]
    have hz' (i j : Axis) :
        originalMark A c (momentumMap L ∘ p) (momentumMap L ∘ q) a i j = 0 := by
      by_contra h
      have hf := originalMark_hard_future A c (boost_massShell L hp) (boost_massShell L hq) hc' a i j h
      rw [ordinary_total_momentumMap, Function.comp_apply, ← momentum_null, ← map_sub,
        lorentz_mem_futureCone_iff] at hf
      exact hH hf
    simp [hz, hz']

end QG.Scalar.Scattering
