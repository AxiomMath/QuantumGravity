import QG.Scalar.Scattering.Clustering.ClusterGraph
import QG.Scalar.Scattering.Collision.Generators.CollisionTaylor
import Mathlib.Analysis.Normed.Group.Tannery

/-! Weighted continuity and first differentiation along the actual collision group. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral

open private collisionOrbit_continuous from QG.Scalar.Scattering.Collision.Generators.CollisionTaylor

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem exists_collision_weighted_slice_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D B R : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B) (hR : 0 < R) :
    ∃ B' C : ℝ, 1 ≤ B' ∧ 0 ≤ C ∧
      ∀ (u : x.H.E), boundedEnergy x D u → CountEntire S u →
        ∀ t : ℝ, |t| ≤ R → ∀ i : ℕ,
          B^i * ‖orderedCount S i (collision x t u)‖ ≤
            C * countMass S B' u * Real.exp (-(i : ℝ)) := by
  let a := 2 * (Real.log B + 1)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have ha : 0 < a := by dsimp [a]; linarith [Real.log_nonneg hB]
  -- The initial norm estimate is squared before applying the envelope.
  let B' := Real.exp ((a+R)/2)
  have hB' : 1 ≤ B' := Real.one_le_exp (by linarith)
  obtain ⟨L, hL, henv⟩ := exists_collision_number_envelope h g hreserve hD ha hR
  refine ⟨B', Real.sqrt L, hB', Real.sqrt_nonneg _, ?_⟩
  intro u huE hu t ht i
  let m := countMass S B' u
  have hm : 0 ≤ m := tsum_nonneg fun j => mul_nonneg (pow_nonneg (zero_le_one.trans hB') j)
    (norm_nonneg _)
  have hSlice (j : ℕ) : x.F.number.P {(j : ℝ)} = orderedCount S j := by
    simp only [hF, orderedCount, Sectors.fock]
  have hExp (b : ℝ) (j : ℕ) : (Real.exp (b * (j : ℝ)))^2 = Real.exp ((2*b)*j) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hInit (j : ℕ) : ‖x.F.number.P {(j : ℝ)} u‖^2 ≤ m^2 * Real.exp (-(a+R)*j) := by
    have hTerm : (B')^j * ‖orderedCount S j u‖ ≤ m :=
      (hu B' hB').le_tsum j (fun k _ => mul_nonneg
        (pow_nonneg (zero_le_one.trans hB') k) (norm_nonneg _))
    have hPow : (B')^j = Real.exp (((a+R)/2) * j) := by
      dsimp [B']
      rw [mul_comm, Real.exp_nat_mul]
    have hNorm : ‖orderedCount S j u‖ ≤ m * Real.exp (-(a+R)/2 * j) := by
      rw [hPow] at hTerm
      calc
        _ = (Real.exp (((a+R)/2) * j) * ‖orderedCount S j u‖) *
              Real.exp (-(a+R)/2 * j) := by
          rw [mul_comm (Real.exp (((a+R)/2) * j)), mul_assoc, ← Real.exp_add]
          rw [show (a+R)/2 * j + -(a+R)/2 * j = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hTerm (Real.exp_nonneg _)
    rw [hSlice]
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq ?_
    rw [mul_pow, hExp, show 2 * (-(a+R)/2) = -(a+R) by ring]
  have hsquared := henv u (m^2) (sq_nonneg _) huE hInit t ht i
  rw [hSlice] at hsquared
  have hnorm : ‖orderedCount S i (collision x t u)‖ ≤ Real.sqrt L * m * Real.exp (-a/2 * i) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hL, hExp, show 2 * (-a/2) = -a by ring]
    exact hsquared
  have hScale : B^i * Real.exp (-a/2 * i) = Real.exp (-(i : ℝ)) := by
    rw [show B^i = Real.exp (Real.log B * i) by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hB₀],
      ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  calc
    _ ≤ B^i * (Real.sqrt L * m * Real.exp (-a/2 * i)) :=
      mul_le_mul_of_nonneg_left hnorm (pow_nonneg hB₀.le _)
    _ = _ := by rw [← hScale]; ring

/-- On any compact time interval, a larger input count mass controls
the output count mass at the requested weight on the fixed energy band. -/
theorem exists_collision_countMass_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D B R : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B) (hR : 0 < R) :
    ∃ B' C : ℝ, 1 ≤ B' ∧ 0 ≤ C ∧
      ∀ (u : x.H.E), boundedEnergy x D u → CountEntire S u →
        ∀ t : ℝ, |t| ≤ R →
          Summable (fun i : ℕ => B^i * ‖orderedCount S i (collision x t u)‖) ∧
            countMass S B (collision x t u) ≤ C * countMass S B' u := by
  obtain ⟨B', L, hB', hL, hSlice⟩ :=
    exists_collision_weighted_slice_bound S hF h g hreserve hD hB hR
  let q := ∑' i : ℕ, Real.exp (-(i : ℝ))
  refine ⟨B', L*q, hB', mul_nonneg hL (tsum_nonneg fun _ => Real.exp_nonneg _), ?_⟩
  intro u huE hu t ht
  have hs := Real.summable_exp_neg_nat.mul_left (L * countMass S B' u)
  have hsum := hs.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (zero_le_one.trans hB) i) (norm_nonneg _))
    (hSlice u huE hu t ht)
  refine ⟨hsum, (hsum.tsum_le_tsum (hSlice u huE hu t ht) hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  change _ * q = _
  ring

/-- The full collision orbit of a count-entire vector in a finite energy band
is count-entire at every time. -/
theorem collision_countEntire (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D : ℝ} (hD : 0 ≤ D)
    {u : x.H.E} (huE : boundedEnergy x D u) (hu : CountEntire S u) (t : ℝ) :
    CountEntire S (collision x t u) := by
  intro B hB
  obtain ⟨B', C, _, _, hmass⟩ := exists_collision_countMass_bound S hF h g hreserve hD hB
    (show 0 < |t|+1 by positivity)
  exact (hmass u huE hu t (le_add_of_nonneg_right zero_le_one)).1

private theorem clusterContinuity_eventually_in_band {t R : ℝ} (ht : |t| < R) :
    ∀ᶠ s in 𝓝 t, |s| ≤ R := by
  have hb : ∀ᶠ s in 𝓝 t, s ∈ Icc (-R) R := Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2
  exact hb.mono fun _ hs => abs_le.mpr hs

private theorem tendsto_countMass_of_geometric_bound (S : Sectors x.H) {B L : ℝ}
    (hB : 1 ≤ B) {l : Filter ℝ} {w : ℝ → x.H.E}
    (hw : Tendsto w l (𝓝 0))
    (hdom : ∀ᶠ t in l, ∀ i : ℕ, B^i * ‖orderedCount S i (w t)‖ ≤ L * Real.exp (-(i : ℝ))) :
    Tendsto (fun t => countMass S B (w t)) l (𝓝 0) := by
  have hpoint (i : ℕ) : Tendsto (fun t => B^i * ‖orderedCount S i (w t)‖) l (𝓝 0) := by
    have hv := ((orderedCount S i).continuous.tendsto 0).comp hw
    simpa only [Function.comp_def, map_zero, norm_zero, mul_zero] using hv.norm.const_mul (B^i)
  have hnorm : ∀ᶠ t in l, ∀ i : ℕ,
      ‖B^i * ‖orderedCount S i (w t)‖‖ ≤ L * Real.exp (-(i : ℝ)) := by
    filter_upwards [hdom] with t ht i
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hB) i) (norm_nonneg _))]
    exact ht i
  simpa only [countMass, tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g := fun _ : ℕ => (0 : ℝ)) (Real.summable_exp_neg_nat.mul_left L) hpoint hnorm

/-- The orbit is continuous in each weighted count mass. -/
theorem tendsto_collision_countMass_sub (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B)
    {u : x.H.E} (huE : boundedEnergy x D u) (hu : CountEntire S u) (t : ℝ) :
    Tendsto (fun s => countMass S B (collision x s u - collision x t u)) (𝓝 t) (𝓝 0) := by
  let R := |t|+1
  have ht : |t| < R := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨B', L, _, _, hEnv⟩ := exists_collision_weighted_slice_bound S hF h g hreserve hD hB
    ((abs_nonneg t).trans_lt ht)
  have hcont : Tendsto (fun s => collision x s u - collision x t u) (𝓝 t) (𝓝 0) := by
    simpa only [collisionUnitary_apply, sub_self] using
      ((collisionOrbit_continuous x u).tendsto t).sub
        (tendsto_const_nhds (x := collision x t u))
  apply tendsto_countMass_of_geometric_bound S hB (L := 2 * (L * countMass S B' u)) hcont
  filter_upwards [clusterContinuity_eventually_in_band ht] with s hs i
  rw [map_sub]
  calc
    _ ≤ B^i * (‖orderedCount S i (collision x s u)‖ + ‖orderedCount S i (collision x t u)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (zero_le_one.trans hB) _)
    _ ≤ _ := by
      rw [mul_add]
      exact (add_le_add (hEnv u huE hu s hs i) (hEnv u huE hu t ht.le i)).trans_eq (by ring)

/-- The real difference quotient converges in every weighted count mass to
the signed spectral derivative of the collision group. The graph is for
the signed frequency generator used by `collisionUnitary_deriv`. -/
theorem tendsto_collision_countMass_slope_sub (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B)
    {u y : x.H.E} (huE : boundedEnergy x D u) (hu : CountEntire S u)
    (hy : Graph x.K.operator u y) (t : ℝ) :
    Tendsto (fun s => countMass S B (((s-t)⁻¹ : ℝ) • (collision x s u - collision x t u) -
      Complex.I • collision x t y)) (𝓝[≠] t) (𝓝 0) := by
  obtain ⟨_, _, hGraph⟩ := exists_collision_countMass_graph_bound S hF h g hreserve hD hB
  obtain ⟨z, hz, hzE, hzEnt, _⟩ := hGraph u huE hu
  have he := graphUnique hz hy
  rw [he] at hzE hzEnt
  let R := |t|+1
  have ht : |t| < R := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨B', L, _, _, hEnv⟩ := exists_collision_weighted_slice_bound S hF h g hreserve hD hB
    ((abs_nonneg t).trans_lt ht)
  let M := L * countMass S B' y
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hderiv (r : ℝ) :
      HasDerivAt (fun s : ℝ => collision x s u) (Complex.I • collision x r y) r :=
    collisionUnitary_deriv hy r
  have htend : Tendsto
      (fun s => ((s-t)⁻¹ : ℝ) • (collision x s u - collision x t u) -
        Complex.I • collision x t y) (𝓝[≠] t) (𝓝 0) := by
    simpa only [slope, vsub_eq_sub, sub_self] using (hderiv t).tendsto_slope.sub
      (tendsto_const_nhds (x := Complex.I • collision x t y))
  apply tendsto_countMass_of_geometric_bound S hB (L := 2*M) htend
  have hband : ∀ᶠ s in 𝓝[≠] t, |s| ≤ R :=
    nhdsWithin_le_nhds (clusterContinuity_eventually_in_band ht)
  filter_upwards [hband, self_mem_nhdsWithin] with s hs hst i
  let P := orderedCount S i
  let F (r : ℝ) := P (collision x r u)
  let E := M * Real.exp (-(i : ℝ))
  have he₀ (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖P (Complex.I • collision x r y)‖ ≤ E / B^i := by
    rw [le_div_iff₀ (pow_pos hB₀ i), map_smul, norm_smul, Complex.norm_I, one_mul, mul_comm]
    exact hEnv y hzE hzEnt r (abs_le.mpr hr) i
  have hF (r : ℝ) : HasDerivAt F (P (Complex.I • collision x r y)) r :=
    ((P.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt r (hderiv r)
  -- The mean-value estimate gives a summable bound independent of the time increment.
  have hstep : ‖F s - F t‖ ≤ E / B^i * ‖s-t‖ :=
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hF r).hasDerivWithinAt) he₀ (abs_le.mp ht.le) (abs_le.mp hs)
  have hquot : ‖((s-t)⁻¹ : ℝ) • (F s - F t)‖ ≤ E / B^i := by
    have hne : s ≠ t := hst
    have hpos : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [norm_smul, norm_inv]
    calc
      _ ≤ ‖s-t‖⁻¹ * (E / B^i * ‖s-t‖) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
      _ = _ := by rw [mul_comm (E / B^i) _, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have herror : ‖P (((s-t)⁻¹ : ℝ) • (collision x s u - collision x t u) -
      Complex.I • collision x t y)‖ ≤ E / B^i + E / B^i := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, map_sub]
    change ‖((s-t)⁻¹ : ℝ) • (F s - F t) - P (Complex.I • collision x t y)‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add hquot (he₀ t (abs_le.mp ht.le)))
  calc
    _ ≤ B^i * (E / B^i + E / B^i) := mul_le_mul_of_nonneg_left herror (pow_nonneg hB₀.le _)
    _ = (2*M) * Real.exp (-(i : ℝ)) := by field_simp [hB₀.ne']; ring

end QG.Scalar.Scattering
