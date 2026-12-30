import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick
import QG.Scalar.Scattering.SoftLimits.Packets.HardMarks

/-! Literal logarithmic dilation of the original scalar mark. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private markFraction_smul from QG.Scalar.Scattering.SoftLimits.Packets.HardMarks
private theorem measurable_parameter_real_deriv {Y : Type*} [MeasurableSpace Y]
    (F : ℝ → Y → ℝ) (hM : Measurable (fun z : ℝ × Y => F z.1 z.2))
    (hD : ∀ y, Differentiable ℝ (fun t => F t y)) :
    Measurable (fun z : ℝ × Y => deriv (fun t => F t z.2) z.1) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun h z => h⁻¹ • (F (z.1+h) z.2 - F z.1 z.2)) ?_ ?_
  · intro h
    have hh : Measurable (fun _ : ℝ × Y => (h⁻¹ : ℝ)) := measurable_const
    exact hh.smul
      ((hM.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hM)
  · rw [tendsto_pi_nhds]
    intro z
    exact ((hD z.2 z.1).hasDerivAt).tendsto_slope_zero_right


private theorem boostTo_dilate {s : ℝ} (hs : 0 < s) (P Q : Four) :
    boostTo (s • P) (s • Q) = s • boostTo P Q := by
  apply Prod.ext
  · simp only [boostTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, invariantMass_smul s hs.le,
      real_inner_smul_left, real_inner_smul_right]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hs.ne']
  · simp only [boostTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, invariantMass_smul s hs.le,
      real_inner_smul_left, real_inner_smul_right, smul_add, smul_smul, ← mul_add]
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hs.ne']

private theorem rest_dilate {s : ℝ} (hs : 0 < s) (P Q : Four) :
    rest (s • P) (s • Q) = s • rest P Q := by
  simpa only [rest, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_neg] using
    boostTo_dilate hs (P.1,-P.2) Q

private theorem unitDirection_dilate {s : ℝ} (hs : 0 < s) (v : Space3) :
    unitDirection (s • v) = unitDirection v := by
  simp only [unitDirection, norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

private theorem Tsoft_dilate {s : ℝ} (hs : 0 < s) (v : Four) (l : Space3) :
    Tsoft (s • v) l = s • Tsoft v l := by
  have hmat : (Matrix.of fun i j => (s • v).2 i * (s • v).2 j) =
      s^2 • (Matrix.of fun i j => v.2 i * v.2 j) := by
    ext i j
    simp only [Prod.smul_snd, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  rw [Tsoft, hmat, show (s • v).1 - ⟪(s • v).2,l⟫_ℝ = s * (v.1 - ⟪v.2,l⟫_ℝ) by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left, mul_sub]]
  have hTT (d : ℝ) (T : Mat3) : TTproject l (d • T) = d • TTproject l T := by
    simp only [TTproject, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_sub, smul_smul, smul_eq_mul]
    congr 1
    ring
  unfold Tsoft
  rw [hTT, smul_smul, mul_inv_rev, smul_smul]
  congr 1
  field_simp [hs.ne']

private theorem softSum_dilate (c : Constants) {s : ℝ} (hs : 0 < s) (P : Four)
    (n l : Space3) : softSum c (s • P) n l = s • softSum c P n l := by
  have hop (j : Fin 2) :
      opposite (s * invariantMass P) n j = s • opposite (invariantMass P) n j := by
    fin_cases j
    · change (s * invariantMass P/2) • n = s • ((invariantMass P/2) • n)
      rw [smul_smul, mul_div_assoc]
    · change (-(s * invariantMass P)/2) • n = s • ((-invariantMass P/2) • n)
      rw [smul_smul]
      congr 1
      ring
  simp only [softSum, invariantMass_smul s hs.le, hop, nullVec_smul_nonneg hs.le,
    boostTo_dilate hs, Tsoft_dilate hs, ← Finset.smul_sum, smul_smul]
  rw [mul_comm s]

private def originalMarkCosine (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  let P := total p
  let B := rest P (P - nullVec (q a))
  ⟪unitDirection (rest P (nullVec (p 0))).2,
    unitDirection (rest B (rest P (nullVec (q (a+1))))).2⟫_ℝ

private def originalMarkShape (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i j : Axis) : ℝ :=
  let P := total p
  let k := q a
  let l := unitDirection k
  let B := rest P (P - nullVec k)
  let n := unitDirection (rest P (nullVec (p 0))).2
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  let b := originalMarkCosine p q a
  let r := (1-b)/2
  let d := r*(1-r)
  ((c.vertex * invariantMass P)^2 / 8 * (d⁻¹ - 2 + d)) *
    (softSum c P n l - softSum c P n' l) i j / ‖k‖ / Real.sqrt 3

private theorem originalMarkCosine_dilate (p : Shell 2) (q : Shell 3) (a : Fin 3)
    {s : ℝ} (hs : 0 < s) : originalMarkCosine (s • p) (s • q) a = originalMarkCosine p q a := by
  simp only [originalMarkCosine, total_smul s hs.le, Pi.smul_apply, nullVec_smul_nonneg hs.le,
    ← smul_sub, rest_dilate hs, Prod.smul_snd, unitDirection_dilate hs]

private theorem originalMarkShape_dilate (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i j : Axis) {s : ℝ} (hs : 0 < s) :
    originalMarkShape c (s • p) (s • q) a i j = s^2 * originalMarkShape c p q a i j := by
  simp only [originalMarkShape, originalMarkCosine_dilate p q a hs,
    total_smul s hs.le, invariantMass_smul s hs.le, Pi.smul_apply, nullVec_smul_nonneg hs.le,
    ← smul_sub, rest_dilate hs, Prod.smul_snd, unitDirection_dilate hs, softSum_dilate c hs,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs.le]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  field_simp [hs.ne']

/-- Only the three scalar windows move in the common conserving shape,
apart from the cubic dilation factor including the transported measure. -/
private def originalMarkLogWindow (A : CollisionData) (t ρ b h : ℝ) : ℝ :=
  Real.exp (3*h) * A.ceiling (t * Real.exp h) *
    A.χ ((1 - b^2) * (1 - (Real.log t + h))) * A.ratio (t * Real.exp h) ρ

private theorem originalMark_eq_shape (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i j : Axis) :
    let t := invariantMass (total p) / c.mass
    originalMark A c p q a i j =
      A.ceiling t * A.χ ((1-(originalMarkCosine p q a)^2)*(1+|Real.log t|)) *
        A.ratio t (markedRho p q a) * originalMarkShape c p q a i j := by
  unfold originalMark originalMarkShape originalMarkCosine markedRho
  dsimp only
  ring

private theorem originalMark_dilate_logWindow (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis)
    (hp : total p ∈ futureCone) (h : ℝ) :
    Real.exp h * originalMark A c (Real.exp h • p) (Real.exp h • q) a i j =
      originalMarkLogWindow A (invariantMass (total p) / c.mass)
        (markedRho p q a) (originalMarkCosine p q a) h *
        originalMarkShape c p q a i j := by
  let s := Real.exp h
  have hs : 0 < s := Real.exp_pos _
  let t := invariantMass (total p) / c.mass
  have ht : 0 < t := div_pos (invariantMass_pos_of_future _ hp) (planck_pos c)
  have hρ : markedRho (s • p) (s • q) a = markedRho p q a :=
    markFraction_smul s hs p q a
  have hm : invariantMass (total (s • p)) / c.mass = t*s := by
    rw [total_smul s hs.le, invariantMass_smul s hs.le]
    unfold t
    ring
  change s * originalMark A c (s • p) (s • q) a i j = _
  rw [originalMark_eq_shape, hm, hρ, originalMarkCosine_dilate p q a hs,
    originalMarkShape_dilate c p q a i j hs]
  unfold originalMarkLogWindow
  change s * (A.ceiling (t*s) * A.χ ((1-(originalMarkCosine p q a)^2) *
    (1 + |Real.log (t*s)|)) * A.ratio (t*s) (markedRho p q a) *
      (s^2 * originalMarkShape c p q a i j)) =
    Real.exp (3*h) * A.ceiling (t*s) * A.χ ((1-(originalMarkCosine p q a)^2) *
      (1 - (Real.log t+h))) * A.ratio (t*s) (markedRho p q a) *
        originalMarkShape c p q a i j
  by_cases hc : t*s < 1/2
  · have hexp : Real.exp (3*h) = s * s^2 := by
      rw [show 3*h = h + (2 : ℕ)*h by push_cast; ring, Real.exp_add, Real.exp_nat_mul]
    rw [abs_of_neg (Real.log_neg (mul_pos ht hs) (hc.trans (by norm_num))),
      Real.log_mul ht.ne' hs.ne', show Real.log s = h from Real.log_exp h, hexp]
    rw [sub_eq_add_neg (1 : ℝ) (Real.log t + h)]
    ring
  · rw [A.windows.2.2.1 _ (le_of_not_gt hc)]
    simp only [mul_zero, zero_mul]

private theorem contDiff_originalMarkLogWindow (A : CollisionData)
    (t ρ b : ℝ) (ht : 0 < t) (order : ℕ) :
    ContDiff ℝ order (originalMarkLogWindow A t ρ b) := by
  unfold originalMarkLogWindow
  have hR : ContDiff ℝ order (fun h : ℝ => A.ratio (t * Real.exp h) ρ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro h
    have hm : (t * Real.exp h, ρ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
      ⟨mul_pos ht (Real.exp_pos _), mem_univ _⟩
    have hs : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    change ContDiffAt ℝ order
      (Function.uncurry A.ratio ∘ (fun u : ℝ => (t * Real.exp u, ρ))) h
    exact (((A.windows.1 order).1 _ hm).contDiffAt (hs.mem_nhds hm)).comp h (by fun_prop)
  exact (((by fun_prop : ContDiff ℝ order (fun h : ℝ => Real.exp (3*h))).mul
    ((A.windows.1 order).2.comp (by fun_prop))).mul
    ((A.smooth order).comp (by fun_prop))).mul hR

theorem contDiff_originalMarkLogSlot (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis)
    (hp : total p ∈ futureCone) (order : ℕ) :
    ContDiff ℝ order (fun h : ℝ => Real.exp h * originalMark A c (Real.exp h • p)
      (Real.exp h • q) a i j) := by
  simp_rw [originalMark_dilate_logWindow A c p q a i j hp]
  exact (contDiff_originalMarkLogWindow A _ _ _
    (div_pos (invariantMass_pos_of_future _ hp) (planck_pos c)) order).mul contDiff_const

/-- The original marked slot under logarithmic dilation, including the
mass factor from transporting the Wick coefficient to unit rest. -/
def originalMarkRelativeLogSlot (A : CollisionData) (c : Constants) (order : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) : ℝ :=
  if total p ∈ futureCone then
    iteratedDeriv order (fun h : ℝ => Real.exp h *
      originalMark A c (Real.exp h • p) (Real.exp h • q) a i j) 0
  else 0

theorem originalMarkRelativeLogSlot_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) :
    originalMarkRelativeLogSlot A c 0 p q a i j = originalMark A c p q a i j := by
  by_cases hp : total p ∈ futureCone
  · simp [originalMarkRelativeLogSlot, hp]
  have hm : invariantMass (total p) = 0 := by
    have h := Real.sqrt_nonneg (-minkowski (total p) (total p))
    by_contra hne
    exact hp (ordinary_total_future_of_mass_pos p (lt_of_le_of_ne h (fun hzero => hne hzero.symm)))
  simp [originalMarkRelativeLogSlot, hp, originalMark, hm]

set_option maxHeartbeats 800000 in
theorem measurable_originalMarkRelativeLogSlot (A : CollisionData) (c : Constants)
    (order : ℕ) (a : Fin 3) (i j : Axis) :
    Measurable (fun z : Shell 2 × Shell 3 => originalMarkRelativeLogSlot A c order z.1 z.2 a i j) := by
  let F (h : ℝ) (z : Shell 2 × Shell 3) :=
    if total z.1 ∈ futureCone then Real.exp h *
      originalMark A c (Real.exp h • z.1) (Real.exp h • z.2) a i j else 0
  have hM : Measurable (fun w : ℝ × (Shell 2 × Shell 3) => F w.1 w.2) := by
    refine Measurable.ite ?_ ?_ (measurable_const (a := (0 : ℝ)))
    · have ht : Measurable (total : Shell 2 → Four) := by unfold total nullVec; fun_prop
      have hc : MeasurableSet futureCone :=
        measurableSet_lt continuous_snd.norm.measurable measurable_fst
      exact ((ht.comp measurable_fst).comp measurable_snd) hc
    · let X := ℝ × (Shell 2 × Shell 3)
      have he : Measurable (fun w : X => Real.exp w.1) :=
        Real.continuous_exp.measurable.comp measurable_fst
      have hp : Measurable (fun w : X => w.2.1) := measurable_fst.comp measurable_snd
      have hq : Measurable (fun w : X => w.2.2) := measurable_snd.comp measurable_snd
      have hsp : Measurable (fun w : X => Real.exp w.1 • w.2.1) := he.smul hp
      have hsq : Measurable (fun w : X => Real.exp w.1 • w.2.2) := he.smul hq
      let K (z : Shell 2 × Shell 3) := originalMark A c z.1 z.2 a i j
      let g (w : X) : Shell 2 × Shell 3 := (Real.exp w.1 • w.2.1, Real.exp w.1 • w.2.2)
      have hg : Measurable g := hsp.prodMk hsq
      have hKm : Measurable K := measurable_originalMark A c a i j
      have hK : Measurable (K ∘ g) := hKm.comp hg
      change Measurable (fun w : X => Real.exp w.1 * (K ∘ g) w)
      exact he.mul hK
  have hS (z : Shell 2 × Shell 3) (k : ℕ) : ContDiff ℝ k (fun h => F h z) := by
    by_cases hz : total z.1 ∈ futureCone
    · simpa only [F, ite_eq_left hz] using contDiff_originalMarkLogSlot A c z.1 z.2 a i j hz k
    · simp [F, hz, contDiff_const]
  have hJ (k : ℕ) :
      Measurable (fun w : ℝ × (Shell 2 × Shell 3) => iteratedDeriv k (fun h => F h w.2) w.1) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hM
    | succ k hk =>
      simp only [iteratedDeriv_succ]
      exact measurable_parameter_real_deriv (fun h z => iteratedDeriv k (fun u => F u z) h)
        hk (fun z => (hS z (k+1)).differentiable_iteratedDeriv' k)
  have he (z : Shell 2 × Shell 3) :
      iteratedDeriv order (fun h => F h z) 0 = originalMarkRelativeLogSlot A c order z.1 z.2 a i j := by
    by_cases hz : total z.1 ∈ futureCone
    · simp only [F, originalMarkRelativeLogSlot, ite_eq_left hz]
    · simp only [F, originalMarkRelativeLogSlot, ite_eq_right hz, iteratedDeriv_fun_const_zero]
  have hzero : Measurable (fun z : Shell 2 × Shell 3 => ((0 : ℝ), z)) :=
    measurable_const.prodMk measurable_id
  simp_rw [← he]
  change Measurable ((fun w : ℝ × (Shell 2 × Shell 3) =>
      iteratedDeriv order (fun h => F h w.2) w.1) ∘
    (fun z : Shell 2 × Shell 3 => ((0 : ℝ), z)))
  exact (hJ order).comp hzero

end QG.Scalar.Scattering
