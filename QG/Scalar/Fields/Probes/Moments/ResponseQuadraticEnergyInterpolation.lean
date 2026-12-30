import QG.Spectral.Powers

/-! Polynomial energy propagation from the first-graph conjugation and
    bounded propagation at two sufficiently short dates. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Recognition QG.Spectral

/-- Quadratic interpolation of the first shifted energy after unitary
    conjugation, with samples at zero and two opposite nonzero dates. -/
def FirstEnergyInterpolation {H : Hilbert} (E : Spectrum H)
    (U : ℝ → Unitary H H) (s : ℝ) : Prop :=
  ∀ (t : ℝ) {v j a b : H.E}, Graph (E.power 1) v j →
    Graph (E.power 1) (U s v) (U s a) →
    Graph (E.power 1) (U (-s) v) (U (-s) b) →
    let r := t / s
    Graph (E.power 1) (U t v)
      (U t (((1 - (r^2 : ℝ) : ℝ) : ℂ) • j +
        (((r^2 + r) / 2 : ℝ) : ℂ) • a + (((r^2 - r) / 2 : ℝ) : ℂ) • b))

private theorem sample_conjugated_graph {H : Hilbert} {E : Spectrum H}
    (hE : E.nonnegative) (U : ℝ → Unitary H H) (s M : ℝ) (m : ℕ)
    (hM : 0 ≤ M)
    (hf : ∀ {v z : H.E}, Graph (E.power (m+1 : ℕ)) v z →
      E.graphBound (m+1 : ℕ) (U s v) (M * ‖z‖))
    (hb : ∀ {v z : H.E}, Graph (E.power m) v z →
      E.graphBound m ((U s).symm v) (M * ‖z‖))
    {v z : H.E} (hz : Graph (E.power (m+1 : ℕ)) v z) :
    ∃ y, Graph (E.power 1) (U s v) (U s y) ∧
      E.graphBound m y (M^2 * ‖z‖) := by
  obtain ⟨u, hu, hun⟩ := hf hz
  have hcast : ((m+1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
  rw [hcast] at hu
  obtain ⟨w, hw, hw'⟩ := (powerAdd hE 1 (Nat.cast_nonneg m) _ _).mp hu
  obtain ⟨q, hq, hqn⟩ := hb hw'
  refine ⟨(U s).symm w, ?_, q, hq, ?_⟩
  · simpa only [LinearIsometryEquiv.apply_symm_apply] using hw
  · exact hqn.trans ((mul_le_mul_of_nonneg_left hun hM).trans_eq (by ring))

/-- A quadratic first-energy conjugation gives a polynomial bound at arbitrary
    dates. The only quantitative input is a graph price at the two sampling
    dates and their inverses. -/
theorem response_quadratic_energy_interpolate {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (U : ℝ → Unitary H H)
    (hU : ∀ t : ℝ, (U t).symm = U (-t))
    (s : ℝ) (hs : 0 < s) (M : ℝ) (hM : 1 ≤ M)
    (n : ℕ)
    (hShort : ∀ j ≤ n, ∀ p : ℝ, |p| = s → ∀ {v z : H.E},
      Graph (E.power j) v z → E.graphBound j (U p v) (M * ‖z‖))
    (hFirst : FirstEnergyInterpolation E U s)
    (t : ℝ) {v z : H.E} (hz : Graph (E.power n) v z) :
    E.graphBound n (U t v) (((1 + M^2) * (1 + |t / s|)^2)^n * ‖z‖) := by
  let A := (1 + M^2) * (1 + |t / s|)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  induction n generalizing v z with
  | zero =>
    rw [Nat.cast_zero, powerZero] at hz
    refine ⟨U t v, ?_, ?_⟩
    · rw [Nat.cast_zero, powerZero]
    · rw [(U t).norm_map, hz]
      simp
  | succ m ih =>
    have hPos : |s| = s := abs_of_pos hs
    have hNeg : |-s| = s := (abs_neg s).trans hPos
    have hMn : 0 ≤ M := zero_le_one.trans hM
    obtain ⟨a, ha, a', ha', han⟩ := sample_conjugated_graph hE U s M m hMn
      (hShort (m+1) le_rfl s hPos) (by
        rw [hU]
        exact hShort m (Nat.le_succ m) (-s) hNeg) hz
    obtain ⟨b, hb, b', hb', hbn⟩ := sample_conjugated_graph hE U (-s) M m hMn
      (hShort (m+1) le_rfl (-s) hNeg) (by
        rw [hU, neg_neg]
        exact hShort m (Nat.le_succ m) s hPos) hz
    have hcast : ((m+1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
    have hz' : Graph (E.power (1 + (m : ℝ))) v z := by rwa [← hcast]
    obtain ⟨j, hj, hj'⟩ := (powerAdd hE 1 (Nat.cast_nonneg m) v z).mp hz'
    let r := t / s
    let d : ℝ := 1 - r^2
    let e : ℝ := (r^2+r)/2
    let f : ℝ := (r^2-r)/2
    let w := (d : ℂ) • j + (e : ℂ) • a + (f : ℂ) • b
    let q := (d : ℂ) • z + (e : ℂ) • a' + (f : ℂ) • b'
    have hw : Graph (E.power m) w q :=
      graphMem.mpr ((E.power m).graph.add_mem ((E.power m).graph.add_mem
        ((E.power m).graph.smul_mem (d : ℂ) (graphMem.mp hj'))
        ((E.power m).graph.smul_mem (e : ℂ) (graphMem.mp ha')))
        ((E.power m).graph.smul_mem (f : ℂ) (graphMem.mp hb')))
    obtain ⟨y, hy, hyn⟩ := ih (fun k hk => hShort k (hk.trans (Nat.le_succ m))) hw
    refine ⟨y, ?_, ?_⟩
    · rw [hcast]
      exact (powerAdd hE 1 (Nat.cast_nonneg m) _ _).mpr ⟨U t w, hFirst t hj ha hb, hy⟩
    · have hd : |d| ≤ 1 + r^2 := by
        change |1 + -(r^2)| ≤ 1 + r^2
        have h := abs_add_le (1 : ℝ) (-(r^2))
        rw [abs_one, abs_neg, abs_pow, sq_abs] at h
        exact h
      have he : |e| ≤ (r^2 + |r|)/2 := by
        rw [show e = (r^2+r)/2 from rfl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        have h := abs_add_le (r^2) r
        rw [abs_pow, sq_abs] at h
        exact h
      have hf : |f| ≤ (r^2 + |r|)/2 := by
        rw [show f = (r^2-r)/2 from rfl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        have h := abs_add_le (r^2) (-r)
        rw [abs_pow, sq_abs, abs_neg] at h
        exact h
      have hq : ‖q‖ ≤ A * ‖z‖ := calc
        _ ≤ (‖(d : ℂ) • z‖ + ‖(e : ℂ) • a'‖) + ‖(f : ℂ) • b'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = |d| * ‖z‖ + |e| * ‖a'‖ + |f| * ‖b'‖ := by
          simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1+r^2) * ‖z‖ + ((r^2+|r|)/2) * (M^2 * ‖z‖) +
            ((r^2+|r|)/2) * (M^2 * ‖z‖) := by
          gcongr
        _ = (1+r^2+(r^2+|r|)*M^2) * ‖z‖ := by ring
        _ ≤ A * ‖z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          change _ ≤ (1+M^2)*(1+|r|)^2
          rw [show r^2 = |r|^2 by rw [sq_abs]]
          nlinarith [abs_nonneg r, sq_nonneg M, mul_nonneg (sq_nonneg M) (abs_nonneg r)]
      exact hyn.trans ((mul_le_mul_of_nonneg_left hq (pow_nonneg hA m)).trans_eq (by
        change A^m * (A * ‖z‖) = A^(m+1) * ‖z‖
        exact (mul_assoc _ _ _).symm.trans (congrArg (· * ‖z‖) (pow_succ A m).symm)))

end QG.Scalar.Fields
