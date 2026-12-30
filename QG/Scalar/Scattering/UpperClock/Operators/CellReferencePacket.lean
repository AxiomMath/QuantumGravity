import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Fields.Occupation.FockSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay Canonical.CellFrame

variable {c : Constants} {M : UpperMesh} {x : Realized c} {massFloor high : ℝ}

private def positivePairBump (a b : ℝ) (k : Shell 2) : ℝ :=
  (Real.smoothTransition (‖k 0‖ ^ 2 - a ^ 2) *
    Real.smoothTransition (b ^ 2 - ‖k 0‖ ^ 2)) *
  (Real.smoothTransition (‖k 1‖ ^ 2 - a ^ 2) *
    Real.smoothTransition (b ^ 2 - ‖k 1‖ ^ 2)) *
  (Real.smoothTransition (a ^ 2 / 2 + ⟪k 0, k 1⟫_ℝ) *
    Real.smoothTransition (a ^ 2 / 2 - ⟪k 0, k 1⟫_ℝ))

private theorem positivePairBump_smooth (a b : ℝ) (d : ℕ) :
    ContDiff ℝ d (positivePairBump a b) := by
  have h (g : Shell 2 → ℝ) (hg : ContDiff ℝ d g) :
      ContDiff ℝ d (fun k => Real.smoothTransition (g k)) :=
    Real.smoothTransition.contDiff.comp hg
  have hn (i : Fin 2) : ContDiff ℝ d (fun k : Shell 2 => ‖k i‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ i)
  have hi : ContDiff ℝ d (fun k : Shell 2 => ⟪k 0, k 1⟫_ℝ) :=
    ContDiff.inner ℝ (contDiff_apply ℝ _ (0 : Fin 2)) (contDiff_apply ℝ _ (1 : Fin 2))
  exact ((h _ ((hn 0).sub contDiff_const)).mul (h _ (contDiff_const.sub (hn 0)))).mul
    ((h _ ((hn 1).sub contDiff_const)).mul (h _ (contDiff_const.sub (hn 1)))) |>.mul
    ((h _ (contDiff_const.add hi)).mul (h _ (contDiff_const.sub hi)))

private theorem positivePairBump_nonneg (a b : ℝ) (k : Shell 2) :
    0 ≤ positivePairBump a b k := by
  unfold positivePairBump
  repeat' first | apply Real.smoothTransition.nonneg | apply mul_nonneg

private theorem positivePairBump_support {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : Shell 2}
    (hk : positivePairBump a b k ≠ 0) :
    (∀ i, ‖k i‖ ∈ Set.Ioo a b) ∧
    |⟪k 0, k 1⟫_ℝ| < a ^ 2 / 2 := by
  have hp (z : ℝ) (hz : Real.smoothTransition z ≠ 0) : 0 < z :=
    lt_of_not_ge fun h => hz (Real.smoothTransition.zero_of_nonpos h)
  unfold positivePairBump at hk
  obtain ⟨⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩, ⟨h₄, h₅⟩⟩ :=
    mul_ne_zero_iff.mp hk |>.imp
      (fun h => (mul_ne_zero_iff.mp h).imp mul_ne_zero_iff.mp mul_ne_zero_iff.mp)
      mul_ne_zero_iff.mp
  refine ⟨?_, abs_lt.mpr ⟨by linarith [hp _ h₄], by linarith [hp _ h₅]⟩⟩
  have bounds (t : ℝ) (ht : 0 ≤ t) (hl : 0 < t ^ 2 - a ^ 2)
      (hu : 0 < b ^ 2 - t ^ 2) : t ∈ Set.Ioo a b :=
    ⟨lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ ht h 2)) (by linarith),
      lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ (ha.trans hab).le h 2)) (by linarith)⟩
  intro i
  fin_cases i
  · exact bounds _ (norm_nonneg _) (hp _ h₀) (hp _ h₁)
  · exact bounds _ (norm_nonneg _) (hp _ h₂) (hp _ h₃)

private theorem positivePairBump_compact {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    HasCompactSupport (positivePairBump a b) := by
  refine (isCompact_closedBall (0 : Shell 2) b).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (ha.trans hab).le]
  exact fun i => ((positivePairBump_support ha hab hk).1 i).2.le

private theorem positivePairBump_exchange (a b : ℝ) (σ : Equiv.Perm (Fin 2)) (k : Shell 2) :
    positivePairBump a b (k ∘ σ) = positivePairBump a b k := by
  have h : σ 0 = 0 ∨ σ 0 = 1 := by
    generalize σ 0 = i
    fin_cases i <;> simp
  rcases h with h | h
  · have h' : σ 1 = 1 := by
      generalize he : σ 1 = i
      fin_cases i
      · have hh : σ 1 = σ 0 := he.trans h.symm
        exact (by decide : (1 : Fin 2) ≠ 0) (σ.injective hh) |>.elim
      · rfl
    simp [positivePairBump, h, h']
  · have h' : σ 1 = 0 := by
      generalize he : σ 1 = i
      fin_cases i
      · rfl
      · have hh : σ 1 = σ 0 := he.trans h.symm
        exact (by decide : (1 : Fin 2) ≠ 0) (σ.injective hh) |>.elim
    simp only [positivePairBump, Function.comp_apply, h, h', real_inner_comm (k 1) (k 0)]
    ring

private theorem fixedTime_inner (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (k l : Space3) :
    ⟪(A.L (nullVec k)).2, (A.L (nullVec l)).2⟫_ℝ = ⟪k, l⟫_ℝ := by
  have htime (q : Space3) : (A.L (nullVec q)).1 = ‖q‖ := by
    have h := A.metric (1, 0) (nullVec q)
    rw [hA] at h
    simpa [minkowski, nullVec] using h
  have hi := A.metric (nullVec k) (nullVec l)
  rw [minkowski, minkowski, htime, htime] at hi
  exact add_left_cancel hi

private theorem fixedTime_norm (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (k : Space3) :
    ‖(A.L (nullVec k)).2‖ = ‖k‖ := by
  have h := fixedTime_inner A hA k k
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
    (le_of_sq_le_sq h.ge (norm_nonneg _))

private theorem energy_pair (k : Shell 2) :
    energy c k = (c.hbar / c.mass) * (‖k 0‖ + ‖k 1‖) := by
  simp only [energy, freeTotal, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

private theorem scalarPair_valid {f : Shell 2 → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (he : ∀ σ : Equiv.Perm (Fin 2), ∀ k, f (k ∘ σ) = f k) :
    SymmetricSector (scalarWave f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    by_cases hs : s = Canonical.CellFrame.allScalar
    · simp only [scalarWave, hs, ite_true]
      exact (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
        (HasCompactSupport.comp_left hc Complex.ofReal_zero)
    · simp [scalarWave, hs]
  · intro σ
    refine Eventually.of_forall fun k s => ?_
    have hs : s ∘ σ = Canonical.CellFrame.allScalar ↔ s = Canonical.CellFrame.allScalar := by
      refine ⟨fun h => ?_, fun h => by subst s; rfl⟩
      funext i
      simpa [Canonical.CellFrame.allScalar] using congrFun h (σ.symm i)
    simp [scalarWave, he, hs]
  · refine Eventually.of_forall fun k i j => ?_
    have hz (r s : Axis) : Function.update i j (tt r s) ≠ Canonical.CellFrame.allScalar := by
      intro h
      have hh := congrFun h j
      simp [tt, sc, Canonical.CellFrame.allScalar] at hh
    simp [Screen, scalarWave, hz]

private theorem scalarPair_realized (x : Realized c) (f : Shell 2 → ℝ)
    (hf : SymmetricSector (scalarWave f)) :
    ∃ v, numberAt x 2 v = v ∧ x.F.wave 2 v =ᵐ[volume] scalarWave f := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  obtain ⟨v, hv, hz⟩ := Fields.single_sector S hf
  refine ⟨v, ?_, hv⟩
  apply wave_extensionality x.F
  intro n
  have hcount := x.F.count {(2 : ℝ)} (measurableSet_singleton _) n v
  by_cases hn : n = 2
  · subst n
    filter_upwards [hcount] with k hc
    simpa [numberAt] using hc
  · filter_upwards [hcount, hz n hn] with k hc h
    change x.F.wave n (numberAt x 2 v) k = _ at hc
    change x.F.wave n v k = 0 at h
    rw [hc, h]
    split <;> rfl

/-- The reference can be prepared in the interior of the first upper energy cell.
Its profile is a normalized nonnegative bump in the two squared radii and the
scalar product, with a fixed angular margin of one half. -/
private def physicalCellReferenceInFirstCell (x : Realized c) (M : UpperMesh) (hm : M.B < massFloor)
    (hh : M.B < high) :
    {r : Reference x M massFloor high //
      ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1)} := by
  let U := min (M.edge 1) (min massFloor high)
  have hU : M.B < U := lt_min (by rw [← M.first]; exact M.ordered (by decide)) (lt_min hm hh)
  have hmass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let t := c.hbar / c.mass
  have ht : 0 < t := div_pos c.quantum hmass
  let L := M.B / (2 * t)
  let R := U / (2 * t)
  have hL : 0 < L := div_pos M.low (by positivity)
  have hLR : L < R := div_lt_div_of_pos_right hU (by positivity)
  let a := (2 * L + R) / 3
  let b := (L + 2 * R) / 3
  have hLa : L < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  have ha : 0 < a := hL.trans hLa
  have hb : 0 < b := ha.trans hab
  let g := positivePairBump a b
  have hg (d : ℕ) : ContDiff ℝ d g := positivePairBump_smooth a b d
  have hgC := positivePairBump_compact ha hab
  let r := (a + b) / 2
  let k₀ : Shell 2 := fun i => r • axis (Fin.castLE (by decide : 2 ≤ 3) i)
  have hr : 0 < r := by dsimp [r]; positivity
  have hkn (i : Fin 2) : ‖k₀ i‖ = r := by
    simp [k₀, norm_smul, Real.norm_of_nonneg hr.le, axis, PiLp.norm_single]
  have hki : ⟪k₀ 0, k₀ 1⟫_ℝ = 0 := by
    simp [k₀, axis, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
  have hgl : 0 < r ^ 2 - a ^ 2 := by
    have h : a < r := by dsimp [r]; linarith
    exact sub_pos.mpr (pow_lt_pow_left₀ h ha.le (by decide))
  have hgu : 0 < b ^ 2 - r ^ 2 := by
    have h : r < b := by dsimp [r]; linarith
    exact sub_pos.mpr (pow_lt_pow_left₀ h hr.le (by decide))
  have hg₀ : g k₀ ≠ 0 := by
    change positivePairBump a b k₀ ≠ 0
    rw [positivePairBump, hkn, hkn, hki, add_zero, sub_zero]
    apply ne_of_gt
    exact mul_pos
      (mul_pos
        (mul_pos (Real.smoothTransition.pos_of_pos hgl) (Real.smoothTransition.pos_of_pos hgu))
        (mul_pos (Real.smoothTransition.pos_of_pos hgl) (Real.smoothTransition.pos_of_pos hgu)))
      (mul_pos (Real.smoothTransition.pos_of_pos (by positivity))
        (Real.smoothTransition.pos_of_pos (by positivity)))
  let N : ℝ := ∫ k, g k ^ 2
  have hN : 0 < N :=
    integral_pos_of_integrable_nonneg_nonzero ((hg 0).continuous.pow 2)
      (((hg 0).continuous.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two, Pi.mul_apply] using hgC.mul_right (f' := g)))
      (fun _ => sq_nonneg _) (pow_ne_zero _ hg₀)
  let f (k : Shell 2) := (Real.sqrt N)⁻¹ * g k
  have hf (d : ℕ) : ContDiff ℝ d f := contDiff_const.mul (hg d)
  have hfC : HasCompactSupport f := hgC.mul_left (f := fun _ => (Real.sqrt N)⁻¹)
  have hfe (σ : Equiv.Perm (Fin 2)) (k : Shell 2) : f (k ∘ σ) = f k := by
    exact congrArg ((Real.sqrt N)⁻¹ * ·) (positivePairBump_exchange a b σ k)
  have hfnonzero (k : Shell 2) (hk : f k ≠ 0) : g k ≠ 0 := fun h => hk (by simp [f, h])
  have hsupport (k : Shell 2) (hk : f k ≠ 0) :
      (∀ i, ‖k i‖ ∈ Set.Ioo a b) ∧ energy c k ∈ Set.Ioo M.B U ∧
      ⟪k 0, k 1⟫_ℝ / (‖k 0‖ * ‖k 1‖) ∈ Set.Icc (-1 + (1/2 : ℝ)) (1 - 1/2) := by
    obtain ⟨hn, hd⟩ := positivePairBump_support ha hab (hfnonzero k hk)
    refine ⟨hn, ?_, ?_⟩
    · rw [energy_pair]
      change M.B < t * (‖k 0‖ + ‖k 1‖) ∧ t * (‖k 0‖ + ‖k 1‖) < U
      have hl : 2 * L < ‖k 0‖ + ‖k 1‖ := by linarith [(hn 0).1, (hn 1).1]
      have hu : ‖k 0‖ + ‖k 1‖ < 2 * R := by linarith [(hn 0).2, (hn 1).2]
      have hTL : t * (2 * L) = M.B := by dsimp [L]; field_simp
      have hTR : t * (2 * R) = U := by dsimp [R]; field_simp
      exact ⟨hTL ▸ mul_lt_mul_of_pos_left hl ht, hTR ▸ mul_lt_mul_of_pos_left hu ht⟩
    · have hp : 0 < ‖k 0‖ * ‖k 1‖ := mul_pos (ha.trans (hn 0).1) (ha.trans (hn 1).1)
      have hs : a ^ 2 ≤ ‖k 0‖ * ‖k 1‖ := by
        rw [pow_two]
        exact mul_le_mul (hn 0).1.le (hn 1).1.le ha.le (norm_nonneg _)
      obtain ⟨hl, hu⟩ := abs_lt.mp hd
      exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩
  have hv := scalarPair_realized x f (scalarPair_valid (hf 0).continuous hfC hfe)
  let v := Classical.choose hv
  refine ⟨{
      profile := f
      smooth := hf
      compact := hfC
      nonneg := fun k => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (positivePairBump_nonneg a b k)
      annulus := Set.Icc a b
      annular := ⟨a, b, ha, hab, rfl⟩
      angleMargin := 1 / 2
      angle := ⟨by norm_num, by norm_num⟩
      support := ?_
      exchange := hfe
      reversed := ?_
      rotations := ?_
      normalized := ?_
      vec := v
      occupied := (Classical.choose_spec hv).1
      wave := (Classical.choose_spec hv).2
      aperture := (64 * b)⁻¹
      aperture_pos := by positivity
      contrast := ?_ },
    fun k hk => ⟨(hsupport k hk).2.1.1,
      (hsupport k hk).2.1.2.trans_le (min_le_left _ _)⟩⟩
  · intro k hk
    obtain ⟨hn, hE, hθ⟩ := hsupport k hk
    exact ⟨fun i => ⟨(hn i).1.le, (hn i).2.le⟩,
      ⟨hE.1, hE.2.trans_le (min_le_right _ _)⟩, hθ⟩
  · intro k
    simp [f, g, positivePairBump]
  · intro A hA k
    simp only [f, g, positivePairBump, fixedTime_norm A hA, fixedTime_inner A hA]
  · simp only [f, mul_pow, integral_const_mul]
    change (Real.sqrt N)⁻¹ ^ 2 * N = 1
    rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  · intro k hk y hy
    let phase := ⟪k 0 + k 1, y.2⟫_ℝ - (‖k 0‖ + ‖k 1‖) * y.1
    have hθ : 1 - Real.cos phase ≤ |phase| := by
      exact (le_abs_self (1 - Real.cos phase)).trans (by
        simpa only [Real.cos_zero, zero_sub, abs_neg, sub_zero] using
          (Real.abs_cos_sub_cos_le 0 phase))
    refine hθ.trans ?_
    have hp : |phase| ≤ 4 * b * ‖y‖ := by
      have hn := (hsupport k hk).1
      have hK : ‖k 0‖ + ‖k 1‖ ≤ 2 * b := by linarith [(hn 0).2, (hn 1).2]
      have h₀ : |y.1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_fst_le y
      have h₁ : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
      calc
        |phase| ≤ |⟪k 0 + k 1, y.2⟫_ℝ| + |(‖k 0‖ + ‖k 1‖) * y.1| := abs_sub _ _
        _ ≤ (2 * b) * ‖y‖ + (2 * b) * ‖y‖ := by
          apply add_le_add
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul ((norm_add_le _ _).trans hK) h₁ (norm_nonneg _) (by positivity))
          · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖k 0‖ + ‖k 1‖)]
            exact mul_le_mul hK h₀ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine hp.trans (le_of_lt ?_)
    calc
      4 * b * ‖y‖ < (4 * b) * (64 * b)⁻¹ := mul_lt_mul_of_pos_left hy (by positivity)
      _ = (1 / 2 : ℝ) / 8 := by field_simp; ring

/-- The physical two-scalar reference for the frame comparison. -/
def physicalCellReference (x : Realized c) (M : UpperMesh) (hm : M.B < massFloor)
    (hh : M.B < high) : Reference x M massFloor high :=
  (physicalCellReferenceInFirstCell x M hm hh).1

theorem physicalCellReference_firstCell (x : Realized c) (M : UpperMesh)
    (hm : M.B < massFloor) (hh : M.B < high) {k : Shell 2}
    (hk : (physicalCellReference x M hm hh).profile k ≠ 0) :
    energy c k ∈ Set.Ioo M.B (M.edge 1) :=
  (physicalCellReferenceInFirstCell x M hm hh).2 k hk

end QG.Scalar.Scattering
