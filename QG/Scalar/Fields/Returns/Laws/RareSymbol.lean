import QG.ScalarModel.Radiation
import QG.Boson.Cylinder

/-! Pointwise estimates for the tensor projection in the rare charge pair. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel

def transverse (k x : Space3) : Space3 :=
  x - (⟪k, x⟫_ℝ / ‖k‖ ^ 2) • k

theorem real_inner_sum (x y : Space3) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem project_apply (k x : Space3) (i : Axis) :
    ∑ j, Project k i j * x j = transverse k x i := by
  unfold Project transverse
  simp only [Matrix.of_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have h (j : Axis) :
      (kr i j - k i * k j / ‖k‖ ^ 2) * x j =
        kr i j * x j - (k j * x j) * (k i / ‖k‖ ^ 2) := by ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, ← real_inner_sum]
  simp [kr, ite_mul]
  ring

theorem project_symm (k : Space3) (i j : Axis) : Project k i j = Project k j i := by
  simp [Project, kr, eq_comm, mul_comm]

theorem inner_transverse (k x : Space3) (hk : k ≠ 0) :
    ⟪k, transverse k x⟫_ℝ = 0 := by
  rw [transverse, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)), sub_self]

private theorem transverse_sq (k x : Space3) (hk : k ≠ 0) :
    ‖transverse k x‖ ^ 2 = ‖x‖ ^ 2 - ⟪k, x⟫_ℝ ^ 2 / ‖k‖ ^ 2 := by
  rw [transverse, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm x k]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

private theorem transverse_add_self (k p : Space3) (hk : k ≠ 0) :
    transverse k (k + p) = transverse k p := by
  simp only [transverse, inner_add_right, real_inner_self_eq_norm_sq, add_div,
    div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)), add_smul, one_smul]
  abel

theorem project_rank_one (k x : Space3) (hk : k ≠ 0) (i j : Axis) :
    TTproject k (Matrix.of fun a b => x a * x b) i j =
      transverse k x i * transverse k x j - ‖transverse k x‖ ^ 2 / 2 * Project k i j := by
  have h (a b : Axis) :
      (Project k * (Matrix.of fun a b => x a * x b)) a b = transverse k x a * x b := by
    simp_rw [Matrix.mul_apply, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul, project_apply]
  have htrace : (Project k * (Matrix.of fun a b => x a * x b)).trace =
      ‖transverse k x‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, h, ← real_inner_sum, ← real_inner_self_eq_norm_sq]
    rw [transverse, inner_sub_right, real_inner_smul_right]
    have horth := inner_transverse k x hk
    rw [real_inner_comm] at horth
    exact (sub_eq_self.mpr (mul_eq_zero_of_right _ horth)).symm
  have hmul : (Project k * (Matrix.of fun a b => x a * x b) * Project k) i j =
      transverse k x i * transverse k x j := by
    rw [Matrix.mul_apply]
    simp_rw [h, mul_assoc, ← Finset.mul_sum]
    have hterm (b : Axis) : x b * Project k b j = Project k j b * x b := by
      rw [project_symm k b j, mul_comm]
    simp_rw [hterm, project_apply]
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htrace, hmul]

private theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem coord_abs_le (x : Space3) (i : Axis) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem project_abs_le (k : Space3) (i j : Axis) : |Project k i j| ≤ 2 := by
  have h₁ : |kr i j| ≤ 1 := by unfold kr; split <;> norm_num
  have h₂ : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖)]
    apply div_le_one_of_le₀ _ (sq_nonneg ‖k‖)
    simpa only [pow_two] using mul_le_mul (coord_abs_le k i) (coord_abs_le k j)
      (abs_nonneg _) (norm_nonneg k)
  exact (abs_sub_le_add _ _).trans (by linarith)

/-- Every entry of the transverse traceless rank-one symbol is bounded by twice
the squared norm of the transverse component. -/
private theorem tt_rank_one_bound (k x : Space3) (hk : k ≠ 0) (i j : Axis) :
    |TTproject k (Matrix.of fun a b => x a * x b) i j| ≤ 2 * ‖transverse k x‖ ^ 2 := by
  rw [project_rank_one k x hk]
  apply (abs_sub_le_add _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖transverse k x‖ ^ 2 / 2)]
  have h₁ : |transverse k x i| * |transverse k x j| ≤ ‖transverse k x‖ ^ 2 := by
    simpa only [pow_two] using mul_le_mul (coord_abs_le (transverse k x) i)
      (coord_abs_le (transverse k x) j) (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (project_abs_le k i j)
    (by positivity : 0 ≤ ‖transverse k x‖ ^ 2 / 2)
  linarith

/-- A bound uniform over every tensor slot, useful where the total momentum
is in a fixed annulus. -/
theorem rare_tt_abs_le (k l : Space3) (hk : k ≠ 0) (i j : Axis) :
    |TTproject k (Matrix.of fun a b => l a * l b) i j| ≤ 2 * ‖l‖ ^ 2 := by
  apply (tt_rank_one_bound k l hk i j).trans
  have h := div_nonneg (sq_nonneg ⟪k, l⟫_ℝ) (sq_nonneg ‖k‖)
  rw [transverse_sq k l hk]
  linarith

/-- The tensor symbol vanishes to first order in the energy gap, including
on the collinear set. -/
theorem rare_tt_gap_le (k p : Space3) (hk : k ≠ 0) (i j : Axis) :
    let A := ‖k‖ + ‖p‖
    let w := ‖k + p‖
    |TTproject k (Matrix.of fun a b => (k + p) a * (k + p) b) i j| ≤
      2 * (‖p‖ / ‖k‖) * (A + w) * (A - w) := by
  let R := ‖k‖
  let v := ‖p‖
  let w := ‖k + p‖
  let A := R + v
  let u := ⟪k, p⟫_ℝ
  have hR : 0 < R := norm_pos_iff.mpr hk
  have hu : u ≤ R * v := real_inner_le_norm k p
  have hw : w ^ 2 = R ^ 2 + 2 * u + v ^ 2 := norm_add_sq_real k p
  have h₁ : (R * v - u) * (R * v + u) ≤ (R * v - u) * (2 * R * v) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hu)
  have hgap : (A + w) * (A - w) = 2 * (R * v - u) := by
    dsimp only [A]
    nlinarith [hw]
  have hnorm : ‖transverse k (k + p)‖ ^ 2 ≤ (v / R) * (A + w) * (A - w) := by
    rw [transverse_add_self k p hk, transverse_sq k p hk]
    change v ^ 2 - u ^ 2 / R ^ 2 ≤ (v / R) * (A + w) * (A - w)
    calc
      _ = ((R * v - u) * (R * v + u)) / R ^ 2 := by field_simp; ring
      _ ≤ ((R * v - u) * (2 * R * v)) / R ^ 2 := by gcongr
      _ = _ := by rw [mul_assoc (v / R), hgap]; field_simp
  have h := (tt_rank_one_bound k (k + p) hk i j).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  simpa only [mul_assoc] using h

/-- The difference-frequency denominator is bounded through its zero endpoint
with Lean's totalized division. -/
theorem rare_tt_div_gap_le (k p : Space3) (hk : k ≠ 0) (i j : Axis) :
    let A := ‖k‖ + ‖p‖
    let w := ‖k + p‖
    |TTproject k (Matrix.of fun a b => (k + p) a * (k + p) b) i j / (A - w)| ≤
      2 * (‖p‖ / ‖k‖) * (A + w) := by
  dsimp only
  have hw := norm_add_le k p
  rw [abs_div, abs_of_nonneg (sub_nonneg.mpr hw)]
  refine div_le_of_le_mul₀ (sub_nonneg.mpr hw) (by positivity) ?_
  exact rare_tt_gap_le k p hk i j

/-- The sum-frequency denominator carries the full large-momentum decay. -/
theorem rare_tt_div_sum_le (k p : Space3) (hk : k ≠ 0) (i j : Axis) :
    let A := ‖k‖ + ‖p‖
    let w := ‖k + p‖
    |TTproject k (Matrix.of fun a b => (k + p) a * (k + p) b) i j / (A + w)| ≤
      2 * w ^ 2 / (A + w) := by
  dsimp only
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖k‖ + ‖p‖ + ‖k + p‖)]
  gcongr
  exact rare_tt_abs_le k (k + p) hk i j

private theorem dated_labels (d : History) : (dated d).map Prod.fst = d.map Prod.fst := by
  induction d with
  | nil => rfl
  | cons a d ih => simp [dated, ih]

private theorem dated_annular {c : Constants} {d : History} (hd : closing c d)
    (a : Label × ℝ) (ha : a ∈ dated d) : Annular (amplitude c.hbar a.1) := by
  have hm : a.1 ∈ (dated d).map Prod.fst := List.mem_map_of_mem ha
  rw [dated_labels] at hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact hd.1 b hb

private theorem openLeg_annular_terms (c : Constants) (d : History)
    (h : ∀ a ∈ d, Annular (amplitude c.hbar a.1)) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ a ∈ d, ∀ l : Space3,
      ‖l‖ ∉ Set.Icc r R → amplitude c.hbar a.1 l = 0 := by
  induction d with
  | nil => exact ⟨1, 2, by norm_num, by norm_num, by simp⟩
  | cons a d ih =>
    obtain ⟨r, R, hr, hR, htail⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    obtain ⟨r₀, R₀, hr₀, hR₀, hhead⟩ := (h a List.mem_cons_self).2.2
    refine ⟨min r₀ r, max R₀ R, lt_min hr₀ hr, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (hR₀.trans_le (le_max_left _ _))
    · intro b hb l hl
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hhead l (fun hmem => hl ⟨(min_le_left _ _).trans hmem.1, hmem.2.trans (le_max_left _ _)⟩)
      · exact htail b hb l (fun hmem => hl ⟨(min_le_right _ _).trans hmem.1, hmem.2.trans (le_max_right _ _)⟩)

/-- Both signed open legs are supported in the same fixed annulus of total
momentum, for every two-particle energy. -/
theorem openLeg_annular (c : Constants) (d : History) (hd : closing c d) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ (l : Space3) (A : ℝ) (neg : Bool),
      ‖l‖ ∉ Set.Icc r R → openLeg c d l A neg = 0 := by
  obtain ⟨r, R, hr, hR, hs⟩ := openLeg_annular_terms c d hd.1
  refine ⟨r, R, hr, hR, fun l A neg hl => ?_⟩
  have ht (a : Label × ℝ) (ha : a ∈ dated d) : ∃ b ∈ d, b.1 = a.1 := by
    have hm : a.1 ∈ (dated d).map Prod.fst := List.mem_map_of_mem ha
    rw [dated_labels] at hm
    exact List.mem_map.mp hm
  unfold openLeg
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, he⟩ := ht a ha
  have hp := hs b hb l hl
  have hn := hs b hb (-l) (by simpa only [norm_neg] using hl)
  rw [he] at hp hn
  simp [hp, hn]

/-- The pair itself vanishes off the common annulus of the summed momentum. -/
theorem rarePair_annular (c : Constants) (d : History) (hd : closing c d) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ (z : Space3 × Space3) (i j : Axis),
      ‖z.1 + z.2‖ ∉ Set.Icc r R → rarePair c d z i j = 0 := by
  obtain ⟨r, R, hr, hR, hs⟩ := openLeg_annular c d hd
  exact ⟨r, R, hr, hR, fun z i j h => by simp [rarePair, hs _ _ _ h]⟩

private theorem sum_freeFlight_sc (hbar : ℝ) (s : History) (l : Space3) :
    ((s.map fun a => freeFlight a.2 (amplitude hbar a.1)).sum) l sc =
      (s.map fun a => cis (-a.2 * ‖l‖) * amplitude hbar a.1 l sc).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, freeFlight, cis,
      Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, neg_mul, ← mul_assoc]

/-- Free closure makes the positive-frequency leg vanish almost everywhere on
the one-particle mass shell. -/
theorem openLeg_closed_at_shell (c : Constants) (d : History) (hd : closing c d) :
    ∀ᵐ l ∂volume, openLeg c d l ‖l‖ false = 0 := by
  filter_upwards [hd.2] with l hl
  have he := congrFun hl sc
  rw [sum_freeFlight_sc] at he
  simpa only [openLeg, Bool.false_eq_true, ite_false, Pi.zero_apply] using he

private theorem open_leg_sub_bound (hbar : ℝ) (s : History) (l : Space3) (A B : ℝ) :
    ‖(s.map fun a => cis (-a.2 * A) * amplitude hbar a.1 l sc).sum -
      (s.map fun a => cis (-a.2 * B) * amplitude hbar a.1 l sc).sum‖ ≤
      ((s.map fun a => |a.2| * ‖amplitude hbar a.1 l sc‖).sum) * |A - B| := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, add_mul]
    apply (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [← sub_mul, norm_mul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [cis, Recognition.wave, abs_neg] using Boson.wave_sub_bound (-a.2) A B

/-- The positive-frequency quotient has an almost-everywhere bound for every
two-particle energy, including equality with the one-particle energy. -/
theorem openLeg_positive_div_gap_le (c : Constants) (d : History) (hd : closing c d) :
    ∀ᵐ l ∂volume, ∀ A : ℝ,
      ‖openLeg c d l A false / ((A - ‖l‖ : ℝ) : ℂ)‖ ≤
        ((dated d).map fun a => |a.2| * ‖amplitude c.hbar a.1 l sc‖).sum := by
  have hb (l : Space3) : 0 ≤ ((dated d).map fun a => |a.2| * ‖amplitude c.hbar a.1 l sc‖).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    positivity
  filter_upwards [openLeg_closed_at_shell c d hd] with l hl A
  have h := open_leg_sub_bound c.hbar (dated d) l A ‖l‖
  change ‖openLeg c d l A false - openLeg c d l ‖l‖ false‖ ≤ _ at h
  rw [hl, sub_zero] at h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_of_le_mul₀ (abs_nonneg _) (hb l) h

private theorem annular_scalar_bound (f : Amp) (h : Annular f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ‖f l sc‖ ≤ C := by
  obtain ⟨r, R, _, _, hs⟩ := h.2.2
  have hc := (h.2.1 sc 0).continuous.norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) R).bddAbove_image hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun l => ?_⟩
  by_cases hl : ‖l‖ ≤ R
  · exact (hC ⟨l, by simpa using hl, rfl⟩).trans (le_max_left _ _)
  · rw [hs l (fun hmem => hl hmem.2), Pi.zero_apply, norm_zero]
    exact le_max_right _ _

private theorem norm_list_sum_uniform {α β E : Type*} [SeminormedAddCommGroup E]
    (s : List α) (f : α → β → E)
    (h : ∀ a ∈ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f a x‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖(s.map fun a => f a x).sum‖ ≤ B := by
  induction s with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨C, hC, hbC⟩ := h a List.mem_cons_self
    obtain ⟨B, hB, hbB⟩ := ih (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))
    refine ⟨C + B, add_nonneg hC hB, fun x => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (hbC x) (hbB x))

/-- The two open legs are bounded uniformly in momentum, energy, and sign. -/
theorem openLeg_uniform (c : Constants) (d : History) (hd : closing c d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Space3) (A : ℝ) (neg : Bool), ‖openLeg c d l A neg‖ ≤ C := by
  let f (a : Label × ℝ) (x : Space3 × ℝ × Bool) := cis (-a.2 * x.2.1) *
    (if x.2.2 then conj (amplitude c.hbar a.1 (-x.1) sc) else amplitude c.hbar a.1 x.1 sc)
  have hb (a : Label × ℝ) (ha : a ∈ dated d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f a x‖ ≤ C := by
    obtain ⟨C, hC, hbounded⟩ := annular_scalar_bound _ (dated_annular hd a ha)
    refine ⟨C, hC, fun x => ?_⟩
    rcases x with ⟨l, A, neg⟩
    simp only [f, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    cases neg
    · simpa using hbounded l
    · simpa using hbounded (-l)
  obtain ⟨B, hB, h⟩ := norm_list_sum_uniform (dated d) f hb
  exact ⟨B, hB, fun l A neg => h (l, A, neg)⟩

private theorem openLeg_positive_div_gap_uniform (c : Constants) (d : History) (hd : closing c d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ l ∂volume, ∀ A : ℝ,
      ‖openLeg c d l A false / ((A - ‖l‖ : ℝ) : ℂ)‖ ≤ D := by
  let f (a : Label × ℝ) (l : Space3) := |a.2| * ‖amplitude c.hbar a.1 l sc‖
  have hb (a : Label × ℝ) (ha : a ∈ dated d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ‖f a l‖ ≤ C := by
    obtain ⟨C, hC, hbounded⟩ := annular_scalar_bound _ (dated_annular hd a ha)
    refine ⟨|a.2| * C, by positivity, fun l => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    exact mul_le_mul_of_nonneg_left (hbounded l) (abs_nonneg _)
  obtain ⟨D, hD, hbD⟩ := norm_list_sum_uniform (dated d) f hb
  refine ⟨D, hD, ?_⟩
  filter_upwards [openLeg_positive_div_gap_le c d hd] with l hl A
  exact (hl A).trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbD l))

/-- Each signed frequency quotient decays like the inverse total energy.
The constant depends on the closed list and is uniform in the summed momentum. -/
theorem openLeg_quotients_decay (c : Constants) (d : History) (hd : closing c d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ l ∂volume, ∀ A : ℝ, ‖l‖ ≤ A →
      ‖openLeg c d l A false / ((A - ‖l‖ : ℝ) : ℂ)‖ ≤ B / (1 + A) ∧
      ‖openLeg c d l A true / ((A + ‖l‖ : ℝ) : ℂ)‖ ≤ B / (1 + A) := by
  obtain ⟨r, R, hr, hR, hs⟩ := openLeg_annular c d hd
  obtain ⟨C, hC, hleg⟩ := openLeg_uniform c d hd
  obtain ⟨D, hD, hgap⟩ := openLeg_positive_div_gap_uniform c d hd
  let B := D * (2 * R + 2) + 4 * C + C * (1 + r⁻¹)
  have hR₀ := hr.trans hR
  have hDb : 0 ≤ D * (2 * R + 2) := by positivity
  have hCb : 0 ≤ C * (1 + r⁻¹) := by positivity
  have hB : 0 ≤ B := by dsimp [B]; linarith
  refine ⟨B, hB, ?_⟩
  filter_upwards [hgap] with l hl A hA
  have hA₀ : 0 ≤ A := (norm_nonneg l).trans hA
  have hA₁ : 0 < 1 + A := by linarith
  by_cases hann : ‖l‖ ∈ Set.Icc r R
  · constructor
    · by_cases hlarge : 2 * R + 1 ≤ A
      · have hdiff : 0 < A - ‖l‖ := by linarith [hann.2]
        have hcompare : 1 + A ≤ 4 * (A - ‖l‖) := by linarith [hann.2]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiff]
        calc
          _ ≤ C / (A - ‖l‖) := by gcongr; exact hleg l A false
          _ ≤ (4 * C) / (1 + A) := by
            rw [div_le_div_iff₀ hdiff hA₁]
            nlinarith [mul_le_mul_of_nonneg_right hcompare hC]
          _ ≤ B / (1 + A) := by gcongr; dsimp [B]; linarith
      · apply (hl A).trans
        apply (le_div_iff₀ hA₁).mpr
        have hsmall : 1 + A ≤ 2 * R + 2 := by linarith
        apply (mul_le_mul_of_nonneg_left hsmall hD).trans
        dsimp [B]
        linarith
    · have hsum : 0 < A + ‖l‖ := by linarith [hann.1]
      have hinv : 1 ≤ r⁻¹ * ‖l‖ := by
        rw [inv_mul_eq_div]
        exact (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hann.1)
      have hcompare : 1 + A ≤ (1 + r⁻¹) * (A + ‖l‖) := by
        nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) hA₀, norm_nonneg l]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsum]
      calc
        _ ≤ C / (A + ‖l‖) := by gcongr; exact hleg l A true
        _ ≤ (C * (1 + r⁻¹)) / (1 + A) := by
          rw [div_le_div_iff₀ hsum hA₁]
          nlinarith [mul_le_mul_of_nonneg_left hcompare hC]
        _ ≤ B / (1 + A) := by gcongr; dsimp [B]; linarith
  · simpa only [hs l A false hann, hs l A true hann, zero_div, norm_zero] using
      And.intro (div_nonneg hB hA₁.le) (div_nonneg hB hA₁.le)

/-- The pair envelope in the coordinates of the tensor momentum `k` and the
summed momentum `l`, with all Cartesian tensor slots treated uniformly. -/
theorem rarePair_annular_envelope (c : Constants) (d : History) (hd : closing c d) :
    ∃ r R M : ℝ, 0 < r ∧ r < R ∧ 0 ≤ M ∧ ∀ᵐ l ∂volume, ∀ (k : Space3) (i j : Axis),
      let p := l - k
      let A := ‖k‖ + ‖p‖
      ‖rarePair c d (k, p) i j‖ ≤
        if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0 := by
  obtain ⟨r, R, hr, hR, hs⟩ := rarePair_annular c d hd
  obtain ⟨B, hB, hquot⟩ := openLeg_quotients_decay c d hd
  let Z : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let K := |(-c.kappa * Real.sqrt c.hbar)| * (2 * R ^ 2)
  let M := K * (2 * B) / (Z * Real.sqrt r)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨r, R, M, hr, hR, hM, ?_⟩
  filter_upwards [hquot] with l hl k i j
  let p := l - k
  let A := ‖k‖ + ‖p‖
  have hkp : k + p = l := by dsimp [p]; abel
  change ‖rarePair c d (k, p) i j‖ ≤
    if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0
  by_cases hann : ‖l‖ ∈ Set.Icc r R
  · rw [ite_eq_left hann]
    by_cases hk : k = 0
    · simp [rarePair, hk]
    by_cases hp : p = 0
    · simp [rarePair, hp]
    have hAl : ‖l‖ ≤ A := by rw [← hkp]; exact norm_add_le k p
    have hA : 0 < 1 + A := by dsimp [A]; positivity
    have hlpos : 0 < ‖l‖ := hr.trans_le hann.1
    have hmom : 0 < Real.sqrt (‖k‖ * ‖p‖) :=
      Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr hp))
    have hsymbol : |(-c.kappa * Real.sqrt c.hbar) *
        TTproject k (Matrix.of fun a b => l a * l b) i j| ≤ K := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (rare_tt_abs_le k l hk i j).trans
      have hn := hann.2
      gcongr
    have hden : Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r) ≤
        Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖l‖) := by
      gcongr
      exact hann.1
    have hf : |(-c.kappa * Real.sqrt c.hbar) *
        TTproject k (Matrix.of fun a b => l a * l b) i j| /
        (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖l‖)) ≤
          K / (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r)) :=
      div_le_div₀ hK hsymbol (by positivity) hden
    have hsum : ‖openLeg c d l A false / ((A - ‖l‖ : ℝ) : ℂ) +
        openLeg c d l A true / ((A + ‖l‖ : ℝ) : ℂ)‖ ≤ (2 * B) / (1 + A) := by
      have hh := (norm_add_le _ _).trans (add_le_add (hl A hAl).1 (hl A hAl).2)
      simpa only [two_mul, add_div] using hh
    have he : rarePair c d (k, p) i j =
        ((-c.kappa * Real.sqrt c.hbar * TTproject k (Matrix.of fun a b => l a * l b) i j /
          (Z * Real.sqrt (‖k‖ * ‖p‖ * ‖l‖)) : ℝ) : ℂ) *
        (openLeg c d l A false / ((A - ‖l‖ : ℝ) : ℂ) +
          openLeg c d l A true / ((A + ‖l‖ : ℝ) : ℂ)) := by
      simp only [rarePair, hkp, A, Z]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < Z * Real.sqrt (‖k‖ * ‖p‖ * ‖l‖)),
      Real.sqrt_mul (by positivity : 0 ≤ ‖k‖ * ‖p‖)]
    calc
      _ ≤ (K / (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r))) * ((2 * B) / (1 + A)) :=
        mul_le_mul hf hsum (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [M]; field_simp
  · rw [ite_eq_right hann, hs (k, p) i j (by simpa only [hkp] using hann), norm_zero]

end QG.Scalar.Fields
