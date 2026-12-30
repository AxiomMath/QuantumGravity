import QG.ScalarModel.CollisionLaw

/-! Volumes I and II · Angular bands of the adjusted active collision law, before spectator
lifting. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open QG.ScalarModel

namespace QG.Canonical.ActiveBands

def dyad (k : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ k

/-- The angular partition is in a squared separation coordinate. The first
band includes the large separations. The pair and original scalar mark
use the same partition and original widths. -/
structure Data where
  angular : ℕ → ℝ → ℝ
  smooth : ∀ k n : ℕ, ContDiff ℝ n (angular k)
  nonneg : ∀ k x, 0 ≤ angular k x
  sum_one : ∀ x > 0, HasSum (fun k => angular k x) 1
  support : ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧
    ∀ k x, angular k x ≠ 0 → l * dyad k ≤ x ∧ (k = 0 ∨ x ≤ L * dyad k)
  originalWidth : ℕ → ℝ
  widths : ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧
    ∀ k, l * dyad k ≤ originalWidth k ∧ originalWidth k ≤ L * dyad k ∧ originalWidth k ≤ 1

/-- The original coordinate is comparable to the squared distance to the
nearer of the parallel and antiparallel poles. -/
theorem originalDistance_comparable (n v : Space3) (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) :
    let δ := min (‖n - v‖ ^ 2) (‖n + v‖ ^ 2)
    δ / 2 ≤ 1 - ⟪n,v⟫_ℝ ^ 2 ∧ 1 - ⟪n,v⟫_ℝ ^ 2 ≤ δ := by
  let b := ⟪n,v⟫_ℝ
  have hb : |b| ≤ 1 := by simpa [b, hn, hv] using abs_real_inner_le_norm n v
  have hδ : min (‖n - v‖ ^ 2) (‖n + v‖ ^ 2) = 2 * (1 - |b|) := by
    rw [norm_sub_sq_real, norm_add_sq_real, hn, hv]
    change min (1 ^ 2 - 2 * b + 1 ^ 2) (1 ^ 2 + 2 * b + 1 ^ 2) = 2 * (1 - |b|)
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h, min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos h, min_eq_right (by linarith)]
      ring
  change min (‖n - v‖ ^ 2) (‖n + v‖ ^ 2) / 2 ≤ 1 - b ^ 2 ∧
    1 - b ^ 2 ≤ min (‖n - v‖ ^ 2) (‖n + v‖ ^ 2)
  rw [hδ, ← sq_abs b]
  constructor <;> nlinarith [abs_nonneg b, sq_nonneg (1 - |b|)]

def pairDistance (p q : Shell 2) (i j : Spins 2) : ℝ :=
  1 - pairCos p q i j ^ 2

def originalCos (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  let P := total p
  let B := rest P (P - nullVec (q a))
  let n := unitDirection (rest P (nullVec (p 0))).2
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  ⟪n,n'⟫_ℝ

def originalDistance (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  1 - originalCos p q a ^ 2

def commonDirection (P : Four) (k : Space3) : Space3 :=
  unitDirection (rest P (nullVec k)).2

def hardPairs (a : Fin 3) : Finset (Fin 2 × Fin 3) :=
  Finset.univ ×ˢ (Finset.univ.erase a)

private theorem hardPairs_nonempty (a : Fin 3) : (hardPairs a).Nonempty := by
  refine ⟨(0, a + 1), ?_⟩
  fin_cases a <;> decide

def hardGap (p : Shell 2) (q : Shell 3) (i : Fin 2) (j : Fin 3) : ℝ :=
  1 - ⟪commonDirection (total p) (p i), commonDirection (total p) (q j)⟫_ℝ

/-- Minimum squared opposite-side hard chord separation in the common
rest frame. The slot of the emitted tensor is excluded. -/
def hardDistance (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  (hardPairs a).inf' (hardPairs_nonempty a) (fun ij => 2 * hardGap p q ij.1 ij.2)

def markDistance (original : Bool) (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  if original then originalDistance p q a else hardDistance p q a

def markEntry (A : CollisionData) (c : Constants) (original : Bool)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3) : ℂ :=
  match j a with
  | .inr _ => 0
  | .inl (u,v) =>
    if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then
      if original then ↑(originalMark A c p q a u v) else 0
    else
      if original then 0 else markedWindow A c p q a * treeEntry c p q i j / Real.sqrt 12

def weightedMark (A : CollisionData) (c : Constants) (original : Bool)
    (weight : ℝ → ℝ) : KernelRS 2 3 :=
  fun p q i j => ∑ a, (weight (markDistance original p q a) : ℂ) *
    markEntry A c original p q i j a

def ordinary (A : CollisionData) (c : Constants) : BlockLaw :=
  fun r s p q i j => if 5 ≤ r+s then ordinaryBlock A c p q i j else 0

def originalLaw (A : CollisionData) (c : Constants) (weight : ℝ → ℝ) : BlockLaw
  | 2, 2 => fun p q i j => (weight (pairDistance p q i j) : ℂ) * pairKernel A c true p q i j
  | 2, 3 => weightedMark A c true weight
  | 3, 2 => fun p q i j => conj (weightedMark A c true weight q p j i)
  | _, _ => 0

def otherLaw (A : CollisionData) (c : Constants) (weight : ℝ → ℝ) : BlockLaw
  | 2, 3 => weightedMark A c false weight
  | 3, 2 => fun p q i j => conj (weightedMark A c false weight q p j i)
  | _, _ => 0

/-- Index zero carries the ordinary terms. Positive odd and even indices
carry the original and the other marked widths, respectively. -/
def block (d : Data) (A : CollisionData) (c : Constants) : ℕ → BlockLaw
  | 0 => ordinary A c
  | j+1 => if j % 2 = 0 then originalLaw A c (d.angular (j/2))
                         else otherLaw A c (d.angular (j/2))

def width (d : Data) : ℕ → ℝ
  | 0 => 1
  | j+1 => if j % 2 = 0 then d.originalWidth (j/2) else dyad (j/2)

theorem block_original (d : Data) (A : CollisionData) (c : Constants) (k : ℕ) :
    block d A c (2*k+1) = originalLaw A c (d.angular k) := by
  have hmod : (2*k)%2 = 0 := by omega
  have hdiv : (2*k)/2 = k := by omega
  simp only [block, hmod, hdiv, ↓reduceIte]

theorem block_other (d : Data) (A : CollisionData) (c : Constants) (k : ℕ) :
    block d A c ((2*k+1)+1) = otherLaw A c (d.angular k) := by
  have hmod : (2*k+1)%2 ≠ 0 := by omega
  have hdiv : (2*k+1)/2 = k := by omega
  simp only [block, hmod, hdiv, ↓reduceIte]

theorem width_bounds (d : Data) (j : ℕ) : 0 < width d j ∧ width d j ≤ 1 := by
  cases j with
  | zero => norm_num [width]
  | succ j =>
    have hd : 0 < dyad (j/2) := by unfold dyad; positivity
    simp only [width]
    by_cases h : j % 2 = 0
    · simp only [h, ↓reduceIte]
      obtain ⟨l, L, hl, -, hw⟩ := d.widths
      exact ⟨lt_of_lt_of_le (mul_pos hl hd) (hw (j/2)).1, (hw (j/2)).2.2⟩
    · simp only [h, ↓reduceIte]
      exact ⟨hd, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem originalMark_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (u v : Axis)
    (h : originalDistance p q a ≤ 0) : originalMark A c p q a u v = 0 := by
  have hχ : A.χ (originalDistance p q a * (1 + |Real.log (invariantMass (total p) / c.mass)|)) = 0 :=
    A.step.2.1 _ (le_trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) (by norm_num))
  simp only [originalDistance, originalCos] at hχ
  simp only [originalMark, hχ, mul_zero, zero_mul, zero_div]

private theorem norm_direction_le (v : Space3) : ‖unitDirection v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv, unitDirection]
  · have hn := norm_pos_iff.mpr hv
    rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']

private theorem hardGap_nonneg (p : Shell 2) (q : Shell 3) (i : Fin 2) (j : Fin 3) :
    0 ≤ hardGap p q i j := by
  unfold hardGap commonDirection
  apply sub_nonneg.mpr
  apply (real_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_right (norm_direction_le _) (norm_nonneg _)).trans
    (by simpa using norm_direction_le (rest (total p) (nullVec (q j))).2)

private theorem markedWindow_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (h : hardDistance p q a ≤ 0) :
    markedWindow A c p q a = 0 := by
  obtain ⟨⟨i,j⟩, hij, he⟩ := Finset.exists_mem_eq_inf' (hardPairs_nonempty a)
    (fun ij => 2 * hardGap p q ij.1 ij.2)
  change hardDistance p q a = 2 * hardGap p q i j at he
  have hgap : hardGap p q i j = 0 := by linarith [hardGap_nonneg p q i j]
  have hj : j ∈ Finset.univ.erase a := (Finset.mem_product.mp hij).2
  have hχ : A.χ ((1 + Real.log (1 / (c.vertex * invariantMass (total p)))) *
      hardGap p q i j) = 0 := by rw [hgap, mul_zero]; exact A.step.2.1 0 (by norm_num)
  unfold markedWindow
  dsimp only
  have hpi : (∏ i', A.χ ((1 + Real.log (1 / (c.vertex * invariantMass (total p)))) *
      hardGap p q i' j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hχ
  apply mul_eq_zero.mpr (Or.inr ?_)
  apply Finset.prod_eq_zero hj
  exact mul_eq_zero.mpr (Or.inr hpi)

private theorem markEntry_zero (A : CollisionData) (c : Constants) (o : Bool)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3)
    (h : markDistance o p q a ≤ 0) : markEntry A c o p q i j a = 0 := by
  cases o
  · simp only [markDistance, Bool.false_eq_true, ↓reduceIte] at h
    unfold markEntry
    split
    · rfl
    · split
      · rfl
      · simp [markedWindow_zero A c p q a h]
  · simp only [markDistance, ↓reduceIte] at h
    unfold markEntry
    split
    · rfl
    · split
      · simp [originalMark_zero A c p q a _ _ h]
      · rfl

private theorem weighted_hasSum (d : Data) (δ : ℝ) (z : ℂ) (h : 0 < δ ∨ z = 0) :
    HasSum (fun k => (d.angular k δ : ℂ) * z) z := by
  rcases h with hδ | rfl
  · simpa only [Complex.ofReal_one, one_mul] using
      (Complex.hasSum_ofReal.mpr (d.sum_one δ hδ)).mul_right z
  · simpa only [mul_zero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

private theorem weightedMark_hasSum (d : Data) (A : CollisionData) (c : Constants)
    (o : Bool) (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    HasSum (fun k => weightedMark A c o (d.angular k) p q i j)
      (weightedMark A c o (fun _ => 1) p q i j) := by
  unfold weightedMark
  simp only [Complex.ofReal_one, one_mul]
  apply hasSum_sum
  intro a _
  refine weighted_hasSum d _ _ (or_iff_not_imp_left.mpr fun h => ?_)
  exact markEntry_zero A c o p q i j a (le_of_not_gt h)

private theorem marked_split (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    weightedMark A c true (fun _ => 1) p q i j + weightedMark A c false (fun _ => 1) p q i j =
      marked A c true p q i j := by
  unfold weightedMark marked
  simp only [Complex.ofReal_one, one_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold markEntry
  cases j a with
  | inr b => simp
  | inl uv =>
    obtain ⟨u,v⟩ := uv
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

private def evenOdd : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun k => 2*k) (fun k => 2*k+1)
  invFun := fun j => if j%2 = 0 then .inl (j/2) else .inr (j/2)
  left_inv := by
    rintro (k | k)
    · simp [Sum.elim, show (2*k)%2 = 0 by omega, show (2*k)/2 = k by omega]
    · simp [Sum.elim, show (2*k+1)/2 = k by omega]
  right_inv := by
    intro j
    by_cases h : j % 2 = 0 <;> simp only [h, ↓reduceIte, Sum.elim] <;> omega

private theorem hasSum_interleave {f : ℕ → ℂ} {u v : ℂ}
    (hu : HasSum (fun k => f (2*k+1)) u) (hv : HasSum (fun k => f ((2*k+1)+1)) v) :
    HasSum f (u + v + f 0) := by
  let g : ℕ → ℂ := fun k => f (k+1)
  have hl : HasSum ((g ∘ evenOdd) ∘ Sum.inl) u := hu
  have hr : HasSum ((g ∘ evenOdd) ∘ Sum.inr) v := hv
  have hg : HasSum g (u + v) := (evenOdd.hasSum_iff (f := g)).mp (hl.sum hr)
  simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff (f := f) 1).mp hg

private theorem interleave_hasSum (d : Data) (A : CollisionData) (c : Constants)
    {r s : ℕ} (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s)
    {u v : ℂ}
    (hu : HasSum (fun k => originalLaw A c (d.angular k) r s p q i j) u)
    (hv : HasSum (fun k => otherLaw A c (d.angular k) r s p q i j) v) :
    HasSum (fun k => block d A c k r s p q i j) (u + v + ordinary A c r s p q i j) := by
  apply hasSum_interleave (f := fun k => block d A c k r s p q i j)
  · simpa only [block_original] using hu
  · simpa only [block_other] using hv

/-- The original pair chart excludes its two angular poles. The marked
windows already vanish wherever their own dyad coordinate is zero. -/
def OffPairPoles : ∀ r s, Shell r → Shell s → Prop
  | 2, 2 => fun p q => ∀ i j, 0 < pairDistance p q i j
  | _, _ => fun _ _ => True

theorem reconstruct (d : Data) (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {p : Shell r} {q : Shell s}
    (h : OffPairPoles r s p q) (i : Spins r) (j : Spins s) :
    HasSum (fun k => block d A c k r s p q i j) (prescribedBlock A c true r s p q i j) := by
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals try omega
  · have hp := weighted_hasSum d _ (pairKernel A c true p q i j) (Or.inl (h i j))
    simpa [ordinary, prescribedBlock] using interleave_hasSum d A c p q i j hp
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  · have ho := weightedMark_hasSum d A c true p q i j
    have hm := weightedMark_hasSum d A c false p q i j
    simpa [ordinary, prescribedBlock, marked_split] using interleave_hasSum d A c p q i j ho hm
  rotate_left
  · have ho := (weightedMark_hasSum d A c true q p j i).star
    have hm := (weightedMark_hasSum d A c false q p j i).star
    have ht := interleave_hasSum d A c p q i j ho hm
    rw [← star_add, marked_split] at ht
    simpa [ordinary, prescribedBlock] using ht
  all_goals
    have ht := interleave_hasSum d A c p q i j
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
    have hord : ordinary A c _ _ p q i j = ordinaryBlock A c p q i j := by
      unfold ordinary
      split
      · rfl
      · omega
    simpa [prescribedBlock, hord] using ht

/-- Reconstruction on a conserving measure, with the pair pole exclusion
stated as an almost-everywhere chart premise. -/
theorem reconstruct_ae (d : Data) (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (hp : ∀ᵐ z ∂μ, OffPairPoles r s z.1 z.2) :
    ∀ᵐ z ∂μ, (massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2) ∧
      ∀ i j, HasSum (fun k => block d A c k r s z.1 z.2 i j)
        (prescribedBlock A c true r s z.1 z.2 i j) := by
  filter_upwards [hμ.1, hp] with z hz h
  exact ⟨hz, reconstruct d A c hr hs h⟩

end QG.Canonical.ActiveBands
