import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellAmplitude
import QG.Boson.LabelShift

/-! Local Cotton reconstruction for the terminal shell. The tensor cut acts
on the real potential, before the differential reconstruction of the TT test. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators SchwartzMap ComplexConjugate InnerProductSpace
open LineDeriv

namespace QG.Scalar.Evaporation.TerminalCompactLabels
open QG.ScalarModel QG.Boson QG.Boson.Labels
open TerminalShellAmplitude TerminalShellCut
open TerminalRadialPacketTail (detectorInterval)

private def D (i : Axis) : Test →L[ℝ] Test :=
  LineDeriv.lineDerivOpCLM ℝ Test (axis i)

private def curlTest (S : TensorTest) (i j : Axis) : Test :=
  ![D 1 (S 2 j) - D 2 (S 1 j),
    D 2 (S 0 j) - D 0 (S 2 j),
    D 0 (S 1 j) - D 1 (S 0 j)] i

private def cottonUnsym (S : TensorTest) (i j : Axis) : Test :=
  -(∑ a : Axis, D a (D a (curlTest S i j))) +
    ∑ a : Axis, D j (D a (curlTest S i a))

/-- The local third-order Cotton operator on real symmetric Schwartz potentials. -/
def cottonTest (S : TensorTest) (i j : Axis) : Test :=
  (1 / 2 : ℝ) • (cottonUnsym S i j + cottonUnsym S j i)

/-- Cross the frequency vector with each column of a complex tensor. -/
def crossColumn (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i j : Axis) : ℂ :=
  ![q 1 * s 2 j - q 2 * s 1 j,
    q 2 * s 0 j - q 0 * s 2 j,
    q 0 * s 1 j - q 1 * s 0 j] i

/-- The polynomial extension of the projected Cotton symbol on symmetric tensors.
Here `s` is the Fourier transform of the unprojected potential. -/
def cottonSymbol (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i j : Axis) : ℂ :=
  Complex.I / 2 *
    ((∑ a : Axis, q a ^ 2) * (crossColumn q s i j + crossColumn q s j i) -
      (∑ a : Axis, crossColumn q s i a * q a) * q j -
      (∑ a : Axis, crossColumn q s j a * q a) * q i)

private theorem fourier_D (f : Test) (k : Space3) (i : Axis) :
    transformSchwartz (D i f) k = Complex.I * (k i : ℂ) * transformSchwartz f k :=
  transformSchwartz_lineDeriv f k i

private theorem fourier_curlTest (S : TensorTest) (k : Space3) (i j : Axis) :
    transformSchwartz (curlTest S i j) k =
      Complex.I * crossColumn (fun a => (k a : ℂ))
        (fun a b => transformSchwartz (S a b) k) i j := by
  fin_cases i <;> simp [curlTest, crossColumn, fourier_D] <;> ring

private theorem fourier_cottonUnsym (S : TensorTest) (k : Space3) (i j : Axis) :
    let q : Axis → ℂ := fun a => (k a : ℂ)
    let v := crossColumn q (fun a b => transformSchwartz (S a b) k)
    transformSchwartz (cottonUnsym S i j) k =
      Complex.I * ((∑ a : Axis, q a ^ 2) * v i j -
        (∑ a : Axis, v i a * q a) * q j) := by
  dsimp
  simp only [cottonUnsym, map_add, map_neg, add_apply,
    neg_apply, fourier_D, fourier_curlTest, Fin.sum_univ_three]
  ring_nf
  simp
  ring

theorem fourier_cottonTest (S : TensorTest) (k : Space3) (i j : Axis) :
    transformSchwartz (cottonTest S i j) k =
      cottonSymbol (fun a => (k a : ℂ)) (fun a b => transformSchwartz (S a b) k) i j := by
  simp only [cottonTest, map_smul, smul_apply, map_add, add_apply,
    fourier_cottonUnsym, cottonSymbol, Complex.real_smul]
  norm_num
  ring

private def frequencySq (q : Axis → ℂ) : ℂ := ∑ a, q a ^ 2

private def contractPotential (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i : Axis) : ℂ :=
  ∑ a, s i a * q a

private def transverseTrace (q : Axis → ℂ) (s : Axis → Axis → ℂ) : ℂ :=
  (∑ a, s a a) - (∑ a, q a * contractPotential q s a) * (frequencySq q)⁻¹

/-- At a nonzero real frequency this is the standard TT projection of a
symmetric tensor. It applies the transverse projection in both slots and
subtracts half the transverse trace on the plane orthogonal to the frequency. -/
def projectedPotential (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i j : Axis) : ℂ :=
  let ρ := (frequencySq q)⁻¹
  s i j - (q i * contractPotential q s j + contractPotential q s i * q j) * ρ +
    q i * q j * (∑ a, q a * contractPotential q s a) * ρ ^ 2 -
    ((if i = j then 1 else 0) - q i * q j * ρ) * (transverseTrace q s / 2)

private theorem crossColumn_projectedPotential (q : Axis → ℂ) (s : Axis → Axis → ℂ)
    (i j : Axis) :
    crossColumn q (projectedPotential q s) i j =
      crossColumn q s i j -
        (∑ a, crossColumn q s i a * q a) * q j * (frequencySq q)⁻¹ -
        crossColumn q (fun a b => if a = b then 1 else 0) i j * (transverseTrace q s / 2) := by
  fin_cases i <;>
    simp [projectedPotential, crossColumn, contractPotential, Fin.sum_univ_three] <;>
    split_ifs <;> ring

private theorem crossColumn_identity_skew (q : Axis → ℂ) (i j : Axis) :
    crossColumn q (fun a b => if a = b then 1 else 0) j i =
      -crossColumn q (fun a b => if a = b then 1 else 0) i j := by
  fin_cases i <;> fin_cases j <;> simp [crossColumn]

/-- The polynomial symbol equals the projected Cotton multiplier wherever the
transverse projector is defined. -/
theorem cottonSymbol_eq_projected (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i j : Axis)
    (hq : (∑ a, q a ^ 2) ≠ 0) :
    cottonSymbol q s i j = Complex.I / 2 * (∑ a, q a ^ 2) *
      (crossColumn q (projectedPotential q s) i j + crossColumn q (projectedPotential q s) j i) := by
  rw [crossColumn_projectedPotential, crossColumn_projectedPotential, crossColumn_identity_skew q i j]
  let r := frequencySq q
  have hr : r ≠ 0 := hq
  have combine (x y a b t : ℂ) :
      Complex.I / 2 * (r * (x + y) - a - b) =
        Complex.I / 2 * r * ((x - a * r⁻¹ - t) + (y - b * r⁻¹ - (-t))) := by
    field_simp
    ring
  simpa only [cottonSymbol, neg_mul, r, frequencySq] using combine (crossColumn q s i j) (crossColumn q s j i)
    ((∑ a, crossColumn q s i a * q a) * q j) ((∑ a, crossColumn q s j a * q a) * q i)
    (crossColumn q (fun a b => if a = b then 1 else 0) i j * (transverseTrace q s / 2))

/-- The exact projected Fourier multiplier in physical momentum coordinates. -/
theorem fourier_cottonTest_projected (S : TensorTest) {k : Space3} (hk : k ≠ 0) (i j : Axis) :
    let q := fun a : Axis => (k a : ℂ)
    let s := fun a b => transformSchwartz (S a b) k
    transformSchwartz (cottonTest S i j) k = Complex.I / 2 * (‖k‖ ^ 2 : ℝ) *
      (crossColumn q (projectedPotential q s) i j + crossColumn q (projectedPotential q s) j i) := by
  dsimp only
  have hfreq : (∑ a : Axis, (k a : ℂ) ^ 2) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hq : (∑ a : Axis, (k a : ℂ) ^ 2) ≠ 0 := by
    rw [hfreq, Complex.ofReal_ne_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hk)
  rw [fourier_cottonTest, cottonSymbol_eq_projected _ _ i j hq, hfreq]

private theorem cottonSymbol_trace (q : Axis → ℂ) (s : Axis → Axis → ℂ)
    (hs : ∀ i j, s i j = s j i) : ∑ i, cottonSymbol q s i i = 0 := by
  simp [cottonSymbol, crossColumn, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  ring

private theorem cottonSymbol_transverse (q : Axis → ℂ) (s : Axis → Axis → ℂ) (j : Axis) :
    ∑ i, q i * cottonSymbol q s i j = 0 := by
  fin_cases j
  · change ∑ i, q i * cottonSymbol q s i 0 = 0
    simp [cottonSymbol, crossColumn, Fin.sum_univ_three]
    ring
  · change ∑ i, q i * cottonSymbol q s i 1 = 0
    simp [cottonSymbol, crossColumn, Fin.sum_univ_three]
    ring
  · change ∑ i, q i * cottonSymbol q s i 2 = 0
    simp [cottonSymbol, crossColumn, Fin.sum_univ_three]
    ring


theorem cottonTest_symmetric (S : TensorTest) (i j : Axis) :
    cottonTest S i j = cottonTest S j i := by
  rw [cottonTest, cottonTest, add_comm]

theorem cottonTest_trace (S : TensorTest) (hS : ∀ i j, S i j = S j i) (x : Space3) :
    ∑ i, cottonTest S i i x = 0 := by
  have h : (∑ i, cottonTest S i i) = (0 : Test) := by
    apply transformSchwartz_injective
    ext k
    simp only [map_sum, map_zero, sum_apply, zero_apply,
      fourier_cottonTest]
    exact cottonSymbol_trace _ _ (fun i j => by rw [hS i j])
  simpa only [sum_apply, zero_apply] using congrArg (fun f : Test => f x) h

theorem cottonTest_transverse (S : TensorTest) (j : Axis) (x : Space3) :
    ∑ i, partialD (cottonTest S i j) i x = 0 := by
  have h : (∑ i, D i (cottonTest S i j)) = (0 : Test) := by
    apply transformSchwartz_injective
    ext k
    simp only [map_sum, map_zero, sum_apply, zero_apply,
      fourier_D, fourier_cottonTest, mul_assoc, ← Finset.mul_sum, cottonSymbol_transverse, mul_zero]
  have hD (i : Axis) : (D i (cottonTest S i j)) x = partialD (cottonTest S i j) i x :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  simpa only [sum_apply, zero_apply, hD] using congrArg (fun f : Test => f x) h

/-- The actual real TT test reconstructed from a symmetric potential. -/
def cottonTT (S : TensorTest) (hS : ∀ i j, S i j = S j i) : TT :=
  ⟨cottonTest S, Submodule.subset_span
    ⟨cottonTest_symmetric S, cottonTest_trace S hS, cottonTest_transverse S⟩⟩



private theorem support_D {K : Set Space3} {f : Test} (i : Axis)
    (hf : tsupport f ⊆ K) : tsupport (D i f) ⊆ K :=
  (SchwartzMap.tsupport_lineDerivOp_subset (axis i) f).trans hf

private theorem support_add {K : Set Space3} {f g : Test}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) : tsupport (f + g : Test) ⊆ K :=
  (tsupport_add (f : Space3 → ℝ) g).trans (union_subset hf hg)

private theorem support_sub {K : Set Space3} {f g : Test}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) : tsupport (f - g : Test) ⊆ K :=
  (tsupport_sub (f : Space3 → ℝ) g).trans (union_subset hf hg)

private theorem support_sumAxis {K : Set Space3} {f : Axis → Test}
    (hf : ∀ i, tsupport (f i) ⊆ K) : tsupport (∑ i, f i : Test) ⊆ K := by
  rw [Fin.sum_univ_three]
  exact support_add (support_add (hf 0) (hf 1)) (hf 2)

private theorem support_curlTest {K : Set Space3} {S : TensorTest}
    (hS : ∀ i j, tsupport (S i j) ⊆ K) (i j : Axis) : tsupport (curlTest S i j) ⊆ K := by
  fin_cases i
  · exact support_sub (support_D 1 (hS 2 j)) (support_D 2 (hS 1 j))
  · exact support_sub (support_D 2 (hS 0 j)) (support_D 0 (hS 2 j))
  · exact support_sub (support_D 0 (hS 1 j)) (support_D 1 (hS 0 j))

private theorem support_cottonUnsym {K : Set Space3} {S : TensorTest}
    (hS : ∀ i j, tsupport (S i j) ⊆ K) (i j : Axis) : tsupport (cottonUnsym S i j) ⊆ K := by
  apply support_add
  · change tsupport (-(⇑(∑ a : Axis, D a (D a (curlTest S i j))) : Space3 → ℝ)) ⊆ K
    rw [tsupport_neg]
    exact support_sumAxis fun a => support_D a (support_D a (support_curlTest hS i j))
  · exact support_sumAxis fun a => support_D j (support_D a (support_curlTest hS i a))

theorem cottonTest_support {K : Set Space3} {S : TensorTest}
    (hS : ∀ i j, tsupport (S i j) ⊆ K) (i j : Axis) : tsupport (cottonTest S i j) ⊆ K := by
  change tsupport ((1 / 2 : ℝ) • (⇑(cottonUnsym S i j + cottonUnsym S j i) : Space3 → ℝ)) ⊆ K
  exact (tsupport_smul_subset_right (fun _ : Space3 => (1 / 2 : ℝ)) _).trans
    (support_add (support_cottonUnsym hS i j) (support_cottonUnsym hS j i))

private theorem curlTest_sub (S T : TensorTest) (i j : Axis) :
    curlTest (S - T) i j = curlTest S i j - curlTest T i j := by
  fin_cases i <;> simp [curlTest] <;> abel

private theorem cottonUnsym_sub (S T : TensorTest) (i j : Axis) :
    cottonUnsym (S - T) i j = cottonUnsym S i j - cottonUnsym T i j := by
  simp only [cottonUnsym, curlTest_sub, map_sub, Finset.sum_sub_distrib]
  abel

theorem cottonTest_sub (S T : TensorTest) (i j : Axis) :
    cottonTest (S - T) i j = cottonTest S i j - cottonTest T i j := by
  simp only [cottonTest, cottonUnsym_sub]
  rw [← smul_sub]
  congr 1
  abel

/-- A real scalar test and a real symmetric potential for one Cauchy slot. -/
structure CauchyTests where
  scalar : Test
  potential : TensorTest
  symmetric : ∀ i j, potential i j = potential j i

/-- The canonical oscillator slice before localization. -/
def CauchyTests.slice (u : CauchyTests) : Slice :=
  (cottonTT u.potential u.symmetric, u.scalar)

/-- Cut the scalar test and each component of the symmetric potential. -/
def CauchyTests.cut {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (u : CauchyTests) : CauchyTests where
  scalar := cutTest hC hR u.scalar
  potential i j := cutTest hC hR (u.potential i j)
  symmetric i j := congrArg (cutTest hC hR) (u.symmetric i j)

/-- The omitted scalar test and components of the omitted potential. -/
def CauchyTests.omitted {C R : ℝ} (hC : 0 ≤ C) (u : CauchyTests) : CauchyTests where
  scalar := omittedTest C R hC u.scalar
  potential i j := omittedTest C R hC (u.potential i j)
  symmetric i j := congrArg (omittedTest C R hC) (u.symmetric i j)

theorem CauchyTests.slice_sub_cut {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (u : CauchyTests) :
    u.slice - (u.cut hC hR).slice = (u.omitted (R := R) hC).slice := by
  have h : (u.omitted (R := R) hC).potential = u.potential - (u.cut hC hR).potential := by
    funext i j
    simp [CauchyTests.omitted, CauchyTests.cut, omittedTest, hR]
  apply Prod.ext
  · apply Subtype.ext
    change cottonTest u.potential - cottonTest (u.cut hC hR).potential =
      cottonTest (u.omitted (R := R) hC).potential
    rw [h]
    funext i j
    exact (cottonTest_sub _ _ i j).symm
  · change u.scalar - cutTest hC hR u.scalar = omittedTest C R hC u.scalar
    simp [omittedTest, hR]

/-- The compact physical label in canonical position and momentum order. -/
def compactLabel {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (q p : CauchyTests) : Label :=
  ((q.cut hC hR).slice, (p.cut hC hR).slice)

theorem label_sub_compactLabel {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (q p : CauchyTests) :
    (q.slice, p.slice) - compactLabel hC hR q p =
      ((q.omitted (R := R) hC).slice, (p.omitted (R := R) hC).slice) :=
  Prod.ext (q.slice_sub_cut hC hR) (p.slice_sub_cut hC hR)

private theorem cutTest_support {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Test) :
    tsupport (cutTest hC hR f) ⊆ tsupport (shellCut C R) :=
  cutWave_support C R f

private theorem cutSlice_support {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (u : CauchyTests) (a : Component) :
    tsupport (sliceComponent a (u.cut hC hR).slice) ⊆ tsupport (shellCut C R) := by
  rcases a with ⟨i, j⟩ | a
  · exact cottonTest_support (fun i j => cutTest_support hC hR (u.potential i j)) i j
  · exact cutTest_support hC hR u.scalar

theorem compactLabel_support {C C' R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hC' : 2 * C + 4 < C') (q p : CauchyTests) (a : Component) :
    let z := compactLabel hC hR q p
    let shell := {x : Space3 | R ^ 2 < ‖x‖ ∧ ‖x‖ < C' * R ^ 3}
    tsupport (sliceComponent a z.1) ⊆ shell ∧ tsupport (sliceComponent a z.2) ⊆ shell :=
  ⟨(cutSlice_support hC hR q a).trans (shellCut_support hC hR hC'),
    (cutSlice_support hC hR p a).trans (shellCut_support hC hR hC')⟩

theorem compactLabel_compact {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (q p : CauchyTests) (a : Component) :
    let z := compactLabel hC hR q p
    HasCompactSupport (sliceComponent a z.1) ∧ HasCompactSupport (sliceComponent a z.2) :=
  ⟨(shellCut_compact hC hR).of_isClosed_subset isClosed_closure (cutSlice_support hC hR q a),
    (shellCut_compact hC hR).of_isClosed_subset isClosed_closure (cutSlice_support hC hR p a)⟩

private theorem crossColumn_norm_le {q : Axis → ℂ} {s : Axis → Axis → ℂ} {r M : ℝ}
    (hr : ∀ a, ‖q a‖ ≤ r) (hM : ∀ a b, ‖s a b‖ ≤ M) (i j : Axis) :
    ‖crossColumn q s i j‖ ≤ 2 * r * M := by
  have hb (a b c d : Axis) : ‖q a * s b j - q c * s d j‖ ≤ 2 * r * M := by
    calc
      _ ≤ ‖q a * s b j‖ + ‖q c * s d j‖ := norm_sub_le _ _
      _ ≤ r * M + r * M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hr _) (hM _ _) (norm_nonneg _) ((norm_nonneg _).trans (hr 0)))
          (mul_le_mul (hr _) (hM _ _) (norm_nonneg _) ((norm_nonneg _).trans (hr 0)))
      _ = _ := by ring
  fin_cases i
  · exact hb 1 2 2 1
  · exact hb 2 0 0 2
  · exact hb 0 1 1 0

private theorem cottonSymbol_norm_le {q : Axis → ℂ} {s : Axis → Axis → ℂ} {r M : ℝ}
    (hr : ∀ a, ‖q a‖ ≤ r) (hM : ∀ a b, ‖s a b‖ ≤ M) (i j : Axis) :
    ‖cottonSymbol q s i j‖ ≤ 12 * r ^ 3 * M := by
  have hr₀ := (norm_nonneg _).trans (hr 0)
  have hM₀ := (norm_nonneg _).trans (hM 0 0)
  let v := crossColumn q s
  have hv (a b : Axis) : ‖v a b‖ ≤ 2 * r * M := crossColumn_norm_le hr hM a b
  have hq₂ : ‖∑ a, q a ^ 2‖ ≤ 3 * r ^ 2 := by
    calc
      _ ≤ ∑ _ : Axis, r ^ 2 := norm_sum_le_of_le _ fun a _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hr a) _
      _ = _ := by simp
  have hdiv (a : Axis) : ‖∑ b, v a b * q b‖ ≤ 3 * (2 * r * M * r) := by
    calc
      _ ≤ ∑ _ : Axis, 2 * r * M * r := norm_sum_le_of_le _ fun b _ => by
        rw [norm_mul]
        exact mul_le_mul (hv a b) (hr b) (norm_nonneg _) (by positivity)
      _ = _ := by simp
  have hsum : ‖v i j + v j i‖ ≤ 2 * r * M + 2 * r * M :=
    (norm_add_le _ _).trans (add_le_add (hv i j) (hv j i))
  change ‖Complex.I / 2 * ((∑ a : Axis, q a ^ 2) * (v i j + v j i) -
      (∑ a : Axis, v i a * q a) * q j - (∑ a : Axis, v j a * q a) * q i)‖ ≤ _
  rw [norm_mul, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
  let A := (∑ a, q a ^ 2) * (v i j + v j i)
  let B := (∑ a, v i a * q a) * q j
  let C := (∑ a, v j a * q a) * q i
  have htri := (norm_sub_le (A - B) C).trans (add_le_add_left (norm_sub_le A B) ‖C‖)
  refine (mul_le_mul_of_nonneg_left htri (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans ?_
  dsimp [A, B, C]
  simp only [norm_mul]
  calc
    _ ≤ (1 / 2 : ℝ) * ((3 * r ^ 2 * (2 * r * M + 2 * r * M) +
        3 * (2 * r * M * r) * r) + 3 * (2 * r * M * r) * r) := by
      gcongr
      · exact hdiv i
      · exact hr j
      · exact hdiv j
      · exact hr i
    _ = _ := by ring

private def potentialMass (S : TensorTest) (k : Space3) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, ‖transformSchwartz (S i j) k‖ ^ 2

private theorem potentialMass_nonneg (S : TensorTest) (k : Space3) : 0 ≤ potentialMass S k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem fourier_cottonTest_sq_le (S : TensorTest) (i j : Axis) (k : Space3) :
    ‖transformSchwartz (cottonTest S i j) k‖ ^ 2 ≤ 12 ^ 2 * ‖k‖ ^ 6 * potentialMass S k := by
  have hm := potentialMass_nonneg S k
  have hcoord (a : Axis) : ‖((k a : ℝ) : ℂ)‖ ≤ ‖k‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le k a
  have hpot (a b : Axis) :
      ‖transformSchwartz (S a b) k‖ ≤ Real.sqrt (potentialMass S k) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hm]
    exact (Finset.single_le_sum (f := fun j : Axis => ‖transformSchwartz (S a j) k‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i : Axis => ∑ j : Axis, ‖transformSchwartz (S i j) k‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ a))
  rw [fourier_cottonTest]
  calc
    _ ≤ (12 * ‖k‖ ^ 3 * Real.sqrt (potentialMass S k)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (cottonSymbol_norm_le hcoord hpot i j) _
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt hm]

/-- Squared inhomogeneous Sobolev budget for a real tensor potential, with
Lebesgue measure and the canonical Fourier normalization. -/
def potentialSobolevSq (m : ℕ) (S : TensorTest) : ℝ :=
  ∫ k, (1 + ‖k‖ ^ (2 * m)) * potentialMass S k

theorem potentialSobolevSq_nonneg (m : ℕ) (S : TensorTest) : 0 ≤ potentialSobolevSq m S :=
  integral_nonneg fun k => mul_nonneg (by positivity) (potentialMass_nonneg S k)

private theorem potentialSobolev_integrable (m : ℕ) (S : TensorTest) :
    Integrable (fun k => (1 + ‖k‖ ^ (2 * m)) * potentialMass S k) := by
  simp only [potentialMass, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  let g := transformSchwartz (S i j)
  let B := SchwartzMap.seminorm ℝ 0 0 g
  have hbound (k : Space3) : ‖g k‖ ≤ B := SchwartzMap.norm_le_seminorm ℝ g k
  have hbase : Integrable (fun k => 1 * ‖g k‖ + ‖k‖ ^ (2 * m) * ‖g k‖) := by
    exact (by simpa using g.integrable_pow_mul volume 0 : Integrable (fun k => 1 * ‖g k‖))
      |>.add (g.integrable_pow_mul volume (2 * m))
  apply (hbase.const_mul B).mono'
  · exact ((continuous_const.add (continuous_norm.pow _)).mul (g.continuous.norm.pow _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => by
      change |(1 + ‖k‖ ^ (2 * m)) * ‖g k‖ ^ 2| ≤ _
      rw [abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1 + ‖k‖ ^ (2 * m)) * (B * ‖g k‖) := by
          gcongr
          simpa only [pow_two] using mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg (g k))
        _ = _ := by ring

private theorem radialPow_le {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    r ^ (2 * m - 1) ≤ 1 + r ^ (2 * m) := by
  by_cases h : r ≤ 1
  · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (pow_nonneg hr _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) (Nat.sub_le _ _)).trans (le_add_of_nonneg_left zero_le_one)

private theorem cotton_weight_density_le (S : TensorTest) (i j : Axis) (k : Space3)
    (w : Space3 → ℝ) (m : ℕ)
    (hw₀ : 0 ≤ w k) (hw : w k * ‖k‖ ^ 6 = ‖k‖ ^ (2 * m - 1)) :
    w k * ‖transformSchwartz (cottonTest S i j) k‖ ^ 2 ≤
      12 ^ 2 * ((1 + ‖k‖ ^ (2 * m)) * potentialMass S k) := by
  calc
    _ ≤ w k * (12 ^ 2 * ‖k‖ ^ 6 * potentialMass S k) :=
      mul_le_mul_of_nonneg_left (fourier_cottonTest_sq_le S i j k) hw₀
    _ = 12 ^ 2 * (‖k‖ ^ (2 * m - 1) * potentialMass S k) := by
      rw [← hw]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (radialPow_le (norm_nonneg k) m) (potentialMass_nonneg S k))
      (by positivity)

private theorem cotton_weight_integral_le (S : TensorTest) (i j : Axis)
    (w : Space3 → ℝ) (m : ℕ) (hwM : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) (hw : ∀ k, w k * ‖k‖ ^ 6 = ‖k‖ ^ (2 * m - 1)) :
    (∫ k, w k * ‖transformSchwartz (cottonTest S i j) k‖ ^ 2) ≤
      12 ^ 2 * potentialSobolevSq m S := by
  have hdom := (potentialSobolev_integrable m S).const_mul (12 ^ 2)
  have hle (k : Space3) := cotton_weight_density_le S i j k w m (hw₀ k) (hw k)
  have hInt : Integrable (fun k => w k * ‖transformSchwartz (cottonTest S i j) k‖ ^ 2) :=
    hdom.mono' ((hwM.mul ((transformSchwartz (cottonTest S i j)).continuous.norm.pow _).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw₀ k) (sq_nonneg _))]
        exact hle k)
  simpa only [potentialSobolevSq, integral_const_mul] using integral_mono hInt hdom hle

theorem cotton_positionToLp_le (S : TensorTest) (i j : Axis) :
    ‖positionToLp (transformSchwartz (cottonTest S i j))‖ ≤
      12 * Real.sqrt (potentialSobolevSq 4 S) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [positionToLp_norm_sq, mul_pow, Real.sq_sqrt (potentialSobolevSq_nonneg 4 S)]
  apply cotton_weight_integral_le S i j (fun k => ‖k‖) 4 continuous_norm.measurable norm_nonneg
  intro k
  norm_num
  ring

theorem cotton_momentumToLp_le (S : TensorTest) (i j : Axis) :
    ‖momentumToLp (transformSchwartz (cottonTest S i j))‖ ≤
      12 * Real.sqrt (potentialSobolevSq 3 S) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [momentumToLp_norm_sq, mul_pow, Real.sq_sqrt (potentialSobolevSq_nonneg 3 S)]
  apply cotton_weight_integral_le S i j (fun k => ‖k‖⁻¹) 3 continuous_norm.measurable.inv
    (fun k => inv_nonneg.mpr (norm_nonneg k))
  intro k
  norm_num
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  · rw [show ‖k‖ ^ 6 = ‖k‖ * ‖k‖ ^ 5 by ring, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

private def positionComponentLp (s : Slice) (a : Component) : MomentumLp :=
  positionToLp (transformSchwartz (sliceComponent a s))

private def momentumComponentLp (s : Slice) (a : Component) : MomentumLp :=
  momentumToLp (transformSchwartz (sliceComponent a s))

private def amplitudeComponentLp (h : ℝ) (z : Label) (a : Component) : MomentumLp :=
  fieldScale h • (positionComponentLp z.1 a + Complex.I • momentumComponentLp z.2 a)

private theorem amplitudeComponentLp_coe {h : ℝ} (hh : 0 < h) (z : Label) (a : Component) :
    (amplitudeComponentLp h z a : Space3 → ℂ) =ᵐ[volume] fun k => amplitude h z k a := by
  let p := positionComponentLp z.1 a
  let q := momentumComponentLp z.2 a
  filter_upwards [positionToLp_coe (transformSchwartz (sliceComponent a z.1)),
    momentumToLp_coe (transformSchwartz (sliceComponent a z.2)),
    Lp.coeFn_smul (fieldScale h) (p + Complex.I • q), Lp.coeFn_add p (Complex.I • q),
    Lp.coeFn_smul Complex.I q] with k hp hq hscale hadd hsmul
  change (fieldScale h • (p + Complex.I • q) : MomentumLp) k = _
  rw [hscale, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
    show p k = _ from hp, show q k = _ from hq,
    ← fourierSlice_component, ← fourierSlice_component, amplitude_eq_weighted hh]
  rfl

private theorem normAmp_amplitude_eq {h : ℝ} (hh : 0 < h) (z : Label) :
    normAmp (amplitude h z) = Real.sqrt (∑ a, ‖amplitudeComponentLp h z a‖ ^ 2) := by
  have hpair (a : Component) :
      (∫ k, conj (amplitude h z k a) * amplitude h z k a) =
        ((‖amplitudeComponentLp h z a‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ⟪amplitudeComponentLp h z a, amplitudeComponentLp h z a⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [amplitudeComponentLp_coe hh z a] with k hk
        rw [hk, RCLike.inner_apply']
      _ = _ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm
  simp only [normAmp, pairAmp]
  rw [integral_finsetSum]
  · simp only [hpair, Complex.re_sum, Complex.ofReal_re]
  · intro a _
    have hLp := (amplitude_valid hh z).1 a
    exact hLp.star.integrable_mul hLp

private theorem normAmp_amplitude_le {h : ℝ} (hh : 0 < h) (z : Label) {P Q : ℝ}
    (hp : ∀ a, ‖positionComponentLp z.1 a‖ ≤ P)
    (hq : ∀ a, ‖momentumComponentLp z.2 a‖ ≤ Q) :
    normAmp (amplitude h z) ≤
      Real.sqrt (Fintype.card Component) * (‖fieldScale h‖ * (P + Q)) := by
  let K := ‖fieldScale h‖ * (P + Q)
  have hP := (norm_nonneg _).trans (hp sc)
  have hQ := (norm_nonneg _).trans (hq sc)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcomp (a : Component) : ‖amplitudeComponentLp h z a‖ ≤ K := by
    rw [amplitudeComponentLp, norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact add_le_add (hp a) (hq a)
  rw [normAmp_amplitude_eq hh]
  calc
    _ ≤ Real.sqrt (∑ _ : Component, K ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hcomp a) _)
    _ = _ := by simp [Real.sqrt_mul, Real.sqrt_sq hK, K]

/-- A uniform inverse-power estimate on the retained distance window, for
every exponent and all scales at least 64. -/
def RapidBound (C : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ L : ℝ, ∃ A ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R, f R d ≤ A * R ^ (-L)

/-- The spatial scalar budgets from the shell-cut and first-derivative estimates. -/
structure ScalarOmissionBounds (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ → Test) : Prop where
  l1 : RapidBound C (fun R d => ∫ x, ‖omittedWave C R (f R d) x‖)
  l2Sq : RapidBound C (fun R d => ∫ x, ‖omittedWave C R (f R d) x‖ ^ 2)
  firstSq : RapidBound C (fun R d =>
    ∑ i : Axis, ∫ x, ‖(∂_{axis i} (omittedTest C R hC (f R d))) x‖ ^ 2)

private theorem sqrt_rapid {C : ℝ} {f : ℝ → ℝ → ℝ} (hf : RapidBound C f) :
    RapidBound C (fun R d => Real.sqrt (f R d)) := by
  intro L
  obtain ⟨A, hA, hbound⟩ := hf (2 * L)
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, fun R hR d hd => ?_⟩
  have hR₀ : 0 ≤ R := by linarith
  have he : (R ^ (-L)) ^ 2 = R ^ (-(2 * L)) := by
    rw [← Real.rpow_mul_natCast hR₀]
    push_cast
    congr 1
    ring
  have h := Real.sqrt_le_sqrt (hbound R hR d hd)
  rw [← he, Real.sqrt_mul hA, Real.sqrt_sq (Real.rpow_nonneg hR₀ _)] at h
  exact h

/-- The physical amplitude difference for the actual compact label is rapidly
small on the common retained window. The uncut inverse-Cotton identification
and the omitted-potential Sobolev budgets remain explicit inputs. -/
theorem compactLabel_amplitude_rapid {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (q p : ℝ → ℝ → CauchyTests) (target : ℝ → ℝ → Amp)
    (huncut : ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      target R d = amplitude h ((q R d).slice, (p R d).slice))
    (hqScalar : ScalarOmissionBounds C hC (fun R d => (q R d).scalar))
    (hpScalar : ScalarOmissionBounds C hC (fun R d => (p R d).scalar))
    (hqTensor : RapidBound C (fun R d => potentialSobolevSq 4 ((q R d).omitted (R := R) hC).potential))
    (hpTensor : RapidBound C (fun R d => potentialSobolevSq 3 ((p R d).omitted (R := R) hC).potential))
    (L : ℝ) :
    ∃ A ≥ 0, ∀ R (hR : 64 ≤ R), ∀ d ∈ detectorInterval C R,
      normAmp (target R d - amplitude h (compactLabel hC (by linarith : 1 ≤ R) (q R d) (p R d))) ≤
        A * R ^ (-L) := by
  obtain ⟨P, hP, _, _, hq⟩ :=
    omittedTest_halfWeights_rapid C hC _ hqScalar.l1 hqScalar.l2Sq hqScalar.firstSq L
  obtain ⟨_, _, Q, hQ, hp⟩ :=
    omittedTest_halfWeights_rapid C hC _ hpScalar.l1 hpScalar.l2Sq hpScalar.firstSq L
  obtain ⟨B, hB, hqT⟩ := sqrt_rapid hqTensor L
  obtain ⟨D, hD, hpT⟩ := sqrt_rapid hpTensor L
  let Kq := P + 12 * B
  let Kp := Q + 12 * D
  let A := Real.sqrt (Fintype.card Component) * (‖fieldScale h‖ * (Kq + Kp))
  refine ⟨A, by dsimp [A, Kq, Kp]; positivity, fun R hR d hd => ?_⟩
  let zq := (q R d).omitted (R := R) hC
  let zp := (p R d).omitted (R := R) hC
  let u := R ^ (-L)
  have hu : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hpos (a : Component) : ‖positionComponentLp zq.slice a‖ ≤ Kq * u := by
    rcases a with ⟨i, j⟩ | a
    · change ‖positionToLp (transformSchwartz (cottonTest zq.potential i j))‖ ≤ _
      calc
        _ ≤ 12 * Real.sqrt (potentialSobolevSq 4 zq.potential) := cotton_positionToLp_le _ _ _
        _ ≤ 12 * (B * u) := mul_le_mul_of_nonneg_left (hqT R hR d hd) (by positivity)
        _ ≤ _ := by dsimp [Kq]; linarith [mul_nonneg hP hu]
    · change ‖positionToLp (transformSchwartz zq.scalar)‖ ≤ _
      exact ((hq R hR d hd).1).trans (mul_le_mul_of_nonneg_right (by dsimp [Kq]; linarith) hu)
  have hmom (a : Component) : ‖momentumComponentLp zp.slice a‖ ≤ Kp * u := by
    rcases a with ⟨i, j⟩ | a
    · change ‖momentumToLp (transformSchwartz (cottonTest zp.potential i j))‖ ≤ _
      calc
        _ ≤ 12 * Real.sqrt (potentialSobolevSq 3 zp.potential) := cotton_momentumToLp_le _ _ _
        _ ≤ 12 * (D * u) := mul_le_mul_of_nonneg_left (hpT R hR d hd) (by positivity)
        _ ≤ _ := by dsimp [Kp]; linarith [mul_nonneg hQ hu]
    · change ‖momentumToLp (transformSchwartz zp.scalar)‖ ≤ _
      exact ((hp R hR d hd).2).trans (mul_le_mul_of_nonneg_right (by dsimp [Kp]; linarith) hu)
  rw [huncut R hR d hd, ← amplitude_sub_label, label_sub_compactLabel]
  refine (normAmp_amplitude_le hh (zq.slice, zp.slice) hpos hmom).trans_eq ?_
  dsimp only [A]
  ring

end QG.Scalar.Evaporation.TerminalCompactLabels
