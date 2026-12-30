import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignRotation

/-! The real partner angular frame on the literal two-port occupations. -/

noncomputable section

open Filter MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Microscopic

abbrev PartnerSpin (s : IdleLaw.Setting) := Fin (Jp s + 1)

abbrev PartnerMagnetic {s : IdleLaw.Setting} (J : PartnerSpin s) := Fin (2 * J.val + 1)

/-- The first magnetic label is the multiplicity label, the second transforms under rotation. -/
abbrev PartnerSpinIndex (s : IdleLaw.Setting) := Σ J : PartnerSpin s, PartnerMagnetic J × PartnerMagnetic J

abbrev PartnerDegreeBlock (s : IdleLaw.Setting) := Fin (2 * Jp s + 1)

def partnerBlockDegree {s : IdleLaw.Setting} (b : PartnerDegreeBlock s) : ℕ := 2 * Jp s + b.val

abbrev PartnerBlockComponent {s : IdleLaw.Setting} (b : PartnerDegreeBlock s) :=
  Fin (2 * partnerBlockDegree b + 1)

/-- One pair of ordinary scalar components at each allowed equal-degree block. -/
abbrev PartnerPairIndex (s : IdleLaw.Setting) :=
  Σ b : PartnerDegreeBlock s, PartnerBlockComponent b × PartnerBlockComponent b

def partnerCopyBlock {s : IdleLaw.Setting} (a : PartnerSpinIndex s) : PartnerDegreeBlock s :=
  ⟨a.2.1.val, by have := a.1.isLt; have := a.2.1.isLt; omega⟩

theorem partnerBlockDegree_allowed {s : IdleLaw.Setting} (b : PartnerDegreeBlock s) :
    partnerBlockDegree b ∈ Finset.Icc (2 * Jp s) (4 * Jp s) := by
  have := b.isLt
  exact Finset.mem_Icc.mpr ⟨by unfold partnerBlockDegree; omega, by unfold partnerBlockDegree; omega⟩

theorem partnerCopyBlock_injective {s : IdleLaw.Setting} (J : PartnerSpin s)
    (m : PartnerMagnetic J) :
    Function.Injective (fun k : PartnerMagnetic J => partnerCopyBlock (⟨J, k, m⟩ : PartnerSpinIndex s)) :=
  fun _ _ h => Fin.ext (congrArg (fun b : PartnerDegreeBlock s => b.val) h)

def partnerRetag {s : IdleLaw.Setting} (a : PartnerSpinIndex s) (m : PartnerMagnetic a.1) :
    PartnerSpinIndex s := ⟨a.1, a.2.1, m⟩

/-- The coefficient action on the rotor magnetic label. This is the transpose of the pointwise read. -/
def partnerSpinRotation {s : IdleLaw.Setting} (H : Harmonics) (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    Matrix (PartnerSpinIndex s) (PartnerSpinIndex s) ℝ :=
  fun a b => ∑ m : PartnerMagnetic b.1,
    if a = partnerRetag b m then partnerAngularRotation H b.1.val e b.2.2 m else 0

theorem partnerSpinRotation_sum {s : IdleLaw.Setting} (H : Harmonics)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (v : PartnerSpinIndex s → ℝ) (b : PartnerSpinIndex s) :
    (∑ a, v a * partnerSpinRotation H e a b) =
      ∑ m, v (partnerRetag b m) * partnerAngularRotation H b.1.val e b.2.2 m := by
  simp only [partnerSpinRotation, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single (partnerRetag b m)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- The simultaneous action on coefficients in the two literal scalar copies of one degree. -/
def partnerBlockRotation {s : IdleLaw.Setting} (H : Harmonics) (e : Space3 ≃ₗᵢ[ℝ] Space3)
    (x y : PartnerPairIndex s) : ℝ :=
  if h : y.1 = x.1 then
    let ij : PartnerBlockComponent x.1 × PartnerBlockComponent x.1 := h ▸ y.2
    partnerAngularRotation H (partnerBlockDegree x.1) e ij.1 x.2.1 *
      partnerAngularRotation H (partnerBlockDegree x.1) e ij.2 x.2.2
  else 0

theorem partnerBlockRotation_same {s : IdleLaw.Setting} (H : Harmonics)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (b : PartnerDegreeBlock s)
    (x y : PartnerBlockComponent b × PartnerBlockComponent b) :
    partnerBlockRotation H e ⟨b,x⟩ ⟨b,y⟩ =
      partnerAngularRotation H (partnerBlockDegree b) e y.1 x.1 *
        partnerAngularRotation H (partnerBlockDegree b) e y.2 x.2 := by
  simp [partnerBlockRotation]

private def partnerRealSpinZero {s : IdleLaw.Setting} (b : PartnerDegreeBlock s)
    (ij : PartnerBlockComponent b × PartnerBlockComponent b) : ℝ :=
  if ij.1 = ij.2 then (Real.sqrt (2 * partnerBlockDegree b + 1 : ℝ))⁻¹ else 0

private theorem partnerRealSpinZero_cast {s : IdleLaw.Setting} (b : PartnerDegreeBlock s)
    (ij : PartnerBlockComponent b × PartnerBlockComponent b) :
    (partnerRealSpinZero b ij : ℂ) = partnerSpinZeroCoefficient (partnerBlockDegree b) ij.1 ij.2 := by
  simp only [partnerRealSpinZero, partnerSpinZeroCoefficient, apply_ite Complex.ofReal,
    Complex.ofReal_zero, partnerSpinZeroWeight, Complex.ofReal_inv]

/-- Real Clebsch–Gordan data on each allowed tensor block. The tracelessness field
is orthogonality to the existing diagonal spin-zero vector. -/
structure PartnerHigherSpin (s : IdleLaw.Setting) (H : Harmonics) where
  column : ∀ (b : PartnerDegreeBlock s) (J : PartnerSpin s), 0 < J.val →
    PartnerMagnetic J → PartnerBlockComponent b × PartnerBlockComponent b → ℝ
  gram : ∀ (b : PartnerDegreeBlock s) (J K : PartnerSpin s) (hJ : 0 < J.val) (hK : 0 < K.val)
    (m : PartnerMagnetic J) (n : PartnerMagnetic K),
    (∑ ij, column b J hJ m ij * column b K hK n ij) =
      if (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨K,n⟩ then 1 else 0
  traceZero : ∀ b J hJ m, (∑ i, column b J hJ m (i,i)) = 0
  rotate : ∀ (g : Mat3) (hg : spinFrame g) (b : PartnerDegreeBlock s)
    (J : PartnerSpin s) (hJ : 0 < J.val) (m : PartnerMagnetic J)
    (ab : PartnerBlockComponent b × PartnerBlockComponent b),
    let e := partnerAngularSpatial g hg.1
    (∑ ij, (partnerAngularRotation H (partnerBlockDegree b) e ij.1 ab.1 *
        partnerAngularRotation H (partnerBlockDegree b) e ij.2 ab.2) * column b J hJ m ij) =
      ∑ n, column b J hJ n ab * partnerAngularRotation H J.val e m n

def PartnerHigherSpin.fullColumn {s : IdleLaw.Setting} {H : Harmonics}
    (C : PartnerHigherSpin s H) (b : PartnerDegreeBlock s) (J : PartnerSpin s)
    (m : PartnerMagnetic J) (ij : PartnerBlockComponent b × PartnerBlockComponent b) : ℝ :=
  if hJ : 0 < J.val then C.column b J hJ m ij else partnerRealSpinZero b ij

private theorem partnerRealSpinZero_gram {s : IdleLaw.Setting} (b : PartnerDegreeBlock s) :
    (∑ ij, partnerRealSpinZero b ij * partnerRealSpinZero b ij) = 1 := by
  have h (i j : PartnerBlockComponent b) :
      ‖partnerSpinZeroCoefficient (partnerBlockDegree b) i j‖ ^ 2 =
        partnerRealSpinZero b (i,j) * partnerRealSpinZero b (i,j) := by
    rw [← partnerRealSpinZero_cast b (i,j), Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
  simpa only [Fintype.sum_prod_type, h] using
    (partnerSpinZeroCoefficient_normalized (partnerBlockDegree b))

private theorem partnerRealSpinZero_orthogonal {s : IdleLaw.Setting} {H : Harmonics}
    (C : PartnerHigherSpin s H) (b : PartnerDegreeBlock s) (J : PartnerSpin s)
    (hJ : 0 < J.val) (m : PartnerMagnetic J) :
    (∑ ij, partnerRealSpinZero b ij * C.column b J hJ m ij) = 0 := by
  rw [Fintype.sum_prod_type]
  have hdiag (i : PartnerBlockComponent b) :
      (∑ j, partnerRealSpinZero b (i,j) * C.column b J hJ m (i,j)) =
        (Real.sqrt (2 * partnerBlockDegree b + 1 : ℝ))⁻¹ * C.column b J hJ m (i,i) := by
    rw [Finset.sum_eq_single i]
    · simp [partnerRealSpinZero]
    · intro j _ hj
      simp [partnerRealSpinZero, Ne.symm hj]
    · simp
  simp_rw [hdiag]
  rw [← Finset.mul_sum, C.traceZero, mul_zero]

private theorem partnerZeroLabel_eq {s : IdleLaw.Setting} (J K : PartnerSpin s)
    (hJ : ¬ 0 < J.val) (hK : ¬ 0 < K.val) (m : PartnerMagnetic J) (n : PartnerMagnetic K) :
    (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨K,n⟩ := by
  have h : J = K := Fin.ext (by omega)
  subst K
  have he : m = n := Fin.ext (by have := m.isLt; have := n.isLt; omega)
  simp [he]

private theorem partnerHigherSpin_fullGram {s : IdleLaw.Setting} {H : Harmonics}
    (C : PartnerHigherSpin s H) (b : PartnerDegreeBlock s)
    (J K : PartnerSpin s) (m : PartnerMagnetic J) (n : PartnerMagnetic K) :
    (∑ ij, C.fullColumn b J m ij * C.fullColumn b K n ij) =
      if (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨K,n⟩ then 1 else 0 := by
  by_cases hJ : 0 < J.val <;> by_cases hK : 0 < K.val
  · simpa [PartnerHigherSpin.fullColumn, hJ, hK] using C.gram b J K hJ hK m n
  · have hne : (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) ≠ ⟨K,n⟩ :=
      fun h => hK (by have he : J = K := congrArg Sigma.fst h; rwa [← he])
    simpa [PartnerHigherSpin.fullColumn, hJ, hK, hne, mul_comm] using
      partnerRealSpinZero_orthogonal C b J hJ m
  · have hne : (⟨J,m⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) ≠ ⟨K,n⟩ :=
      fun h => hJ (by have he : J = K := congrArg Sigma.fst h; rwa [he])
    simpa [PartnerHigherSpin.fullColumn, hJ, hK, hne] using
      partnerRealSpinZero_orthogonal C b K hK n
  · rw [ite_eq_left (partnerZeroLabel_eq J K hJ hK m n)]
    simpa [PartnerHigherSpin.fullColumn, hJ, hK] using partnerRealSpinZero_gram b

/-- Place one copy of each spin on the degree determined by its multiplicity label. -/
def PartnerHigherSpin.installed {s : IdleLaw.Setting} {H : Harmonics} (C : PartnerHigherSpin s H) :
    Matrix (PartnerPairIndex s) (PartnerSpinIndex s) ℝ :=
  fun x a => if x.1 = partnerCopyBlock a then C.fullColumn x.1 a.1 a.2.2 x.2 else 0

theorem partnerInstalled_gram {s : IdleLaw.Setting} {H : Harmonics} (C : PartnerHigherSpin s H) :
    C.installedᵀ * C.installed = 1 := by
  ext a d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, PartnerHigherSpin.installed]
  by_cases hc : partnerCopyBlock a = partnerCopyBlock d
  · have hsum (b : PartnerDegreeBlock s) :
        (∑ ij, (if b = partnerCopyBlock a then C.fullColumn b a.1 a.2.2 ij else 0) *
          (if b = partnerCopyBlock d then C.fullColumn b d.1 d.2.2 ij else 0)) =
        if b = partnerCopyBlock a then
          ∑ ij, C.fullColumn b a.1 a.2.2 ij * C.fullColumn b d.1 d.2.2 ij else 0 := by
      by_cases hb : b = partnerCopyBlock a <;> simp [hb, ← hc]
    simp_rw [hsum, partnerHigherSpin_fullGram]
    rw [Finset.sum_eq_single (partnerCopyBlock a)]
    · have he :
          (⟨a.1,a.2.2⟩ : Σ J : PartnerSpin s, PartnerMagnetic J) = ⟨d.1,d.2.2⟩ ↔
            a = d := by
        constructor
        · obtain ⟨J,k,m⟩ := a
          obtain ⟨K,l,n⟩ := d
          intro eq
          have hJK : J = K := congrArg Sigma.fst eq
          subst K
          have hkl : k = l := Fin.ext (congrArg (fun b : PartnerDegreeBlock s => b.val) hc)
          have hmn : m = n := by simpa using eq
          subst l n
          rfl
        · intro h
          subst d
          rfl
      simp [he, Matrix.one_apply]
    · intro b _ hb
      simp [hb]
    · simp
  · have hne : a ≠ d := fun h => hc (congrArg partnerCopyBlock h)
    rw [Matrix.one_apply, ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = partnerCopyBlock a
    · have hc' : b ≠ partnerCopyBlock d := fun h => hc (hb.symm.trans h)
      simp [hc']
    · simp [hb]

private theorem partnerHarmonic_zeroRotation (H : Harmonics) (e : Space3 ≃ₗᵢ[ℝ] Space3)
    (m n : Fin (2*0+1)) : partnerAngularRotation H 0 e m n = 1 := by
  have hconst (x : Space3) : H.Y 0 m x = H.Y 0 m 0 := by
    simpa using (H.homogeneous 0 m (0 : ℝ) x).symm
  have h (x : Space3) : H.Y 0 m (e x) = H.Y 0 m x := (hconst _).trans (hconst _).symm
  have hmn : m = n := Fin.ext (by have := m.isLt; have := n.isLt; omega)
  subst n
  simp [partnerAngularRotation, h, H.orthogonal]

private theorem partnerRealSpinZero_rotate {s : IdleLaw.Setting} (b : PartnerDegreeBlock s)
    (H : Harmonics) (e : Space3 ≃ₗᵢ[ℝ] Space3)
    (ab : PartnerBlockComponent b × PartnerBlockComponent b) :
    (∑ ij, (partnerAngularRotation H (partnerBlockDegree b) e ij.1 ab.1 *
        partnerAngularRotation H (partnerBlockDegree b) e ij.2 ab.2) *
          partnerRealSpinZero b ij) = partnerRealSpinZero b ab := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Fintype.sum_prod_type]
  simp only [Complex.ofReal_mul, partnerRealSpinZero_cast]
  simpa only [mul_comm _ (partnerSpinZeroCoefficient _ _ _), mul_assoc] using
    partnerSpinZeroCoefficient_fixed H (partnerBlockDegree b) e ab.1 ab.2

private theorem partnerHigherSpin_fullRotate {s : IdleLaw.Setting} {H : Harmonics}
    (C : PartnerHigherSpin s H) (g : Mat3) (hg : spinFrame g) (b : PartnerDegreeBlock s)
    (J : PartnerSpin s) (m : PartnerMagnetic J)
    (ab : PartnerBlockComponent b × PartnerBlockComponent b) :
    let e := partnerAngularSpatial g hg.1
    (∑ ij, (partnerAngularRotation H (partnerBlockDegree b) e ij.1 ab.1 *
        partnerAngularRotation H (partnerBlockDegree b) e ij.2 ab.2) * C.fullColumn b J m ij) =
      ∑ n, C.fullColumn b J n ab * partnerAngularRotation H J.val e m n := by
  dsimp only
  by_cases hJ : 0 < J.val
  · simpa only [PartnerHigherSpin.fullColumn, dite_eq_left hJ] using
      C.rotate g hg b J hJ m ab
  · have hzero : J.val = 0 := by omega
    have hrot (n : PartnerMagnetic J) :
        partnerAngularRotation H J.val (partnerAngularSpatial g hg.1) m n = 1 := by
      have hR (j : ℕ) (hj : j = 0) (u v : Fin (2*j+1)) :
          partnerAngularRotation H j (partnerAngularSpatial g hg.1) u v = 1 := by
        subst j
        exact partnerHarmonic_zeroRotation H _ u v
      exact hR J.val hzero m n
    have : Unique (PartnerMagnetic J) := {
      default := m
      uniq := fun n => Fin.ext (by have := m.isLt; have := n.isLt; omega) }
    simp only [PartnerHigherSpin.fullColumn, dite_eq_right hJ, hrot, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
    exact partnerRealSpinZero_rotate b H _ ab

theorem partnerInstalled_rotate {s : IdleLaw.Setting} {H : Harmonics} (C : PartnerHigherSpin s H)
    (g : Mat3) (hg : spinFrame g) :
    Matrix.of (partnerBlockRotation (s := s) H (partnerAngularSpatial g hg.1)) * C.installed =
      C.installed * partnerSpinRotation H (partnerAngularSpatial g hg.1) := by
  let e := partnerAngularSpatial g hg.1
  ext x a
  change (∑ y, partnerBlockRotation H e x y * C.installed y a) =
    ∑ b, C.installed x b * partnerSpinRotation H e b a
  rw [partnerSpinRotation_sum]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_eq_single x.1]
  · simp only [PartnerHigherSpin.installed]
    have hx' (y : PartnerBlockComponent x.1 × PartnerBlockComponent x.1) :
        partnerBlockRotation H e x ⟨x.1, y⟩ =
          partnerAngularRotation H (partnerBlockDegree x.1) e y.1 x.2.1 *
            partnerAngularRotation H (partnerBlockDegree x.1) e y.2 x.2.2 := by
      cases x
      exact partnerBlockRotation_same H e _ _ _
    simp_rw [hx']
    have htag (m : PartnerMagnetic a.1) : partnerCopyBlock (partnerRetag a m) =
        partnerCopyBlock a := rfl
    by_cases hx : x.1 = partnerCopyBlock a
    · simp only [htag, hx, ite_true]
      simpa only [partnerRetag] using partnerHigherSpin_fullRotate C g hg x.1 a.1 a.2.2 x.2
    · simp [hx, htag]
  · intro b _ hb
    simp [partnerBlockRotation, hb]
  · simp

/-- Identification of the real magnetic coordinates with the given frame. The
rotation equality is the actual Haar pairing at the unchanged sign. -/
structure PartnerAngularFrameCoordinates {s : IdleLaw.Setting} {μ : Measure Mat3}
    (H : Harmonics) (D : PartnerFrame.Data s μ) where
  changeBasis : Matrix (PartnerSpinIndex s) (Fin D.n) ℝ
  gram : changeBasisᵀ * changeBasis = 1
  rotation : ∀ (g : Mat3) (hg : spinFrame g) (a : PartnerSpinIndex s) (j : Fin D.n)
    (t : PartnerFrame.Signs),
    let e := partnerAngularSpatial g.transpose (by
      simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1)
    ((∑ b, partnerSpinRotation H e a b * changeBasis b j : ℝ) : ℂ) =
      ∑ k : Fin D.n, (changeBasis a k : ℂ) * D.rotation g (k,t) (j,t)

private theorem angularPairWord_degree {s : IdleLaw.Setting} {pairs : ℕ}
    (L : Layout s pairs) (hL : L.angularLines 0 ≠ L.angularLines 1)
    {l k : ℕ} {i j : Fin (2*l+1)} {a b : Fin (2*k+1)}
    (he : partnerAngularWord L l i j = partnerAngularWord L k a b) : l = k := by
  by_contra hlk
  have hmode : scalarMode l i ≠ scalarMode k a := fun h => hlk (congrArg ModeIndex.degree h)
  have hv := congrArg (fun ν : IdleLaw.Word => ν (scalarMode l i, L.angularLines 0)) he
  simp [partnerAngularWord, hL, hmode] at hv

/-- The full finite angular-pair coordinate set embeds into the actual words. -/
def partnerPairWordEmbedding {s : IdleLaw.Setting} {pairs : ℕ}
    (L : Layout s pairs) (hL : L.angularLines 0 ≠ L.angularLines 1) :
    PartnerPairIndex s ↪ IdleLaw.Word where
  toFun x := partnerAngularWord L (partnerBlockDegree x.1) x.2.1 x.2.2
  inj' := by
    rintro ⟨b,ij⟩ ⟨c,ab⟩ h
    have hd : partnerBlockDegree b = partnerBlockDegree c := angularPairWord_degree L hL h
    have he : b = c := Fin.ext (Nat.add_left_cancel hd)
    subst c
    have hp := partnerAngularWord_injective L (partnerBlockDegree b) hL h
    exact congrArg (Sigma.mk b) hp

/-- The installed rectangular matrix has the actual frame labels as columns. -/
def partnerAngularFrameMatrix {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) : Matrix (PartnerPairIndex s) (Fin D.n) ℝ :=
  C.installed * F.changeBasis

theorem partnerAngularFrameMatrix_gram {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) :
    (partnerAngularFrameMatrix C F)ᵀ * partnerAngularFrameMatrix C F = 1 := by
  rw [partnerAngularFrameMatrix, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc C.installedᵀ, partnerInstalled_gram, Matrix.one_mul, F.gram]

/-- The imported frame rotation has the right action on the constructed coefficient matrix. -/
theorem partnerAngularFrameMatrix_rotate {s : IdleLaw.Setting} {μ : Measure Mat3}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (g : Mat3) (hg : spinFrame g)
    (x : PartnerPairIndex s) (j : Fin D.n) (t : PartnerFrame.Signs) :
    let e := partnerAngularSpatial g.transpose (by
      simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1)
    ((∑ y, partnerBlockRotation H e x y * partnerAngularFrameMatrix C F y j : ℝ) : ℂ) =
      ∑ k : Fin D.n, (partnerAngularFrameMatrix C F x k : ℂ) * D.rotation g (k,t) (j,t) := by
  let ht : spinFrame g.transpose := ⟨by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1,
    (Matrix.det_transpose g).trans hg.2⟩
  let e := partnerAngularSpatial g.transpose ht.1
  change (((Matrix.of (partnerBlockRotation (s := s) H e) *
    partnerAngularFrameMatrix C F) x j : ℝ) : ℂ) = _
  unfold partnerAngularFrameMatrix
  have hm := (Matrix.mul_assoc (Matrix.of (partnerBlockRotation (s := s) H e))
    C.installed F.changeBasis).symm
  have h := partnerInstalled_rotate C g.transpose ht
  let RF : Matrix (PartnerSpinIndex s) (Fin D.n) ℝ := partnerSpinRotation H e * F.changeBasis
  have hM : Matrix.of (partnerBlockRotation (s := s) H e) *
      (C.installed * F.changeBasis : Matrix (PartnerPairIndex s) (Fin D.n) ℝ) =
      C.installed * RF :=
    hm.trans ((congrArg (fun M : Matrix (PartnerPairIndex s) (PartnerSpinIndex s) ℝ =>
      M * F.changeBasis) h).trans (Matrix.mul_assoc _ _ _))
  rw [hM]
  change ((∑ a, C.installed x a * RF a j : ℝ) : ℂ) = _
  have hRF (a : PartnerSpinIndex s) : (RF a j : ℂ) =
      ∑ k : Fin D.n, (F.changeBasis a k : ℂ) * D.rotation g (k,t) (j,t) := F.rotation g hg a j t
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [hRF, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]

/-- The real angle packet in the canonical `PartnerPorts.Data.angle` coordinates. -/
def partnerAngularFrameColumn {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (j : Fin D.n) : IdleLaw.Word →₀ ℂ :=
  Finsupp.embDomain (partnerPairWordEmbedding L hL)
    (Finsupp.equivFunOnFinite.symm fun x => (partnerAngularFrameMatrix C F x j : ℂ))

theorem partnerAngularFrameColumn_read {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (j : Fin D.n) (x : PartnerPairIndex s) :
    partnerAngularFrameColumn C F L hL j (partnerPairWordEmbedding L hL x) =
      (partnerAngularFrameMatrix C F x j : ℂ) := by
  rw [partnerAngularFrameColumn, Finsupp.embDomain_apply_self]
  rfl

theorem partnerAngularFrameColumn_support {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (j : Fin D.n)
    {ν : IdleLaw.Word} (hν : ν ∈ (partnerAngularFrameColumn C F L hL j).support) :
    L.angularWord ν := by
  rw [partnerAngularFrameColumn, Finsupp.support_embDomain, Finset.mem_map] at hν
  obtain ⟨x, _, rfl⟩ := hν
  exact partnerAngularWord_mem L (partnerBlockDegree_allowed x.1) x.2.1 x.2.2

theorem partnerAngularFrameColumn_real {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (j : Fin D.n) (ν : IdleLaw.Word) :
    conj (partnerAngularFrameColumn C F L hL j ν) = partnerAngularFrameColumn C F L hL j ν := by
  let w := partnerAngularFrameColumn C F L hL j
  by_cases hw : ν ∈ w.support
  · have hν : ν ∈ (partnerAngularFrameColumn C F L hL j).support := hw
    rw [partnerAngularFrameColumn, Finsupp.support_embDomain, Finset.mem_map] at hν
    obtain ⟨x, _, rfl⟩ := hν
    rw [partnerAngularFrameColumn_read C F L hL j]
    exact Complex.conj_ofReal _
  · have hν : w ν = 0 := Finsupp.notMem_support_iff.mp hw
    change conj (w ν) = w ν
    simp [hν]

/-- Word-coordinate Gram with counting measure on the coefficient support. -/
theorem partnerAngularFrameColumn_gram {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (i j : Fin D.n) :
    let u := partnerAngularFrameColumn C F L hL i
    let v := partnerAngularFrameColumn C F L hL j
    u.sum (fun ν z => conj z * v ν) = if i = j then 1 else 0 := by
  let W := partnerAngularFrameMatrix C F
  let f := partnerPairWordEmbedding L hL
  let A (i : Fin D.n) : PartnerPairIndex s →₀ ℂ :=
    Finsupp.equivFunOnFinite.symm (fun x => (W x i : ℂ))
  change (Finsupp.embDomain f (A i)).sum
    (fun ν z => conj z * Finsupp.embDomain f (A j) ν) = _
  rw [Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self]
  change (A i).sum (fun x z => conj z * A j x) = _
  rw [Finsupp.sum_fintype _ _ (fun x => by simp)]
  have h := congrArg (fun M : Matrix (Fin D.n) (Fin D.n) ℝ => (M i j : ℂ))
    (partnerAngularFrameMatrix_gram C F)
  simpa only [A, W, Finsupp.coe_equivFunOnFinite_symm, Complex.conj_ofReal,
    Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h

/-- The explicit spin-zero source column of the assembled family is the
previous diagonal column when installed at its unique multiplicity slot. -/
theorem partnerInstalled_spinZero_read {s : IdleLaw.Setting} {H : Harmonics}
    (C : PartnerHigherSpin s H) (J : PartnerSpin s) (hJ : J.val = 0)
    (k m : PartnerMagnetic J) (x : PartnerPairIndex s) :
    (C.installed x ⟨J,k,m⟩ : ℂ) =
      if x.1 = partnerCopyBlock (⟨J,k,m⟩ : PartnerSpinIndex s) then
        partnerSpinZeroCoefficient (partnerBlockDegree x.1) x.2.1 x.2.2 else 0 := by
  have h : ¬ 0 < J.val := by omega
  by_cases hx : x.1 = partnerCopyBlock (⟨J,k,m⟩ : PartnerSpinIndex s)
  · simp [PartnerHigherSpin.installed, PartnerHigherSpin.fullColumn, h, hx, partnerRealSpinZero_cast]
  · simp [PartnerHigherSpin.installed, hx]

private def partnerPairWaveAt {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)
    (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ) (x : PartnerPairIndex s) (p q : Space3) : ℂ :=
  partnerAngularPairWave L c H d slot (partnerBlockDegree x.1) x.2.1 x.2.2 p q

private theorem partnerPairWaveAt_rotate {s : IdleLaw.Setting} {pairs : ℕ} (L : Layout s pairs)
    (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ) (e : Space3 ≃ₗᵢ[ℝ] Space3)
    (y : PartnerPairIndex s) (p q : Space3) :
    partnerPairWaveAt L c H d slot y (e p) (e q) =
      ∑ x, (partnerBlockRotation H e x y : ℂ) * partnerPairWaveAt L c H d slot x p q := by
  obtain ⟨b,ij⟩ := y
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp only [partnerBlockRotation_same, Complex.ofReal_mul, Fintype.sum_prod_type, partnerPairWaveAt]
    exact partnerAngularPairWave_read L c H d slot (partnerBlockDegree b) e ij.1 ij.2 p q
  · intro a _ ha
    simp [partnerBlockRotation, Ne.symm ha]
  · simp

/-- Original two-port waves contracted with the canonical frame column. -/
def partnerAngularFrameWave {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (c : Constants) (d : Mesh s) (slot : ℤ) (j : Fin D.n) (p q : Space3) : ℂ :=
  ∑ x, (partnerAngularFrameMatrix C F x j : ℂ) * partnerPairWaveAt L c H d slot x p q

theorem partnerAngularFrameWave_rotate {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (c : Constants) (d : Mesh s) (slot : ℤ) (g : Mat3) (hg : spinFrame g)
    (j : Fin D.n) (t : PartnerFrame.Signs) (p q : Space3) :
    let e := partnerAngularSpatial g.transpose (by
      simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1)
    partnerAngularFrameWave C F L c d slot j (e p) (e q) =
      ∑ k : Fin D.n, D.rotation g (k,t) (j,t) * partnerAngularFrameWave C F L c d slot k p q := by
  let e := partnerAngularSpatial g.transpose (by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1)
  let W := fun x => partnerPairWaveAt L c H d slot x p q
  change (∑ y, (partnerAngularFrameMatrix C F y j : ℂ) * partnerPairWaveAt L c H d slot y (e p) (e q)) =
    ∑ k : Fin D.n, D.rotation g (k,t) (j,t) * ∑ x, (partnerAngularFrameMatrix C F x k : ℂ) * W x
  simp_rw [partnerPairWaveAt_rotate L c H d slot e, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (x : PartnerPairIndex s) :
      (∑ y, (partnerAngularFrameMatrix C F y j : ℂ) * ((partnerBlockRotation H e x y : ℂ) * W x)) =
        ∑ k : Fin D.n, (D.rotation g (k,t) (j,t) * (partnerAngularFrameMatrix C F x k : ℂ)) * W x := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using
      partnerAngularFrameMatrix_rotate C F g hg x j t
  calc
    _ = ∑ x, ∑ k : Fin D.n, (D.rotation g (k,t) (j,t) *
        (partnerAngularFrameMatrix C F x k : ℂ)) * W x :=
      Finset.sum_congr rfl fun x _ => h x
    _ = _ := by rw [Finset.sum_comm]; simp only [mul_assoc]

/-- Multiplying the angular wave by the literal alternating factor gives
the odd spatial sector and adds no rotation multiplier. -/
theorem partnerAngularFrameWave_oddSector_rotate {s : IdleLaw.Setting} {μ : Measure Mat3} {pairs : ℕ}
    {H : Harmonics} {D : PartnerFrame.Data s μ} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (c : Constants) (d : Mesh s) (slot : ℤ) (g : Mat3) (hg : spinFrame g)
    (j : Fin D.n) (t : Bool) (p q : Space3) (u : Fin 3 → Space3) :
    let e := partnerAngularSpatial g.transpose (by
      simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1)
    partnerAngularFrameWave C F L c d slot j (e p) (e q) *
        partnerSignPortWave L c H d slot (fun i => e (u i)) =
      ∑ k : Fin D.n, D.rotation g (k,(true,t)) (j,(true,t)) *
        (partnerAngularFrameWave C F L c d slot k p q * partnerSignPortWave L c H d slot u) := by
  have hgt : spinFrame g.transpose := ⟨by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1,
    (Matrix.det_transpose g).trans hg.2⟩
  dsimp only
  rw [partnerAngularFrameWave_rotate C F L c d slot g hg j (true,t) p q]
  simp_rw [partnerAngularSpatial_apply _ _ (u _)]
  rw [partnerSignPortWave_singlet L c H d slot g.transpose hgt, Finset.sum_mul]
  simp only [mul_assoc]

private theorem partnerSpinFrame_transpose {g : Mat3} (hg : spinFrame g) : spinFrame g.transpose :=
  ⟨by simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1,
    (Matrix.det_transpose g).trans hg.2⟩

private theorem partnerSpinFrame_mul {g h : Mat3} (hg : spinFrame g) (hh : spinFrame h) :
    spinFrame (g * h) := by
  refine ⟨?_, by rw [Matrix.det_mul, hg.2, hh.2, one_mul]⟩
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc h.transpose g.transpose g,
    hg.1, Matrix.mul_one, hh.1]

private theorem partnerSpatial_mul {g h : Mat3} (hg : spinFrame g) (hh : spinFrame h) :
    partnerAngularSpatial (g * h) (partnerSpinFrame_mul hg hh).1 =
      (partnerAngularSpatial h hh.1).trans (partnerAngularSpatial g hg.1) := by
  ext p : 1
  change partnerAngularSpatial (g * h) (partnerSpinFrame_mul hg hh).1 p =
    partnerAngularSpatial g hg.1 (partnerAngularSpatial h hh.1 p)
  simp only [partnerAngularSpatial_apply, Matrix.mulVec_mulVec]

/-- Real spherical matrix coefficient, with the Haar normalization. The
magnetic coordinate transforms under left translation. -/
def partnerRotorRead {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s) (g : Mat3) : ℝ :=
  if hg : spinFrame g then
    Real.sqrt (2 * a.1.val + 1 : ℝ) *
      partnerAngularRotation H a.1.val (partnerAngularSpatial g hg.1) a.2.2 a.2.1
  else 0

/-- The canonical pullback `h ↦ gᵀ * h` induces the same magnetic action
as the concrete momentum pullback `p ↦ gᵀ p`. -/
theorem partnerRotorRead_translate {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s)
    (g h : Mat3) (hg : spinFrame g) (hh : spinFrame h) :
    let e := partnerAngularSpatial g.transpose (partnerSpinFrame_transpose hg).1
    partnerRotorRead H a (g.transpose * h) =
      ∑ b, partnerRotorRead H b h * partnerSpinRotation H e b a := by
  dsimp only
  rw [partnerSpinRotation_sum]
  have ht := partnerSpinFrame_transpose hg
  rw [partnerRotorRead, dite_eq_left (partnerSpinFrame_mul ht hh), partnerSpatial_mul ht hh,
    partnerAngularRotation_trans]
  change Real.sqrt (2 * a.1.val + 1 : ℝ) *
    (∑ m, partnerAngularRotation H a.1.val (partnerAngularSpatial g.transpose ht.1) a.2.2 m *
      partnerAngularRotation H a.1.val (partnerAngularSpatial h hh.1) m a.2.1) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [partnerRotorRead, dite_eq_left hh]
  simp only [partnerRetag]
  ring

/-- The remaining Haar basis input consists of the spherical matrix-coefficient
Gram and completeness for the actual finite polynomial frame being installed. -/
structure PartnerRotorBasis {s : IdleLaw.Setting} {μ : Measure Mat3}
    (H : Harmonics) (D : PartnerFrame.Data s μ) where
  memLp : ∀ a : PartnerSpinIndex s, MemLp (fun h => (partnerRotorRead H a h : ℂ)) 2 μ
  gram : ∀ a b : PartnerSpinIndex s,
    (∫ h, partnerRotorRead H a h * partnerRotorRead H b h ∂μ) = if a = b then 1 else 0
  coefficients : Matrix (PartnerSpinIndex s) (Fin D.n) ℝ
  expand : ∀ j h, spinFrame h → D.basis j h =
    ∑ a, (coefficients a j : ℂ) * (partnerRotorRead H a h : ℂ)

private theorem partnerFrameDegree_translate {n : ℕ} {f : Mat3 → ℂ}
    (hf : f ∈ Driven.degree n) (g : Mat3) : (fun h => f (g * h)) ∈ Driven.degree n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, a, b, rfl⟩ := hf
    have product_expansion (h : Mat3) :
        (∏ r, ((g * h) (a r) (b r) : ℂ)) =
          ∑ q : Fin k → Axis, (∏ r, (g (a r) (q r) : ℂ)) * ∏ r, (h (q r) (b r) : ℂ) := by
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.prod_mul_distrib]
    have hsum : (fun h : Mat3 => ∏ r, ((g * h) (a r) (b r) : ℂ)) =
        ∑ q : Fin k → Axis, (∏ r, (g (a r) (q r) : ℂ)) •
          (fun h : Mat3 => ∏ r, (h (q r) (b r) : ℂ)) := by
      funext h
      rw [Finset.sum_apply]
      exact product_expansion h
    rw [hsum]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hk, q, b, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add f h _ _ hf hh => exact Submodule.add_mem _ hf hh
  | smul z f _ hf => exact Submodule.smul_mem _ z hf

section RotorIdentification

variable {s : IdleLaw.Setting} {μ : Measure Mat3} {H : Harmonics} {D : PartnerFrame.Data s μ}
  (B : PartnerRotorBasis H D) (hμ : uniformFrames μ)

include B in
private theorem partnerRotorPair_integrable (a b : PartnerSpinIndex s) :
    Integrable (fun h => (partnerRotorRead H a h : ℂ) * (partnerRotorRead H b h : ℂ)) μ :=
  (B.memLp a).integrable_mul (B.memLp b)

include B in
private theorem partnerRotorPair_integral (a b : PartnerSpinIndex s) :
    (∫ h, (partnerRotorRead H a h : ℂ) * (partnerRotorRead H b h : ℂ) ∂μ) =
      if a = b then 1 else 0 := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, B.gram]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

include B hμ in
private theorem partnerRotor_extract (a : PartnerSpinIndex s) (u : PartnerSpinIndex s → ℂ)
    (f : Mat3 → ℂ) (hf : ∀ h, spinFrame h → f h = ∑ b, u b * (partnerRotorRead H b h : ℂ)) :
    (∫ h, (partnerRotorRead H a h : ℂ) * f h ∂μ) = u a := by
  have he : (fun h => (partnerRotorRead H a h : ℂ) * f h) =ᵐ[μ]
      (fun h => ∑ b, u b * ((partnerRotorRead H a h : ℂ) * (partnerRotorRead H b h : ℂ))) := by
    filter_upwards [hμ.2.1] with h hh
    rw [hf h hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [integral_congr_ae he, integral_finsetSum]
  · simp_rw [integral_const_mul, partnerRotorPair_integral B]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _
    exact (partnerRotorPair_integrable B a b).const_mul _

include B hμ in
private theorem partnerRotorBasis_frame_memLp (j : Fin D.n) : MemLp (D.basis j) 2 μ := by
  apply MemLp.ae_eq (f := fun h => ∑ a, (B.coefficients a j : ℂ) * (partnerRotorRead H a h : ℂ))
  · filter_upwards [hμ.2.1] with h hh
    exact (B.expand j h hh).symm
  · exact memLp_finsetSum _ fun a _ => (B.memLp a).const_mul _

include B hμ in
private theorem partnerRotorBasis_coordinatesGram : B.coefficientsᵀ * B.coefficients = 1 := by
  ext i j
  have he : (fun h => conj (D.basis i h) * D.basis j h) =ᵐ[μ]
      fun h => ∑ a, (B.coefficients a i : ℂ) * ((partnerRotorRead H a h : ℂ) * D.basis j h) := by
    filter_upwards [hμ.2.1] with h hh
    rw [D.realBasis i h hh, B.expand i h hh, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := D.orthogonal i j
  rw [integral_congr_ae he, integral_finsetSum] at h
  · simp_rw [integral_const_mul, partnerRotor_extract B hμ _ _ _ (B.expand j)] at h
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h
  · intro a _
    exact ((B.memLp a).integrable_mul (partnerRotorBasis_frame_memLp B hμ j)).const_mul _

private theorem partnerRotorBasis_expansion_rotate (g : Mat3) (hg : spinFrame g)
    (j : Fin D.n) (h : Mat3) (hh : spinFrame h) :
    let e := partnerAngularSpatial g.transpose (partnerSpinFrame_transpose hg).1
    D.basis j (g.transpose * h) =
      ∑ a : PartnerSpinIndex s, ((∑ b, partnerSpinRotation H e a b * B.coefficients b j : ℝ) : ℂ) *
        (partnerRotorRead H a h : ℂ) := by
  let e := partnerAngularSpatial g.transpose (partnerSpinFrame_transpose hg).1
  dsimp only
  rw [B.expand j _ (partnerSpinFrame_mul (partnerSpinFrame_transpose hg) hh)]
  have hr (b : PartnerSpinIndex s) : partnerRotorRead H b (g.transpose * h) =
      ∑ a, partnerRotorRead H a h * partnerSpinRotation H e a b := partnerRotorRead_translate H b g h hg hh
  simp_rw [hr, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

include B hμ in
private theorem partnerRotorBasis_canonicalAction (g : Mat3) (hg : spinFrame g)
    (a : PartnerSpinIndex s) (j : Fin D.n) (t : PartnerFrame.Signs) :
    let e := partnerAngularSpatial g.transpose (partnerSpinFrame_transpose hg).1
    ((∑ b, partnerSpinRotation H e a b * B.coefficients b j : ℝ) : ℂ) =
      ∑ k : Fin D.n, (B.coefficients a k : ℂ) * D.rotation g (k,t) (j,t) := by
  let e := partnerAngularSpatial g.transpose (partnerSpinFrame_transpose hg).1
  let f := fun h => D.basis j (g.transpose * h)
  have hf : f ∈ Driven.degree (Jp s) := partnerFrameDegree_translate (D.angular j) g.transpose
  have hL := partnerRotor_extract B hμ a
    (fun a => ((∑ b, partnerSpinRotation H e a b * B.coefficients b j : ℝ) : ℂ))
    f (partnerRotorBasis_expansion_rotate B g hg j)
  have hD (h : Mat3) (hh : spinFrame h) :
      f h = ∑ k : Fin D.n, D.rotation g (k,t) (j,t) * D.basis k h := by
    simpa only [PartnerFrame.Data.rotation, ite_true, f] using D.complete f hf h hh
  have hR (h : Mat3) (hh : spinFrame h) :
      f h = ∑ a, (∑ k : Fin D.n, (B.coefficients a k : ℂ) * D.rotation g (k,t) (j,t)) *
        (partnerRotorRead H a h : ℂ) := by
    rw [hD h hh]
    simp_rw [fun k => B.expand k h hh, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  exact hL.symm.trans (partnerRotor_extract B hμ a _ f hR)

/-- The actual Haar frame identification follows from its spherical coefficient
basis, including the transpose in the canonical action. -/
def PartnerRotorBasis.toFrameCoordinates : PartnerAngularFrameCoordinates H D where
  changeBasis := B.coefficients
  gram := partnerRotorBasis_coordinatesGram B hμ
  rotation := partnerRotorBasis_canonicalAction B hμ

end RotorIdentification

section HarmonicMoments

open private angularSphereMap angularSphereMap_measurePreserving
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem partnerSolid_integrable {f : Angle → ℝ} (hf : Continuous f) : Integrable f solid :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem partnerSolid_integral_rotate (e : Space3 ≃ₗᵢ[ℝ] Space3) {f : Angle → ℝ}
    (hf : Continuous f) :
    (∫ n, f (angularSphereMap e n) ∂solid) = ∫ n, f n ∂solid := by
  have hMP := angularSphereMap_measurePreserving e
  have hm : AEStronglyMeasurable f (Measure.map (angularSphereMap e) solid) := by
    rw [hMP.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hMP.measurable.aemeasurable hm, hMP.map_eq]

private theorem partnerAngularRotation_inverse (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) :
    partnerAngularRotation H l e.symm = (partnerAngularRotation H l e)ᵀ := by
  have ht := partnerAngularRotation_trans H l e e.symm
  rw [LinearIsometryEquiv.self_trans_symm, partnerAngularRotation_identity] at ht
  calc
    partnerAngularRotation H l e.symm =
        partnerAngularRotation H l e.symm *
          (partnerAngularRotation H l e * (partnerAngularRotation H l e)ᵀ) := by
      rw [partnerAngularRotation_mul_transpose, Matrix.mul_one]
    _ = (partnerAngularRotation H l e)ᵀ := by rw [← Matrix.mul_assoc, ← ht, Matrix.one_mul]

private theorem partnerRotation_columnRead (H : Harmonics) (l : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (a : Fin (2*l+1)) (p : Space3) :
    (∑ i, partnerAngularRotation H l e i a * H.Y l i p) = H.Y l a (e.symm p) := by
  have h := partnerAngularRotation_read H l e.symm a p
  rw [partnerAngularRotation_inverse] at h
  exact h.symm

/-- Real three-harmonic moments give explicit unnormalized candidate columns
for the symmetric part of an equal-degree tensor. -/
def partnerHarmonicMoment (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) (ij : Fin (2*l+1) × Fin (2*l+1)) : ℝ :=
  ∫ n : Angle, H.Y l ij.1 n.val * H.Y l ij.2 n.val * H.Y J m n.val ∂solid

theorem partnerHarmonicMoment_symmetric (H : Harmonics) (l J : ℕ)
    (m : Fin (2*J+1)) (i j : Fin (2*l+1)) :
    partnerHarmonicMoment H l J m (i,j) = partnerHarmonicMoment H l J m (j,i) := by
  simp [partnerHarmonicMoment, mul_comm (H.Y l i _) (H.Y l j _)]

/-- The symmetric moment columns intertwine with the exact degree-`J`
optical rotation, before any Gram normalization. -/
theorem partnerHarmonicMoment_rotate (H : Harmonics) (l J : ℕ)
    (e : Space3 ≃ₗᵢ[ℝ] Space3) (m : Fin (2*J+1)) (a b : Fin (2*l+1)) :
    (∑ ij, (partnerAngularRotation H l e ij.1 a * partnerAngularRotation H l e ij.2 b) *
      partnerHarmonicMoment H l J m ij) =
      ∑ k, partnerHarmonicMoment H l J k (a,b) * partnerAngularRotation H J e m k := by
  let R := partnerAngularRotation H l e
  let S := partnerAngularRotation H J e
  let U := H.Y l
  let V := H.Y J
  have hc (i : Fin (2*l+1)) : Continuous (fun n : Angle => U i n.val) :=
    (H.smooth l i 0).continuous.comp continuous_subtype_val
  have hv (k : Fin (2*J+1)) : Continuous (fun n : Angle => V k n.val) :=
    (H.smooth J k 0).continuous.comp continuous_subtype_val
  have hL (ij : Fin (2*l+1) × Fin (2*l+1)) :
      (R ij.1 a * R ij.2 b) * partnerHarmonicMoment H l J m ij =
        ∫ n : Angle, (R ij.1 a * U ij.1 n.val) * (R ij.2 b * U ij.2 n.val) * V m n.val ∂solid := by
    rw [partnerHarmonicMoment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    change _ * (U ij.1 n.val * U ij.2 n.val * V m n.val) = _
    ring
  have hR (k : Fin (2*J+1)) :
      partnerHarmonicMoment H l J k (a,b) * S m k =
        ∫ n : Angle, U a n.val * U b n.val * (S m k * V k n.val) ∂solid := by
    rw [partnerHarmonicMoment, mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    change _ * (U a n.val * U b n.val * V k n.val) = _
    ring
  change (∑ ij, (R ij.1 a * R ij.2 b) * partnerHarmonicMoment H l J m ij) =
    ∑ k, partnerHarmonicMoment H l J k (a,b) * S m k
  simp_rw [hL, hR]
  rw [← integral_finsetSum, ← integral_finsetSum]
  · let f := fun n : Angle =>
      (∑ ij : Fin (2*l+1) × Fin (2*l+1),
        (R ij.1 a * U ij.1 n.val) * (R ij.2 b * U ij.2 n.val) * V m n.val)
    have hf : Continuous f := continuous_finsetSum _ fun ij _ =>
      ((continuous_const.mul (hc ij.1)).mul (continuous_const.mul (hc ij.2))).mul (hv m)
    change (∫ n, f n ∂solid) = _
    rw [← partnerSolid_integral_rotate e hf]
    apply integral_congr_ae
    filter_upwards with n
    change f (angularSphereMap e n) = ∑ k, U a n.val * U b n.val * (S m k * V k n.val)
    dsimp only [f, angularSphereMap]
    rw [← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_mul_sum]
    have hread (j : Fin (2*l+1)) : (∑ i, R i j * U i (e n.val)) = U j n.val := by
      simpa only [e.symm_apply_apply] using partnerRotation_columnRead H l e j (e n.val)
    rw [hread a, hread b]
    exact congrArg (U a n.val * U b n.val * ·) (partnerAngularRotation_read H J e m n.val)
  · intro k _
    exact partnerSolid_integrable (((hc a).mul (hc b)).mul (continuous_const.mul (hv k)))
  · intro ij _
    exact partnerSolid_integrable
      (((continuous_const.mul (hc ij.1)).mul (continuous_const.mul (hc ij.2))).mul (hv m))

end HarmonicMoments

end QG.Scalar.Microscopic
