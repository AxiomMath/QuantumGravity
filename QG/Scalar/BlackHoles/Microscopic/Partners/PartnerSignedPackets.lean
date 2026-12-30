import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketOccupation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignRotation

/-! The scalar and spatial sign carriers in the literal all-slot
Fock occupations of the partner ports. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

open private PortRole portRoles from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout
open private angularOccupation encode_role_sum roleBin roleMode from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerEncodedWords
open private partnerSignWeight_norm_sq from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignRotation

variable {c : Constants} (x : Realized c) (H : Harmonics)
variable {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs)

local notation "L" => partnerPortLayout g hp hc

private theorem modeOfRole_scalar {l : ℕ} {a b : Fin (2*l+1)} {odd : Bool}
    {σ : Equiv.Perm (Fin 3)} (p : PortRole pairs) :
    (roleMode l a b odd σ p).type = .scalar := by
  rcases p with i | i
  · fin_cases i <;> cases odd <;> rfl
  · rfl

theorem partnerEncodedWord_scalar (signs : PartnerFrame.Signs) {v : IdleLaw.Word}
    (hv : (L).angularWord v) (σ : Equiv.Perm (Fin 3))
    (i : Bin) (hi : i ∈ ((L).encode signs v σ).support) : i.1.type = .scalar := by
  obtain ⟨l, _, a, b, hv⟩ := hv
  change v = angularOccupation g hp hc l a b at hv
  subst v
  have hnz := Finsupp.mem_support_iff.mp hi
  rw [encode_role_sum, Finsupp.finsetSum_apply] at hnz
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have he : roleBin g hp hc l a b signs.1 σ r = i := by
    by_contra h
    exact hr (by simp [h])
  rw [← he]
  exact modeOfRole_scalar r

private abbrev AngularWord := {v : IdleLaw.Word // (L).angularWord v}

private theorem positive_encodedWord (signs : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) :
    ∀ i ∈ ((L).encode signs v.val σ).support, 0 < i.2 := by
  intro i hi
  have hline : i.2 ∈ (L).lineList signs := by
    rw [← List.mem_toFinset, ← partnerEncodedWord_frequency_support g hp hc signs v.property σ]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have h := (partnerPortLayout_integer_bounds g hp hc
    (partnerPortLayout_line_mem g hp hc signs hline)).1
  have hB := g.band_pos
  omega

private def encodedWord (signs : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) : VisitSlotWord :=
  ⟨(L).encode signs v.val σ, positive_encodedWord g hp hc signs v σ⟩

private theorem encodedWord_nonzero (signs : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) :
    (encodedWord g hp hc signs v σ).val ≠ 0 := by
  intro he
  have h := partnerEncodedWord_top g hp hc signs v.property σ
  change (encodedWord g hp hc signs v σ).val (monopole,(L).topLine) = 1 at h
  simp [he] at h

private theorem encodedWord_eq (a b : PartnerFrame.Signs) (v w : AngularWord g hp hc)
    (σ τ : Equiv.Perm (Fin 3)) :
    encodedWord g hp hc a v σ = encodedWord g hp hc b w τ ↔
      a = b ∧ v = w ∧ (a.1 = true → σ = τ) := by
  rw [Subtype.ext_iff]
  exact (partnerEncodedWord_eq_iff g hp hc a b v.property w.property σ τ).trans
    (by rw [Subtype.ext_iff])

private abbrev occupiedVector (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) : x.H.E :=
  partnerOccupationVector x H d hs n (encodedWord g hp hc a v σ)

/-- The alternating signed sum uses the same literal encoded words as
the coefficients of the canonical read. -/
def partnerSignedVector (n : ℤ) (a : PartnerFrame.Signs) (v : AngularWord g hp hc) : x.H.E :=
  if a.1 then
    ∑ σ : Equiv.Perm (Fin 3), partnerSignWeight σ • occupiedVector x H d hs g hp hc n a v σ
  else occupiedVector x H d hs g hp hc n a v 1

theorem partnerSignedVector_coherent (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, partnerSignedVector x H d hs g hp hc n a v⟫_ℂ =
      signedOverlap L c H d n a v.val f := by
  by_cases ha : a.1 = true
  · rw [partnerSignedVector, ite_eq_left ha, partnerSign_signedOverlap _ _ _ _ _ _ ha]
    simp only [inner_sum, inner_smul_right, occupiedVector, partnerOccupationVector_coherent x H d hs _ _ f hf]
    rfl
  · rw [partnerSignedVector, ite_eq_right ha, signedOverlap, ite_eq_right ha]
    exact partnerOccupationVector_coherent x H d hs _ _ f hf

theorem partnerSignedVector_inner (n : ℤ) (a b : PartnerFrame.Signs) (v w : AngularWord g hp hc) :
    ⟪partnerSignedVector x H d hs g hp hc n a v, partnerSignedVector x H d hs g hp hc n b w⟫_ℂ =
      if a = b ∧ v = w then 1 else 0 := by
  have he (σ τ : Equiv.Perm (Fin 3)) :
      ⟪occupiedVector x H d hs g hp hc n a v σ, occupiedVector x H d hs g hp hc n b w τ⟫_ℂ =
        if a = b ∧ v = w ∧ (a.1 = true → σ = τ) then 1 else 0 := by
    rw [occupiedVector, occupiedVector, partnerOccupationVector_inner]
    simp only [encodedWord_eq]
  by_cases h : a = b ∧ v = w
  · obtain ⟨rfl,rfl⟩ := h
    rw [ite_eq_left ⟨rfl,rfl⟩]
    by_cases ha : a.1 = true
    · have he' (σ τ : Equiv.Perm (Fin 3)) :
          ⟪occupiedVector x H d hs g hp hc n a v σ, occupiedVector x H d hs g hp hc n a v τ⟫_ℂ =
            if σ = τ then 1 else 0 := by simpa only [ha, true_implies, true_and] using he σ τ
      simp only [partnerSignedVector, ite_eq_left ha, sum_inner, inner_smul_left, inner_sum, inner_smul_right, he']
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hnorm (σ : Equiv.Perm (Fin 3)) :
          partnerSignWeight σ * conj (partnerSignWeight σ) = (1 : ℂ) / 6 := by
        rw [mul_comm, Complex.conj_mul']
        rw [← Complex.ofReal_pow, partnerSignWeight_norm_sq σ]
        norm_num
      norm_num [hnorm, Fintype.card_perm]
    · simp only [partnerSignedVector, ite_eq_right ha]
      exact (he 1 1).trans (ite_eq_left ⟨rfl,rfl,fun _ => rfl⟩)
  · have hzero (σ τ : Equiv.Perm (Fin 3)) :
        ⟪occupiedVector x H d hs g hp hc n a v σ, occupiedVector x H d hs g hp hc n b w τ⟫_ℂ = 0 :=
      (he σ τ).trans (ite_eq_right fun h' => h ⟨h'.1,h'.2.1⟩)
    rw [ite_eq_right h]
    by_cases ha : a.1 = true <;> by_cases hb : b.1 = true <;>
      simp [partnerSignedVector, ha, hb, hzero]

theorem partnerSignedVector_separate {n m : ℤ} (h : n ≠ m)
    (a b : PartnerFrame.Signs) (v w : AngularWord g hp hc) :
    ⟪partnerSignedVector x H d hs g hp hc n a v,partnerSignedVector x H d hs g hp hc m b w⟫_ℂ = 0 := by
  have hzero (σ τ : Equiv.Perm (Fin 3)) :
      ⟪occupiedVector x H d hs g hp hc n a v σ, occupiedVector x H d hs g hp hc m b w τ⟫_ℂ = 0 :=
    partnerOccupationVector_separate x H d hs h _ _ (encodedWord_nonzero g hp hc a v σ)
  by_cases ha : a.1 = true <;> by_cases hb : b.1 = true <;>
    simp [partnerSignedVector, ha, hb, hzero]


open private wave_sum_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private def PacketSupport {n : ℕ} (k : Shell n) (a : Spins n) : Prop :=
  (∀ j, a j = sc ∧ ∃ b ∈ partnerPortLines g hp hc, frequency c (k j) ∈ portBand d b) ∧
    ∃ j, frequency c (k j) ∈ portBand d (L).topLine

private theorem occupiedVector_support (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (occupiedVector x H d hs g hp hc n a v σ) k b ≠ 0 →
      PacketSupport (c := c) d g hp hc k b := by
  have h := partnerOccupationVector_support x H d hs n (encodedWord g hp hc a v σ)
    (fun i hi => partnerEncodedWord_scalar g hp hc a v.property σ i hi) m
  filter_upwards [h] with k hk b hb
  obtain ⟨hlegs, hused⟩ := hk b hb
  constructor
  · intro j
    obtain ⟨hj,i,hi,hband⟩ := hlegs j
    have hline : i.2 ∈ (L).lineList a := by
      rw [← List.mem_toFinset, ← partnerEncodedWord_frequency_support g hp hc a v.property σ]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact ⟨hj, i.2, partnerPortLayout_line_mem g hp hc a hline, hband⟩
  · exact hused (monopole,(L).topLine) (Finsupp.mem_support_iff.mpr (by
      change (L).encode a v.val σ (monopole,(L).topLine) ≠ 0
      rw [partnerEncodedWord_top g hp hc a v.property σ]
      exact one_ne_zero))

/-- The physical sign superposition retains all port support bounds
and has a particle in the top port in every nonzero component. -/
theorem partnerSignedVector_support (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerSignedVector x H d hs g hp hc n a v) k b ≠ 0 →
      PacketSupport (c := c) d g hp hc k b := by
  by_cases ha : a.1 = true
  · rw [partnerSignedVector, ite_eq_left ha]
    exact wave_sum_support (visitSectors x) Finset.univ _ partnerSignWeight _
      fun σ _ => occupiedVector_support x H d hs g hp hc n a v σ m
  · rw [partnerSignedVector, ite_eq_right ha]
    exact occupiedVector_support x H d hs g hp hc n a v 1 m

end QG.Scalar.Microscopic
