import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport

/-! An identical positive spectral form for all vectors realizing one
ordinary commutant state. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
open private relativePairGraph_add relativePairGraph_smul
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeGraph
open private generated_mem_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport

variable {K : Hilbert} {hbar : ℝ}
set_option maxHeartbeats 1000000

/-- An exact relative read at a fixed first coordinate has a replacement
with the same Hilbert norm. -/
theorem relativePairGraph_exists_of_equal_state {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {o v w x a : K.E}
    (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ)
    (ha : (x,a) ∈ relativePairGraph M o v) :
    ∃ b, (x,b) ∈ relativePairGraph M o w ∧ ‖b‖ = ‖a‖ := by
  obtain ⟨U,_,hU⟩ := relativePairGraph_isometric_transport hM o v w h
  let a' : relativeReadSpace M v := ⟨a,relativePairGraph_snd_mem ha⟩
  exact ⟨U a', (hU x a').mp ha, U.norm_map a'⟩

/-- Equality of the full first-coordinate domains of the closed graphs. -/
theorem relativePairGraph_domain_eq_of_equal_state {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {o v w : K.E}
    (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) :
    Prod.fst '' relativePairGraph M o v = Prod.fst '' relativePairGraph M o w := by
  have go (v w : K.E) (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) :
      Prod.fst '' relativePairGraph M o v ⊆ Prod.fst '' relativePairGraph M o w := by
    rintro _ ⟨⟨x,a⟩,ha,rfl⟩
    obtain ⟨b,hb,_⟩ := relativePairGraph_exists_of_equal_state hM h ha
    exact ⟨(x,b),hb,rfl⟩
  exact le_antisymm (go v w h) (go w v (fun T hT => (h T hT).symm))

/-- Under opposite cyclicity, all corresponding closed reads have
identical complex Gram pairings. -/
theorem relativePairGraph_pairing_eq_of_equal_state {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {o v w x y a b a' b' : K.E}
    (hCyclic : Dense (Submodule.span ℂ ((fun T : Op K => T o) '' M) : Set K.E))
    (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ)
    (ha : (x,a) ∈ relativePairGraph M o v) (hb : (y,b) ∈ relativePairGraph M o v)
    (ha' : (x,a') ∈ relativePairGraph M o w) (hb' : (y,b') ∈ relativePairGraph M o w) :
    ⟪a,b⟫_ℂ = ⟪a',b'⟫_ℂ := by
  obtain ⟨U,_,hU⟩ := relativePairGraph_isometric_transport hM o v w h
  let p : relativeReadSpace M v := ⟨a,relativePairGraph_snd_mem ha⟩
  let q : relativeReadSpace M v := ⟨b,relativePairGraph_snd_mem hb⟩
  have hp := relativePairGraph_unique hCyclic ha' ((hU x p).mp ha)
  have hq := relativePairGraph_unique hCyclic hb' ((hU y q).mp hb)
  rw [hp,hq]
  exact (U.inner_map_map p q).symm

private theorem relativeRoot_pairing (A : Spectrum K)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) {M : Algebra K} {o v : K.E}
    (hNorm : ∀ x a r, (x,a) ∈ relativePairGraph M o v → Graph A.root x r →
      ‖r‖ ^ 2 = ‖a‖ ^ 2)
    {x y a b r s : K.E}
    (ha : (x,a) ∈ relativePairGraph M o v) (hb : (y,b) ∈ relativePairGraph M o v)
    (hr : Graph A.root x r) (hs : Graph A.root y s) :
    ⟪r,s⟫_ℂ = ⟪b,a⟫_ℂ := by
  have hDiag (z : ℂ) :
      ⟪r + z • s,r + z • s⟫_ℂ = ⟪J a + z • J b,J a + z • J b⟫_ℂ := by
    have hG : (x + z • y,a + conj z • b) ∈ relativePairGraph M o v :=
      relativePairGraph_add ha (relativePairGraph_smul z hb)
    have hR : Graph A.root (x + z • y) (r + z • s) := by
      apply graphMem.mpr
      exact A.root.graph.add_mem (graphMem.mp hr) (A.root.graph.smul_mem z (graphMem.mp hs))
    have hn := hNorm _ _ _ hG hR
    have he : J (a + conj z • b) = J a + z • J b := by
      rw [map_add, map_smulₛₗ, Complex.conj_conj]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← he, J.norm_map]
    exact_mod_cast hn
  have hp : ⟪r,s⟫_ℂ = ⟪J a,J b⟫_ℂ := by
    have h₁ := hDiag 1
    have h₂ := hDiag (-1)
    have h₃ := hDiag Complex.I
    have h₄ := hDiag (-Complex.I)
    simp only [one_smul, ← sub_eq_add_neg, neg_smul] at h₁ h₂ h₄
    rw [polarPair r s r s, polarPair (J a) (J b) (J a) (J b), h₁,h₂,h₃,h₄]
  rw [hp, anti_inner, inner_conj_symm]

/-- A spectrum realizing the original closed adjoint-read form has the
same domain, quadratic form and polarization for the replacement vector. -/
theorem relativePairGraph_transport_positive_form {M : Algebra K} (hM : ∀ T ∈ M, T.adjoint ∈ M)
    {o v w : K.E} (A : Spectrum K) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hEq : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ)
    (hDom : ∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o v)
    (hNorm : ∀ x a r, (x,a) ∈ relativePairGraph M o v → Graph A.root x r →
      ‖r‖ ^ 2 = ‖a‖ ^ 2) :
    (∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o w) ∧
    (∀ x a r, (x,a) ∈ relativePairGraph M o w → Graph A.root x r →
      ‖r‖ ^ 2 = ‖a‖ ^ 2) ∧
    ∀ x a y b, (x,a) ∈ relativePairGraph M o w → (y,b) ∈ relativePairGraph M o w →
      ∀ z, A.form x y z ↔ ⟪b,a⟫_ℂ = z := by
  have hDom' (x : K.E) : x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o w := by
    rw [hDom]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := relativePairGraph_exists_of_equal_state hM hEq ha
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha,_⟩ := relativePairGraph_exists_of_equal_state hM
        (fun T hT => (hEq T hT).symm) hb
      exact ⟨a,ha⟩
  have hNorm' (x a r : K.E) (ha : (x,a) ∈ relativePairGraph M o w)
      (hr : Graph A.root x r) : ‖r‖ ^ 2 = ‖a‖ ^ 2 := by
    obtain ⟨b,hb,hn⟩ := relativePairGraph_exists_of_equal_state hM
      (fun T hT => (hEq T hT).symm) ha
    rw [hNorm x b r hb hr, hn]
  refine ⟨hDom',hNorm',fun x a y b ha hb z => ⟨?_,?_⟩⟩
  · rintro ⟨r,s,hr,hs,hz⟩
    exact (relativeRoot_pairing A J hNorm' ha hb hr hs).symm.trans hz
  · intro hz
    obtain ⟨r,hr⟩ := graphExists.mp ((hDom' x).mpr ⟨a,ha⟩)
    obtain ⟨s,hs⟩ := graphExists.mp ((hDom' y).mpr ⟨b,hb⟩)
    exact ⟨r,s,hr,hs,(relativeRoot_pairing A J hNorm' ha hb hr hs).trans hz⟩

/-- A single positive relative spectrum realizes the closed domain, the
half-power quadratic form and the full polarized form for every vector
with the same ordinary commutant state as the comparison vector. -/
theorem screenRelativeGraph_shared_positive_spectrum (F : Fock K hbar)
    (S : StandardSubspace dialScreen) (v : K.E)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    ∃ A : Spectrum K, A.nonnegative ∧
      ∀ w : K.E, (∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) →
        (∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M F.o w) ∧
        (∀ x a r, (x,a) ∈ relativePairGraph M F.o w → Graph A.root x r →
          ‖r‖ ^ 2 = ‖a‖ ^ 2) ∧
        ∀ x a y b, (x,a) ∈ relativePairGraph M F.o w → (y,b) ∈ relativePairGraph M F.o w →
          ∀ z, A.form x y z ↔ ⟪b,a⟫_ℂ = z := by
  intro M
  obtain ⟨A,hA,hDom,hNorm⟩ := screenRelativeGraph_positive_spectrum F S v J
  have hM : ∀ T ∈ M, T.adjoint ∈ M := fun _ hT => generated_mem_adjoint hT
  exact ⟨A,hA,fun _ hEq => relativePairGraph_transport_positive_form hM A J hEq hDom hNorm⟩

end QG.Scalar.Laboratory.Enlargement
