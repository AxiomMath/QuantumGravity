import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPolygonCoordinates
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

/-! Realize smooth six- and seven-scalar partner profiles in the original Fock
carrier, preserving the Cartesian Gram and both finite sign conventions. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace ComplexConjugate Topology ContDiff

namespace QG.Scalar.Microscopic.StoredPartnerColumns

open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private partnerShellNeg from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {e m τ C : ℝ}

def count (odd : Bool) : ℕ := if odd then 7 else 6

theorem count_cases (odd : Bool) : count odd = 6 ∨ count odd = 7 := by cases odd <;> simp [count]

/-- The exact Cartesian coefficient and its canonical support. The angular
field can be verified from a half-density using StoredPolygonCoordinates.angular. -/
structure Profile (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ) (odd : Bool) where
  fn : Shell (count odd) → ℂ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  perm : ∀ (π : Equiv.Perm (Fin (count odd))) k, fn (k ∘ π) = fn k
  angular : BodyPlacement.PolygonAngular (c := c) s fn
  support : ∀ k, fn k ≠ 0 →
    (∀ j, frequency c (k j) ∈ BodyPlacement.partnerBand s C) ∧
    |Body.energy c k-e| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)
  unit : (∫ k, ‖fn k‖ ^ 2) = 1

variable {odd : Bool}

private theorem pair_integrand {z : ℂ} : star z * z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Install the complete canonical Partner, keeping the literal sector representative. -/
theorem Profile.exists_column (G : Profile c s e m τ C odd) (x : Realized c) :
    ∃ v : x.H.E, BodyPlacement.Partner x s e m τ C v ∧
      x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn ∧
      ∀ n, n ≠ count odd → x.F.wave n v =ᵐ[volume] 0 := by
  have hLp := G.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) G.compact (p := 2)
  obtain ⟨v, hv, hzero⟩ := vacancyFock_singleSector x.F (vacancyScalarSector_valid hLp G.perm)
  have hnorm : ‖v‖ = 1 := by
    have hinner := vacancyFock_pairing x.F hv hv hzero
    rw [vacancyScalarSector_pairing] at hinner
    simp_rw [pair_integrand] at hinner
    have hs' : (∫ k, (‖G.fn k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact (integral_ofReal (f := fun k => ‖G.fn k‖ ^ 2)).trans (show ((∫ k, ‖G.fn k‖ ^ 2 : ℝ) : ℂ) = 1 by simp [G.unit])
    rw [hs'] at hinner
    have hs : ‖v‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, RCLike.one_re]
    nlinarith [norm_nonneg v]
  have hscalar (n : ℕ) : ContDiff ℝ n G.fn := G.smooth.of_le (by simp)
  refine ⟨v, ⟨hnorm, ?_, ?_, ?_⟩, hv, hzero⟩
  · intro n σ
    by_cases hn : n = count odd
    · subst n
      by_cases hσ : σ = vacancyScalarSpin (count odd)
      · exact ⟨G.fn, hscalar, hv.mono fun k hk => by simp [hk, vacancyScalarSector, hσ]⟩
      · exact ⟨0, fun _ => contDiff_const, hv.mono fun k hk => by simp [hk, vacancyScalarSector, hσ]⟩
    · exact ⟨0, fun _ => contDiff_const, (hzero n hn).mono fun _ hk => congrFun hk σ⟩
  · intro n _
    by_cases hn : n = count odd
    · subst n
      exact ⟨G.fn, hscalar, G.angular, hv.mono fun k hk => by
        change x.F.wave (count odd) v k (vacancyScalarSpin _) = G.fn k
        simp [hk, vacancyScalarSector]⟩
    · exact ⟨0, fun _ => contDiff_const, (fun _ _ _ _ _ _ _ =>
        ⟨0, Submodule.zero_mem _, fun _ _ => by simp⟩),
        (hzero n hn).mono fun _ hk => congrFun hk _⟩
  · intro n
    by_cases hn : n = count odd
    · subst n
      filter_upwards [hv] with k hk σ hne
      rw [hk, vacancyScalarSector] at hne
      split at hne
      next h =>
        have hs := G.support k hne
        exact ⟨count_cases odd, fun j => ⟨congrFun h j, hs.1 j⟩, hs.2⟩
      next => exact (hne rfl).elim
    · filter_upwards [hzero n hn] with k hk σ hne
      exact (hne (congrFun hk σ)).elim

/-- Sign and conjugation data for an installed scalar profile. -/
def SpatialParity (x : Realized c) (ε : ℂ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v (-k) σ = ε * x.F.wave n v k σ

theorem scalar_sign {G : Profile c s e m τ C odd} {v : x.H.E}
    (hv : x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn)
    (hzero : ∀ n, n ≠ count odd → x.F.wave n v =ᵐ[volume] 0) :
    x.θ.boundary.symmetry.sign v = (if odd then (-1 : ℂ) else 1) • v := by
  rw [vacancyFock_sign_singleScalar x.F x.θ.boundary.symmetry hv hzero]
  cases odd <;> norm_num [count]

theorem spatial_parity {G : Profile c s e m τ C odd} {v : x.H.E} {ε : ℂ}
    (hv : x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn)
    (hzero : ∀ n, n ≠ count odd → x.F.wave n v =ᵐ[volume] 0)
    (hp : ∀ k, G.fn (-k) = ε * G.fn k) : SpatialParity x ε v := by
  intro n
  by_cases hn : n = count odd
  · subst n
    filter_upwards [hv, (partnerShellNeg (count odd)).quasiMeasurePreserving.ae hv] with k hk hneg σ
    change x.F.wave (count odd) v (-k) = vacancyScalarSector G.fn (-k) at hneg
    rw [hk, hneg]
    by_cases hσ : σ = vacancyScalarSpin (count odd)
    · simpa only [vacancyScalarSector, ite_eq_left hσ] using hp k
    · simp [vacancyScalarSector, hσ]
  · filter_upwards [hzero n hn, (partnerShellNeg n).quasiMeasurePreserving.ae (hzero n hn)]
      with k hk hneg σ
    change x.F.wave n v (-k) = 0 at hneg
    simp [hk, hneg]

theorem same_sector_inner {G G' : Profile c s e m τ C odd} {v w : x.H.E}
    (hv : x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn)
    (hw : x.F.wave (count odd) w =ᵐ[volume] vacancyScalarSector G'.fn)
    (hzero : ∀ n, n ≠ count odd → x.F.wave n w =ᵐ[volume] 0) :
    ⟪v,w⟫_ℂ = ∫ k, conj (G.fn k) * G'.fn k := by
  rw [vacancyFock_pairing x.F hv hw hzero, vacancyScalarSector_pairing]
  rfl

theorem distinct_sector_inner {a b : ℕ} (hne : a ≠ b) {v w : x.H.E}
    (hv : ∀ n, n ≠ a → x.F.wave n v =ᵐ[volume] 0)
    (hw : ∀ n, n ≠ b → x.F.wave n w =ᵐ[volume] 0) :
    ⟪v,w⟫_ℂ = 0 := by
  rw [vacancyFock_pairing x.F (hv b hne.symm) EventuallyEq.rfl hw]
  simp [sectorInner]

/-- A finite stored bank at a single level, with arbitrary supplied profiles.
Both sectors share the same physical price and band. -/
structure Family (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ) (ι : Bool → Type*) where
  profile : ∀ odd, ι odd → Profile c s e m τ C odd
  gram : ∀ odd (i j : ι odd),
    (∫ k, conj ((profile odd i).fn k) * (profile odd j).fn k) = if i = j then 1 else 0

theorem Family.install {ι : Bool → Type*} (T : Family c s e m τ C ι) (x : Realized c) :
    ∃ v : (Σ odd, ι odd) → x.H.E, (∀ i, BodyPlacement.Partner x s e m τ C (v i)) ∧
      (∀ i j, ⟪v i,v j⟫_ℂ = if i = j then 1 else 0) ∧
      ∀ i, x.F.wave (count i.1) (v i) =ᵐ[volume] vacancyScalarSector (T.profile i.1 i.2).fn ∧
        ∀ n, n ≠ count i.1 → x.F.wave n (v i) =ᵐ[volume] 0 := by
  choose v hp hv hz using fun i : (Σ odd, ι odd) => (T.profile i.1 i.2).exists_column x
  refine ⟨v, hp, ?_, fun i => ⟨hv i, hz i⟩⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    rw [same_sector_inner (hv ⟨a, i⟩) (hv ⟨a, j⟩) (hz ⟨a, j⟩), T.gram]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · have hne : count a ≠ count b := by
      intro he
      apply h
      cases a <;> cases b <;> simp_all [count]
    rw [distinct_sector_inner hne (hz ⟨a, i⟩) (hz ⟨b, j⟩),
      ite_eq_right (fun he => h (congrArg Sigma.fst he))]

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- Select a supplied member of each physical finite bank on the original
opening. Angular and finite-sign indexing can be retained by the caller. -/
def stored {b : Radius} (p : Body.Calibration b) (P : QG.Canonical.BH.IdleLaw.Opening B s)
    {ι : PhysicalFillingOpening.HighLevel s → Bool → Type*}
    (T : ∀ i, Family c s P.d.partner (IdleLaw.mass s i.1) τ C (ι i))
    (select : ∀ i, Fin (dimension P.d i.1) → (Σ odd, ι i odd)) :
    PhysicalLargeBodyOpening.Stored P p τ C where
  column i j := ((T i).install x).choose (select i j)
  physical i j := ((T i).install x).choose_spec.1 (select i j)

end QG.Scalar.Microscopic.StoredPartnerColumns
