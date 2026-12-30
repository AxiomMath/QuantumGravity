import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveProfile
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeLimit
import QG.Scalar.BlackHoles.Records.Memory.Conditional

/-! The finite-factor comparison for the original normalized marked dyad. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open ReferenceCompression

namespace MarkedRead

variable {F A K W O R L E L' : Hilbert}

/-- Inserting a unit vector on the remainder leg gives the normal slice. -/
def remainderSlice (M : Split A K W) (z : K.E) (hz : ‖z‖ = 1) : Iso A W where
  toLinearMap := (pairWith M z).toLinearMap
  norm_map' x := by
    change ‖M.pair x z‖ = ‖x‖
    rw [pairNorm, hz, mul_one]

/-- A bounded marked channel commuting with all remainder tests factors
through the retained leg as a normal channel. -/
theorem factor_of_remaining_commutation (M : Split A K W) (z : K.E) (hz : ‖z‖ = 1)
    (D : Channel W O) (hD : ∀ T B, Commute (D.pull T) (M.right.pull B)) :
    ∃ Q : Channel A O, ∀ T, M.left.pull (Q.pull T) = D.pull T :=
  ⟨process D (remainderSlice M z hz), fun T =>
    left_of_commute M z hz (D.pull T) (hD T)⟩

/-- Dagger multiplication by the field dyad leaves the full reference test. -/
private theorem sandwich_product (X : Split F R L) (P C : Op F) (B : Op R) :
    (X.left.pull P).adjoint * (X.left.pull C * X.right.pull B) * X.left.pull P =
      X.left.pull (P.adjoint * C * P) * X.right.pull B := by
  rw [← pullAdjoint X.left.toOperation]
  apply ContinuousLinearMap.ext_on X.full
  rintro _ ⟨v, z, rfl⟩
  simp only [mul_apply_eq_comp, X.first, X.second]

open private dyadRead_eq_read from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag

/-- Equality of the field pullbacks sandwiched by the actual dyad suffices
for equality of all extracted reads on the original normalized joint dyad.
The incoming reference stays idle in both deployments. -/
theorem reduced_of_dyad_pullback_eq [FiniteDimensional ℂ R.E]
    (X : Split F R L) (Y : Split O R E) (D D' : Channel F O) (Λ Λ' : Channel L E)
    (hΛ : ProductAction X Y D.pull (identityOp R) Λ.pull)
    (hΛ' : ProductAction X Y D'.pull (identityOp R) Λ'.pull)
    (P : Op F) (p : ℝ) (hp : 0 < p) (ω ω' : State L)
    (hω : ∀ T, dyadRead ω (X.left.pull P) T = (p : ℂ) * ω'.read T)
    (hP : ∀ T, P.adjoint * D.pull T * P = P.adjoint * D'.pull T * P)
    (τ : State E) (hτ : Reduced Λ.pull ω' τ) :
    Reduced Λ'.pull ω' τ := by
  have htest (C : Op O) (B : Op R) :
      ω'.read (Λ.pull (Y.left.pull C * Y.right.pull B)) =
        ω'.read (Λ'.pull (Y.left.pull C * Y.right.pull B)) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
    rw [← hω, ← hω, dyadRead_eq_read, dyadRead_eq_read,
      hΛ.2.2.2, hΛ'.2.2.2, identityOp, id_eq,
      sandwich_product, sandwich_product, hP]
  intro T
  rw [hτ, finite_test_expansion Y (stdOrthonormalBasis ℂ R.E) T]
  change readFunctional ω' (Λ.pull _) = readFunctional ω' (Λ'.pull _)
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => htest _ _

/-- For a physical enlargement followed by a marked comparison that
commutes with the remaining sites, the original extracted state on the
positive dyad is the read of a channel on the retained joint state.
The compressed-field premise is tested before normalization. -/
theorem original_dyad_factors_of_remaining_commutation [FiniteDimensional ℂ R.E]
    (X : Split F R L) (M : Split A K W) (J : Split A R L') (Y : Split O R E)
    (V : Iso F W) (z : K.E) (hz : ‖z‖ = 1)
    (D₀ : Channel W O) (hcomm : ∀ T B, Commute (D₀.pull T) (M.right.pull B))
    (D : Channel F O) (Λ : Channel L E) (hΛ : ProductAction X Y D.pull (identityOp R) Λ.pull)
    (P : Op F) (p : ℝ) (hp : 0 < p) (ω ω' : State L)
    (hω : ∀ T, dyadRead ω (X.left.pull P) T = (p : ℂ) * ω'.read T)
    (hP : ∀ T, P.adjoint * D.pull T * P =
      P.adjoint * (process D₀ V).pull T * P)
    (τ : State E) (hτ : Reduced Λ.pull ω' τ) :
    ∃ Q : Channel A O,
      Reduced (extract J Y Q).pull (pushed (extract X J (process M.left V)) ω') τ := by
  obtain ⟨Q, hQ⟩ := factor_of_remaining_commutation M z hz D₀ hcomm
  let G := process M.left V
  let D' := postChannel G Q
  let Λ' := extract X Y D'
  have hD (T : Op O) : D'.pull T = (process D₀ V).pull T := by
    rw [postChannel_pull]
    change sandwich V.toContinuousLinearMap (M.left.pull (Q.pull T)) =
      sandwich V.toContinuousLinearMap (D₀.pull T)
    rw [hQ]
  have hred := reduced_of_dyad_pullback_eq X Y D D' Λ Λ' hΛ (extract_action X Y D')
    P p hp ω ω' hω (fun T => by rw [hD]; exact hP T) τ hτ
  refine ⟨Q, fun T => ?_⟩
  rw [hred, pushed_reduced]
  congr 1
  let Γ := extract X J G
  let Δ := extract J Y Q
  change Λ'.pull T = Γ.pull (Δ.pull T)
  refine finite_test_ext Y Λ'.pull (Γ.pull.comp Δ.pull) ?_ T
  intro C B
  rw [ContinuousLinearMap.comp_apply, (extract_action X Y D').2.2.2,
    (extract_action J Y Q).2.2.2, (extract_action X J G).2.2.2, postChannel_pull]
  rfl

open RelativeVariational
open private readOutput from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFlagEntropy
open private entropy_same_read from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteRelative

/-- Data processing for the canonical relative entropy from a finite source.
The constant sequence is the special case of the returned-read comparison
in which both source states already have a common finite carrier. -/
theorem relative_le_finite_source {S T : Hilbert} [FiniteDimensional ℂ S.E]
    (D : Channel S T) (ρ σ : State S) (ρ' σ' : State T)
    (hρ : Reduced D.pull ρ ρ') (hσ : Reduced D.pull σ σ') :
    relative ρ' σ' ≤ relative ρ σ := by
  have h := relative_le_liminf_of_returned_reads (atTop : Filter ℕ) (fun _ => S) ρ' σ'
    (fun _ => ρ) (fun _ => σ) (fun _ => D.toOperation)
    (fun T => by rw [hρ T]; exact tendsto_const_nhds)
    (fun T => by rw [hσ T]; exact tendsto_const_nhds)
  simpa using h

private theorem reduced_left_of_product (J : Split A R L) (Y : Split O R E)
    (Q : Channel A O) (Λ : Channel L E) (hΛ : ProductAction J Y Q.pull (identityOp R) Λ.pull)
    {η : State L} {τ : State E} (hτ : Reduced Λ.pull η τ)
    {a : State A} (ha : Reduced J.left.pull η a) :
    Reduced Y.left.pull τ (pushed Q a) := by
  intro T
  have h := hΛ.2.2.2 T 1
  simp only [Y.right.total, J.right.total, identityOp, id_eq, mul_one] at h
  rw [pushed_reduced, ha, hτ, h]

private theorem reduced_right_of_product (J : Split A R L) (Y : Split O R E)
    (Q : Channel A O) (Λ : Channel L E) (hΛ : ProductAction J Y Q.pull (identityOp R) Λ.pull)
    {η : State L} {τ : State E} (hτ : Reduced Λ.pull η τ)
    {r : State R} (hr : Reduced J.right.pull η r) :
    Reduced Y.right.pull τ r := by
  intro T
  have h := hΛ.2.2.2 1 T
  simp only [Y.left.total, J.left.total, Q.total, identityOp, id_eq, one_mul] at h
  rw [hr, hτ, h]

/-- The original extracted information is bounded by the finite source
information when the extraction acts on the field leg only. -/
theorem information_le_finite_source
    [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ O.E] [FiniteDimensional ℂ R.E]
    (J : Split A R L) (Y : Split O R E) (Q : Channel A O) (Λ : Channel L E)
    (hΛ : ProductAction J Y Q.pull (identityOp R) Λ.pull)
    (η : State L) (τ : State E) (hτ : Reduced Λ.pull η τ)
    {I₀ I : ℝ≥0∞} (hI₀ : Comm.quantumInfo J η I₀) (hI : Comm.quantumInfo Y τ I) :
    I ≤ I₀ := by
  let := finiteDimensional_split J
  let := finiteDimensional_split Y
  obtain ⟨a, r, σ, ha, hr, hσ, hrel⟩ := hI₀
  let ν := pushed Λ σ
  have hν : productState Y (pushed Q a) r ν := by
    intro T B
    rw [pushed_reduced, hΛ.2.2.2, identityOp, id_eq, hσ, pushed_reduced]
  have hi : Comm.quantumInfo Y τ (relative τ ν) :=
    ⟨pushed Q a, r, ν, reduced_left_of_product J Y Q Λ hΛ hτ ha,
      reduced_right_of_product J Y Q Λ hΛ hτ hr, hν, rfl⟩
  have he := (quantumInfo_iff_splitEntropyInformation Y τ I).mp hI
  have he' := (quantumInfo_iff_splitEntropyInformation Y τ (relative τ ν)).mp hi
  rw [he.trans he'.symm, ← hrel]
  exact relative_le_finite_source Λ η σ τ ν hτ (pushed_reduced Λ σ)

private theorem splitEntropyInformation_eq
    [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ R.E] [FiniteDimensional ℂ L.E]
    (J : Split A R L) (η : State L) (a : State A) (r : State R)
    (ha : Reduced J.left.pull η a) (hr : Reduced J.right.pull η r) :
    splitEntropyInformation J η = entropy a + entropy r - entropy η := by
  have hA : SameState a (readOutput J.left η) :=
    fun B => (ha B).trans ((channelState J.left η).choose_spec B)
  have hR : SameState r (readOutput J.right η) :=
    fun B => (hr B).trans ((channelState J.right η).choose_spec B)
  rw [splitEntropyInformation, ← entropy_same_read hA, ← entropy_same_read hR]

/-- A finite retained factor controls information by twice its entropy,
independently of the finite reference dimension. -/
theorem information_le_twice_finite_marginal
    [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ R.E]
    (J : Split A R L) (η : State L) (a : State A) (ha : Reduced J.left.pull η a) :
    splitEntropyInformation J η ≤ 2 * entropy a := by
  let := finiteDimensional_split J
  let r := pushed J.right η
  have hr := pushed_reduced J.right η
  rw [splitEntropyInformation_eq J η a r ha hr]
  have h := entropy_triangle (swapLegs J) hr ha
  linarith only [(abs_le.mp h).1]

/-- The high-marginal information comparison uses the high oscillator
dimension only. A common reference marginal is inherited before the read. -/
theorem information_le_of_high_predual
    [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ R.E]
    (J : Split A R L) (η θ : State L) (r : State R)
    (hηr : Reduced J.right.pull η r) (hθr : Reduced J.right.pull θ r)
    {t : ℝ} (ht : 0 < t) (ht' : 2*t ≤ 1) (hε : predual η θ ≤ 2*t) :
    splitEntropyInformation J η ≤ splitEntropyInformation J θ +
      (2*t) * (2 + Real.log (Module.finrank ℂ A.E) - Real.log (2*t)) +
      conditionalModulus (Module.finrank ℂ A.E) t := by
  let := finiteDimensional_split J
  let a := pushed J.left η
  let b := pushed J.left θ
  have ha := pushed_reduced J.left η
  have hb := pushed_reduced J.left θ
  have hhigh := entropy_continuity (finiteEntropy a) (finiteEntropy b)
    ((predual_reduced J.left ha hb).trans hε) ht'
  have hcond := conditional_continuity (swapLegs J) hηr hθr ht hε
  rw [splitEntropyInformation_eq J η a r ha hηr, splitEntropyInformation_eq J θ b r hb hθr]
  linarith only [(abs_le.mp hhigh).2, (abs_le.mp hcond).1]

/-- Adding the low output leg costs at most twice its own entropy. The
high/reference split is the actual reassociation of the same marked read. -/
theorem information_le_high_add_twice_low {Low Combined AR : Hilbert}
    [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ Low.E] [FiniteDimensional ℂ R.E]
    (F : Split A Low Combined) (J : Split Combined R L) (H : Split A R AR)
    (η : State L) :
    ∃ (N : Split Low AR L) (b : State Low) (ζ : State AR),
      Reduced N.right.pull η ζ ∧
      (∀ B, b.read B = η.read (J.left.pull (F.right.pull B))) ∧
      (∀ B, ζ.read (H.right.pull B) = η.read (J.right.pull B)) ∧
      splitEntropyInformation J η ≤ splitEntropyInformation H ζ + 2 * entropy b := by
  let := finiteDimensional_split F
  let := finiteDimensional_split J
  let := finiteDimensional_split H
  obtain ⟨N, _, hNlow, hNhigh, hNr⟩ := reassociateSplit_exists (swapLegs F) J H
  let b := pushed N.left η
  let ζ := pushed N.right η
  let a := pushed H.left ζ
  let r := pushed J.right η
  let u := pushed J.left η
  have hb : Reduced F.right.pull u b := fun B => by
    rw [pushed_reduced, pushed_reduced, hNlow]; rfl
  have ha : Reduced F.left.pull u a := fun B => by
    rw [pushed_reduced, pushed_reduced, pushed_reduced, hNhigh]; rfl
  have hr : Reduced H.right.pull ζ r := fun B => by
    rw [pushed_reduced, pushed_reduced, hNr]
  refine ⟨N, b, ζ, pushed_reduced _ _, fun B => (pushed_reduced _ _ B).trans (congrArg η.read (hNlow B)),
    fun B => (pushed_reduced _ _ (H.right.pull B)).trans (congrArg η.read (hNr B)), ?_⟩
  rw [splitEntropyInformation_eq J η u r (pushed_reduced _ _) (pushed_reduced _ _),
    splitEntropyInformation_eq H ζ a r (pushed_reduced _ _) hr]
  have hsub := entropy_subadditive F ha hb (finiteEntropy a) (finiteEntropy b) (finiteEntropy u)
  have htri := entropy_triangle (swapLegs N) (pushed_reduced N.right η) (pushed_reduced N.left η)
  linarith only [hsub, (abs_le.mp htri).1]

end MarkedRead
end QG.Scalar.Laboratory
