import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! From the smooth angular flux to the marked von Neumann algebras. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal
open QG.ScalarModel QG.Boson QG.Canonical.Null
open QG.ScalarModel.Null (Harmonics Species Profile completed halfSq halfNorm faceSigma energyDomain Disk
  supportedPotential)

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

private def patchTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem patchTolerance_pos (n : ℕ) : 0 < patchTolerance n := by
  unfold patchTolerance
  positivity

private theorem halfNorm_le_of_halfSq {F : Profile} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : halfSq F ≤ ENNReal.ofReal (δ^2)) : halfNorm F ≤ δ := by
  unfold halfNorm
  rw [Real.sqrt_le_iff]
  exact ⟨hδ, (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg δ))⟩

/-- Half-norm convergence on completed differences yields convergence of the
physical inverse amplitudes in the common Lebesgue L² space. -/
theorem inverseAmp_tendsto_of_completed_differences (V : Inverse H D positive C)
    {F : Profile} {U : ℕ → Profile} (hF : completed D.B F) (hU : ∀ n, completed D.B (U n))
    (hSub : ∀ n, completed D.B (U n - F))
    (hSmall : ∀ n, halfSq (U n - F) ≤ ENNReal.ofReal ((1/((n : ℝ)+1))^2)) :
    Tendsto (fun n => ampLp (V.f (U n))) atTop (𝓝 (ampLp (V.f F))) := by
  have hUF := fun n => (V.norm _ (hU n)).1
  have hFF := (V.norm _ hF).1
  apply (ampLp_tendsto hUF hFF).mpr
  apply squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_)
    (by simpa only [patchTolerance, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)
  have he : V.f (U n - F) =ᵐ[volume] V.f (U n) - V.f F := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using V.realLinear F (U n) hF (hU n) (-1)
  have ha := V.norm _ (hSub n)
  have hn : normAmp (V.f (U n) - V.f F) = normAmp (V.f (U n - F)) := by
    rw [← ampLp_norm (amplitude_sub (hUF n) hFF), ← ampLp_norm ha.1,
      ampLp_congr ha.1 (amplitude_sub (hUF n) hFF) he]
  change normAmp (V.f (U n) - V.f F) ≤ C * patchTolerance n
  rw [hn]
  exact ha.2.2.trans
    (mul_le_mul_of_nonneg_left (halfNorm_le_of_halfSq (patchTolerance_pos n).le (hSmall n))
      (zero_le_one.trans V.strict.1))

/-- For patches defined by the canonical half-norm closure, smooth flux
orthogonality implies symplectic orthogonality of the inverse amplitudes. -/
theorem patch_pair_im_zero_of_smooth_flux (V : Inverse H D positive C)
    {I : Set ℝ} {O O' : Disk} {F G : Profile}
    (hF : F ∈ patch H D I O) (hG : G ∈ patch H D I O')
    (hEnergy : ∀ (P : Disk) (a : Species → Function4), supportedPotential I P a →
      energyDomain positive D.B (angularRead H D a))
    (hSub : ∀ U W, completed D.B U → completed D.B W → completed D.B (U-W))
    (hFlux : ∀ a a' : Species → Function4, supportedPotential I O a → supportedPotential I O' a' →
      faceSigma D.B (angularRead H D a) (angularRead H D a') = 0) :
    (pairAmp (V.f F) (V.f G)).im = 0 := by
  have happrox (P : Disk) (U : Profile) (hU : U ∈ patch H D I P) (n : ℕ) :=
    hU.2 ((1/((n : ℝ)+1))^2) (sq_pos_of_pos (patchTolerance_pos n))
  choose a ha hclose using happrox O F hF
  choose a' ha' hclose' using happrox O' G hG
  let U := fun n => angularRead H D (a n)
  let W := fun n => angularRead H D (a' n)
  have hU : ∀ n, energyDomain positive D.B (U n) := fun n => hEnergy O _ (ha n)
  have hW : ∀ n, energyDomain positive D.B (W n) := fun n => hEnergy O' _ (ha' n)
  have hUC := fun n => (hU n).1
  have hWC := fun n => (hW n).1
  have htU := inverseAmp_tendsto_of_completed_differences V hF.1 hUC
    (fun n => hSub _ _ (hUC n) hF.1) (fun n => (hclose n).le)
  have htW := inverseAmp_tendsto_of_completed_differences V hG.1 hWC
    (fun n => hSub _ _ (hWC n) hG.1) (fun n => (hclose' n).le)
  have hp := pair_tendsto (fun n => (V.norm _ (hUC n)).1) (fun n => (V.norm _ (hWC n)).1)
    (V.norm F hF.1).1 (V.norm G hG.1).1 htU htW
  have hz (n : ℕ) : (pairAmp (V.f (U n)) (V.f (W n))).im = 0 := by
    have h := V.form _ _ (hU n) (hW n)
    rw [show faceSigma D.B (U n) (W n) = 0 from hFlux _ _ (ha n) (ha' n), mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero c.quantum.ne')
  have hlim := (Complex.continuous_im.tendsto _).comp hp
  exact tendsto_nhds_unique (hlim.congr hz) tendsto_const_nhds

private theorem patch_adjoint_commute_left {K : Hilbert} (U : Unitary K K) (T : Op K)
    (h : Commute (unitaryOp U) T) : Commute (unitaryOp U).adjoint T := by
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  unfold Commute SemiconjBy
  ext v
  change U.symm (T v) = T (U.symm v)
  apply U.injective
  have he := DFunLike.congr_fun h.eq (U.symm v)
  change U (T (U.symm v)) = T (U (U.symm v)) at he
  simpa only [LinearIsometryEquiv.apply_symm_apply] using he.symm

private theorem patch_generated_commute {α β : Type*} {K : Hilbert}
    (A : α → Unitary K K) (B : β → Unitary K K)
    (h : ∀ a b, Commute (unitaryOp (A a)) (unitaryOp (B b))) :
    commutes (generated (Set.range fun a => unitaryOp (A a)))
      (generated (Set.range fun b => unitaryOp (B b))) := by
  intro T hT U hU
  apply Commute.symm
  apply hU T
  rintro _ (⟨b, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
  · apply hT
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact (h a b).symm
    · exact (patch_adjoint_commute_left _ _ (h a b)).symm
  · apply hT
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact patch_adjoint_commute_left _ _ (h a b).symm
    · exact patch_adjoint_commute_left _ _ (patch_adjoint_commute_left _ _ (h a b)).symm

/-- A common tangent map and positive dilation preserve the symplectic
orthogonality, and the Weyl commutation extends to both generated algebras. -/
theorem atMark_commutes_of_inverse_pair (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent) {L t : ℝ} (hL : 0 < L) {A A' : Set Profile}
    (hA : ∀ F ∈ A, completed D.B F) (hA' : ∀ G ∈ A', completed D.B G)
    (hPair : ∀ F ∈ A, ∀ G ∈ A', (pairAmp (V.f F) (V.f G)).im = 0) :
    commutes (atMark w V S L t A) (atMark w V S L t A') := by
  let U (F : Profile) := w.W (dilate L ((S [(z,t)]).direct (V.f F)))
  have hSet (P : Set Profile) :
      atMark w V S L t P = generated (Set.range fun F : P => unitaryOp (U F.1)) := by
    unfold atMark
    congr 1
    ext A
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩
    · rintro ⟨⟨F, hF⟩, rfl⟩
      exact ⟨F, hF, rfl⟩
  rw [hSet A, hSet A']
  apply patch_generated_commute
  intro F G
  have hf := (V.norm _ (hA F.val F.property)).1
  have hg := (V.norm _ (hA' G.val G.property)).1
  obtain ⟨_, hT⟩ := (S [(z,t)]).continuous.1
  apply fixed_mark_commute w (dilate_valid hL (hT _ hf).1) (dilate_valid hL (hT _ hg).1)
  rw [dilate_pair hL, (S [(z,t)]).symplectic _ _ hf hg]
  exact hPair F.val F.property G.val G.property

/-- Consume the smooth flux and profile-space estimates in the exact
canonical disjoint-patch statement. -/
theorem patchCommutation_of_smooth_flux (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent)
    (hEnergy : ∀ (I : Set ℝ) (O : Disk) (a : Species → Function4), IsOpen I →
      closure I ⊆ Set.Ioo 0 D.B → supportedPotential I O a →
      energyDomain positive D.B (angularRead H D a))
    (hSub : ∀ U W, completed D.B U → completed D.B W → completed D.B (U-W))
    (hFlux : ∀ (I : Set ℝ) (O O' : Disk) (a a' : Species → Function4), IsOpen I →
      closure I ⊆ Set.Ioo 0 D.B → Disjoint O.region O'.region →
      supportedPotential I O a → supportedPotential I O' a' →
      faceSigma D.B (angularRead H D a) (angularRead H D a') = 0) :
    PatchCommutation w V S := by
  intro I hI hcl O O' hdisjoint t _ L hL
  apply atMark_commutes_of_inverse_pair w V S hL (fun _ h => h.1) (fun _ h => h.1)
  intro F hF G hG
  exact patch_pair_im_zero_of_smooth_flux V hF hG
    (fun P a ha => hEnergy I P a hI hcl ha) hSub
    (fun a a' ha ha' => hFlux I O O' a a' hI hcl hdisjoint ha ha')

end QG.Scalar.Laboratory
