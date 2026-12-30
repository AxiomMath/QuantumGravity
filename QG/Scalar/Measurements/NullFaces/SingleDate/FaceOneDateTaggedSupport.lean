import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedSites
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

/-! The priced tagged cube enlargement fixes the occupation support
on the original positive-mass joint dyad, given the ordinary passive chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

namespace OneDateTaggedSiteChart

variable {G : OneDateOrdinaryGuard} {W : OneDateDyadWindow G}
  {ι α : Type} {C : TaggedCubes ι} {P : OneDateCubeFloor C W.price}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {F₀ H Y R L : Hilbert} {hbar₀ hbar : ℝ} {F : Fock H hbar} {u : α → Amp}
  {s : Finset α} {side : ι → ℝ} {Xplus : Set (OneDateFourierSite ι)}
  {N : ℕ} {Mode : Fin N → Type}
  (J : OneDateTaggedSiteChart W P F u s side Xplus)

def embed (F₀₀ : Fock F₀ hbar₀) : Iso F₀ H :=
  J.carrier.comp (C.fockEmbed F₀₀)

def sitePrice (e : (Σ j, Mode j) ≃ s) (i : Σ j, Mode j) : ℝ :=
  P.price (J.sites (e i)).tag.1

theorem sitePrice_floor (e : (Σ j, Mode j) ≃ s)
    (hfloor : ∀ i, P.floor (J.sites (e i)).tag.1 = (2 : ℝ) ^ (i.1 : ℕ))
    (i : Σ j, Mode j) : (2 : ℝ) ^ (i.1 : ℕ) ≤ J.sitePrice e i :=
  (hfloor i).symm ▸ P.floor_le_price (J.sites (e i)).tag.1

theorem sitePrice_pos (e : (Σ j, Mode j) ≃ s)
    (hfloor : ∀ i, P.floor (J.sites (e i)).tag.1 = (2 : ℝ) ^ (i.1 : ℕ))
    (i : Σ j, Mode j) : 0 < J.sitePrice e i :=
  (pow_pos (by norm_num) _).trans_le (J.sitePrice_floor e hfloor i)

theorem price_cut (F₀₀ : Fock F₀ hbar₀) (x : F₀.E) :
    (faceStepEnergy F J.measurablePrice).P (Iic W.ceiling) (J.embed F₀₀ (W.dyad F₀₀ x)) =
      J.embed F₀₀ (W.dyad F₀₀ x) :=
  oneDateSpectralCut_lift_fixed J.carrier _ _ J.pricePhase measurableSet_Iic _
    (oneDateTagged_price_cut W P F₀₀ x)

theorem exception_cut (F₀₀ : Fock F₀ hbar₀) (h : W.upperGood) (x : F₀.E) :
    (faceStepEnergy F J.measurableException).P (Iic 32) (J.embed F₀₀ (W.dyad F₀₀ x)) =
      J.embed F₀₀ (W.dyad F₀₀ x) :=
  oneDateSpectralCut_lift_fixed J.carrier _ _ J.exceptionPhase measurableSet_Iic _
    (oneDateTagged_exception_cut W P F₀₀ h x)

theorem selectedException_eq (e : (Σ j, Mode j) ≃ s)
    (hfloor : ∀ i, P.floor (J.sites (e i)).tag.1 = (2 : ℝ) ^ (i.1 : ℕ))
    (i : s) :
    P.exception W.cheapCutoff (J.sites i).tag.1 = oneDatePassiveExceptionalPrice e W.cheapCutoff i := by
  have h := hfloor (e.symm i)
  rw [e.apply_symm_apply] at h
  rw [OneDateCubeFloor.exception, OneDateOrdinaryGuard.exceptional, h, oneDatePassiveExceptionalPrice]

variable [∀ j, Fintype (Mode j)]

/-- Read the exact occupation projection on the same normalized joint dyad
and the same original field and reference split. -/
theorem positiveDyad_support (F₀₀ : Fock F₀ hbar₀) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (V : Split H (faceSelectedFock F u s) Y) (θ : ℝ)
    (X : Split F₀ R L) (e : (Σ j, Mode j) ≃ s)
    (hfloor : ∀ i, P.floor (J.sites (e i)).tag.1 = (2 : ℝ) ^ (i.1 : ℕ))
    (ρ ρ' : State F₀) (ω' : State L) (hfield : Reduced X.left.pull ω' ρ')
    (hm : 0 < dyadMass ρ (W.dyad F₀₀))
    (hread : ∀ T, dyadRead ρ (W.dyad F₀₀) T = (dyadMass ρ (W.dyad F₀₀) : ℂ) * ρ'.read T)
    (σ : State (faceSelectedFock F u s))
    (hσ : Reduced (oneDatePassiveJointChannel F hu hOrtho V (J.embed F₀₀) θ X).pull ω' σ) :
    σ.read (projector (oneDatePassiveSupportIso F hu hOrtho e (J.sitePrice e) W.cU W.cD W.B W.t W.good)) = 1 := by
  apply oneDatePassiveSupport_positiveDyad F hu hOrtho V (J.embed F₀₀) θ X e (J.sitePrice e)
    (J.sitePrice_pos e hfloor) W.cU W.cD W.B W.t W.good J.measurablePrice J.measurableException
    J.nonnegativePrice J.nonnegativeException ?_ ?_ (W.dyad F₀₀)
    (J.price_cut F₀₀) (J.exception_cut F₀₀) ρ ρ' ω' hfield hm hread σ hσ
  · intro i
    simpa only [sitePrice, Equiv.apply_symm_apply] using J.price_mode i (hu i)
  · intro i
    change ∀ᵐ k ∂volume, J.exceptionSymbol k ≠ oneDatePassiveExceptionalPrice e W.cheapCutoff i → u i k = 0
    rw [← J.selectedException_eq e hfloor i]
    exact J.exception_mode i (hu i)

open private dyadRead_left dyadMass_left from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag

/-- Produce the normalized joint and field states from the original dyad and
read its physical passive output. The pullback equality is the exact
identification required of the supplied physical passive channel. -/
theorem originalPositiveDyad_support (F₀₀ : Fock F₀ hbar₀) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (V : Split H (faceSelectedFock F u s) Y) (θ : ℝ)
    (X : Split F₀ R L) (e : (Σ j, Mode j) ≃ s)
    (hfloor : ∀ i, P.floor (J.sites (e i)).tag.1 = (2 : ℝ) ^ (i.1 : ℕ))
    (Λ : Channel L (faceSelectedFock F u s))
    (hΛ : Λ.pull = (oneDatePassiveJointChannel F hu hOrtho V (J.embed F₀₀) θ X).pull)
    {ρ : State F₀} {ω : State L} (hρ : Reduced X.left.pull ω ρ)
    (hm : 0 < dyadMass ρ (W.dyad F₀₀)) :
    ∃ (ω' : State L) (ρ' : State F₀),
      (∀ T, dyadRead ω (X.left.pull (W.dyad F₀₀)) T = (dyadMass ρ (W.dyad F₀₀) : ℂ) * ω'.read T) ∧
      Reduced X.left.pull ω' ρ' ∧
      (∀ T, dyadRead ρ (W.dyad F₀₀) T = (dyadMass ρ (W.dyad F₀₀) : ℂ) * ρ'.read T) ∧
      (ReferenceCompression.pushed Λ ω').read
        (projector (oneDatePassiveSupportIso F hu hOrtho e (J.sitePrice e) W.cU W.cD W.B W.t W.good)) = 1 := by
  let A := W.dyad F₀₀
  obtain ⟨ω', hω'⟩ := dyadRead_normalized ω (X.left.pull A)
  obtain ⟨ρ', hρ'⟩ := dyadRead_normalized ρ A
  rw [dyadMass_left X hρ A] at hω'
  have hfield : Reduced X.left.pull ω' ρ' := by
    intro T
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')
    rw [← hρ', ← hω', dyadRead_left X hρ A T]
  refine ⟨ω', ρ', hω', hfield, hρ', ?_⟩
  apply J.positiveDyad_support F₀₀ hu hOrtho V θ X e hfloor ρ ρ' ω' hfield hm hρ'
  rw [← hΛ]
  exact ReferenceCompression.pushed_reduced Λ ω'

end OneDateTaggedSiteChart
end QG.Scalar.Laboratory

open QG.Scalar.Laboratory
