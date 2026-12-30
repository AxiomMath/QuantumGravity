import QG.Canonical.BlackHoles.Driven
import QG.Scalar.BlackHoles.Binding.Receipts.Entrance

/-! Ordered finite admission in the register coordinates of the driven load. Volume V,
occupied admission and the dimension available at the first level. -/

noncomputable section
open scoped Classical InnerProductSpace
open InnerProductSpace Module QG.ScalarModel Set Submodule

namespace QG.Scalar.Binding.OrderedEntrance

variable {H : Hilbert} {n : ℕ}
variable (S : Submodule ℂ H.E) [S.HasOrthogonalProjection] (raw : Fin n → H.E)

/-- Extend the supplied physical prefix by a fixed dense sequence of its ambient Hilbert space. -/
def ambientPrior (m : ℕ) : H.E :=
  if h : m < n then raw ⟨m, h⟩ else TopologicalSpace.denseSeq H.E (m - n)

theorem ambientPrior_prefix (j : Fin n) : ambientPrior raw j.val = raw j := by
  simp [ambientPrior, j.isLt]

theorem ambientPrior_dense : DenseRange (ambientPrior raw) := by
  apply (TopologicalSpace.denseRange_denseSeq H.E).mono
  rintro _ ⟨j, rfl⟩
  refine ⟨n + j, ?_⟩
  simp [ambientPrior, show ¬ n + j < n by omega]

/-- The occupied span isometry on the canonical finite register. -/
def inputIso : Iso (Dits (count S raw)) H :=
  (projectedSpan S raw).subtypeₗᵢ.comp (basis S raw).repr.symm.toLinearIsometry

theorem inputIso_ket (j : Fin (count S raw)) :
    inputIso S raw (ket j) = column S raw (order S raw j) := by
  have hb : (basis S raw).repr.symm (ket j) = basis S raw j := by
    rw [ket, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single]
  change ((basis S raw).repr.symm (ket j) : H.E) = _
  rw [hb, basis_apply]
  rfl

/-- An old occupied ket keeps its prescribed vector when the spectral cut fixes its orthonormal prefix. -/
theorem inputIso_old_ket (j : Fin (count S raw)) {k : ℕ} (hi : (order S raw j).val.val < k)
    (hfix : ∀ l : Fin n, l.val < k → raw l ∈ S)
    (horth : ∀ l l' : Fin n, l.val < k → l'.val < k → l ≠ l' → ⟪raw l, raw l'⟫_ℂ = 0)
    (hunit : ‖raw (order S raw j).val‖ = 1) :
    inputIso S raw (ket j) = raw (order S raw j).val := by
  rw [inputIso_ket]
  exact normalized_eq_old S raw hi hfix horth hunit

/-- The same register embeds into the first axes of the chosen mass level. -/
def levelIso (d : BH.Driven.Mesh) (R : ℝ) (s₀ : ℕ)
    (h : count S raw ≤ BH.Driven.D d R s₀) :
    Iso (Dits (count S raw)) (BH.Driven.Level d R s₀) :=
  (encode (K := BH.Driven.Level d R s₀) S raw
    (EuclideanSpace.basisFun (Fin (BH.Driven.D d R s₀)) ℂ) h).comp
      (basis S raw).repr.symm.toLinearIsometry

theorem levelIso_ket (d : BH.Driven.Mesh) (R : ℝ) (s₀ : ℕ)
    (h : count S raw ≤ BH.Driven.D d R s₀) (j : Fin (count S raw)) :
    levelIso S raw d R s₀ h (ket j) = ket (Fin.castLE h j) := by
  have hb : (basis S raw).repr.symm (ket j) = basis S raw j := by
    rw [ket, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single]
  change encode (K := BH.Driven.Level d R s₀) S raw
    (EuclideanSpace.basisFun (Fin (BH.Driven.D d R s₀)) ℂ) h
    ((basis S raw).repr.symm (ket j)) = _
  rw [hb, encode_basis]
  rfl

private theorem levelIso_range (d : BH.Driven.Mesh) (R : ℝ) (s₀ : ℕ)
    (h : count S raw ≤ BH.Driven.D d R s₀) :
    (levelIso S raw d R s₀ h).range =
      (encode (K := BH.Driven.Level d R s₀) S raw
        (EuclideanSpace.basisFun (Fin (BH.Driven.D d R s₀)) ℂ) h).range := by
  let V := encode (K := BH.Driven.Level d R s₀) S raw
    (EuclideanSpace.basisFun (Fin (BH.Driven.D d R s₀)) ℂ) h
  ext z
  change (∃ v, V ((basis S raw).repr.symm v) = z) ↔ (∃ v, V v = z)
  refine ⟨fun ⟨v, hv⟩ => ⟨(basis S raw).repr.symm v, hv⟩, ?_⟩
  rintro ⟨v, rfl⟩
  exact ⟨(basis S raw).repr v, by rw [LinearIsometryEquiv.symm_apply_apply]⟩

/-- The prescribed reserve lies in the orthogonal complement of the level embedding. -/
theorem levelIso_spare_at_least (d : BH.Driven.Mesh) (R : ℝ) (s₀ m : ℕ)
    (h : count S raw + m ≤ BH.Driven.D d R s₀) :
    m ≤ finrank ℂ (levelIso S raw d R s₀ ((Nat.le_add_right _ _).trans h)).rangeᗮ := by
  rw [levelIso_range]
  exact encode_spare_at_least (K := BH.Driven.Level d R s₀) S raw
    (EuclideanSpace.basisFun (Fin (BH.Driven.D d R s₀)) ℂ) h

local instance finiteProjectedSpan : FiniteDimensional ℂ (projectedSpan S raw) :=
  Module.Finite.of_basis (basis S raw).toBasis

local instance finitePrefix (k : ℕ) : FiniteDimensional ℂ (prefixSpan S raw k) :=
  FiniteDimensional.span_of_finite ℂ ((Set.toFinite _).image _)

private theorem projector_inputIso :
    projector (inputIso S raw) = (projectedSpan S raw).starProjection := by
  let T := projectedSpan S raw
  let b := (basis S raw).repr
  change (T.subtypeL ∘L b.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (T.subtypeL ∘L b.symm.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
      T.starProjection
  rw [ContinuousLinearMap.adjoint_comp, b.symm.adjoint_eq_symm, T.adjoint_subtypeL]
  apply ContinuousLinearMap.ext
  intro v
  change (b.symm (b (T.orthogonalProjectionOnto v)) : H.E) = T.starProjection v
  rw [b.symm_apply_apply]
  rfl

theorem projector_inputIso_raw (i : Fin n) :
    projector (inputIso S raw) (raw i) = projected S raw i := by
  change _ = S.starProjection (raw i)
  rw [projector_inputIso]
  have he := starProjection_comp_starProjection_of_le (projectedSpan_le S raw)
  have hi : S.starProjection (raw i) ∈ projectedSpan S raw :=
    subset_span (mem_range_self i)
  have h := congrArg (fun A : Op H => A (raw i)) he
  change (projectedSpan S raw).starProjection (S.starProjection (raw i)) =
    (projectedSpan S raw).starProjection (raw i) at h
  rw [starProjection_eq_self_iff.mpr hi] at h
  exact h.symm

private def index (j : Fin (count S raw)) : Fin n := (order S raw j).val

private theorem index_strictMono : StrictMono (index S raw) :=
  fun _ _ hij => (order S raw).strictMono hij

private def inputColumn (j : Fin (count S raw)) : H.E := inputIso S raw (ket j)

private theorem inputColumn_orthonormal : Orthonormal ℂ (inputColumn S raw) := by
  change Orthonormal ℂ (inputIso S raw ∘ (EuclideanSpace.basisFun (Fin (count S raw)) ℂ))
  exact (EuclideanSpace.basisFun (Fin (count S raw)) ℂ).orthonormal.comp_linearIsometry _

private theorem span_earlier (j : Fin (count S raw)) :
    span ℂ (↑((Finset.Iio j).image (inputColumn S raw)) : Set H.E) =
      prefixSpan S raw (index S raw j).val := by
  have hc : inputColumn S raw = column S raw ∘ order S raw := funext (inputIso_ket S raw)
  rw [Finset.coe_image, Finset.coe_Iio, hc, Set.image_comp, OrderIso.image_Iio]
  exact span_prefix S raw _

private def earlierBasis (j : Fin (count S raw)) :
    OrthonormalBasis (Finset.Iio j) ℂ (prefixSpan S raw (index S raw j).val) :=
  (OrthonormalBasis.span (inputColumn_orthonormal S raw) (Finset.Iio j)).map
    (LinearIsometryEquiv.ofEq _ _ (span_earlier S raw j))

private theorem earlierBasis_apply (j : Fin (count S raw)) (i : Finset.Iio j) :
    (earlierBasis S raw j i : H.E) = inputIso S raw (ket i.val) := by
  rw [earlierBasis, OrthonormalBasis.map_apply]
  change (OrthonormalBasis.span (inputColumn_orthonormal S raw) (Finset.Iio j) i : H.E) =
    inputColumn S raw i.val
  exact OrthonormalBasis.span_apply (inputColumn_orthonormal S raw) (Finset.Iio j) i

private theorem earlierProjection (j : Fin (count S raw)) :
    (∑ i : Fin (count S raw), if i < j then
      QG.ScalarModel.outer (inputIso S raw (ket i)) (inputIso S raw (ket i)) else (0 : Op H)) =
      (prefixSpan S raw (index S raw j).val).starProjection := by
  rw [(earlierBasis S raw j).starProjection_eq_sum_rankOne]
  simp only [earlierBasis_apply, QG.ScalarModel.outer]
  have hfilter : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
    ext i
    simp
  rw [← Finset.sum_filter, hfilter, ← Finset.sum_attach, Finset.attach_eq_univ]

private theorem earlier_le_spectral (j : Fin (count S raw)) :
    prefixSpan S raw (index S raw j).val ≤ S := by
  refine le_trans (span_mono (image_subset_range _ _)) (projectedSpan_le S raw)

private theorem earlierProjector_raw (j : Fin (count S raw)) (i : Fin n) :
    (prefixSpan S raw (index S raw j).val).starProjection (raw i) =
      (prefixSpan S raw (index S raw j).val).starProjection (projected S raw i) := by
  have h := congrArg (fun A : Op H => A (raw i))
    (starProjection_comp_starProjection_of_le (earlier_le_spectral S raw j))
  exact h.symm

private theorem projector_sub_earlier_before (j : Fin (count S raw)) (i : Fin n)
    (h : i.val < (index S raw j).val) :
    projector (inputIso S raw) (raw i) -
      (prefixSpan S raw (index S raw j).val).starProjection (raw i) = 0 := by
  rw [projector_inputIso_raw, earlierProjector_raw]
  have hi : projected S raw i ∈ prefixSpan S raw (index S raw j).val :=
    subset_span ⟨i, h, rfl⟩
  rw [starProjection_eq_self_iff.mpr hi, sub_self]

private theorem projector_sub_earlier_at (j : Fin (count S raw)) :
    projector (inputIso S raw) (raw (index S raw j)) -
      (prefixSpan S raw (index S raw j).val).starProjection (raw (index S raw j)) =
      residual S raw (index S raw j) := by
  rw [projector_inputIso_raw, earlierProjector_raw]
  have hc := correction_mem S raw (index S raw j)
  have ho := residual_orthogonal S raw (index S raw j)
  rw [eq_starProjection_of_mem_orthogonal hc (by rwa [sub_sub_cancel]), sub_sub_cancel]

/-- Any dense ambient prior with the supplied raw prefix induces the canonical ordered basis. -/
theorem ordered_of_prefix (prior : ℕ → H.E)
    (hdense : Dense (span ℂ (range prior) : Set H.E))
    (hprefix : ∀ i : Fin n, prior i.val = raw i) :
    BH.Driven.orderBasis (inputIso S raw) prior := by
  refine ⟨hdense, fun j => (index S raw j).val, index_strictMono S raw, ?_⟩
  intro j
  dsimp only
  rw [earlierProjection]
  have hat := projector_sub_earlier_at S raw j
  have hn : residual S raw (index S raw j) ≠ 0 := by
    intro hz
    have hret := (order S raw j).prop
    change (‖residual S raw (index S raw j)‖ : ℂ)⁻¹ • residual S raw (index S raw j) ≠ 0 at hret
    exact hret (by simp [hz])
  rw [hprefix (index S raw j), hat]
  refine ⟨?_, hn, ?_⟩
  · intro m hm
    let i : Fin n := ⟨m, hm.trans (index S raw j).isLt⟩
    rw [hprefix i]
    exact projector_sub_earlier_before S raw j i hm
  · rw [inputIso_ket]
    change (‖residual S raw (index S raw j)‖ : ℂ)⁻¹ • residual S raw (index S raw j) = _
    simp [← Complex.ofReal_inv]

/-- The canonical order holds for the fixed countable completion of the physical prefix. -/
theorem ordered : BH.Driven.orderBasis (inputIso S raw) (ambientPrior raw) :=
  ordered_of_prefix S raw _ ((ambientPrior_dense raw).mono subset_span) (ambientPrior_prefix raw)

section DrivenLoad

open QG.ScalarModel.BH
open QG.ScalarModel.BH.Driven (D Mesh graphDistance massLevel)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
variable {B : QG.Canonical.BH.System w f J F} {R ε δ : ℝ} {i : Bool} {d : Mesh} {s₀ : ℕ}
variable {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}

variable (frame : Sides x R)
variable (cut : Submodule ℂ frame.Z.E) [cut.HasOrthogonalProjection]

/-- Physical inputs for the certified load on the supplied common occupied sections. The
incident transfer gives the common ordered old sections in the frame's body factor with
their offset and phase convention. The binding construction gives the shifted occupied
sections, the joint spectral cut and associated norm and first graph estimates for the same
incoming isometry at the load date. The supplied spare margin at the rounded top level is
fixed before either mixer. The spectral cell identity and binding comparison in the
certified cell test are additional physical assertions about this load. -/
structure LoadInputs (A : QG.Canonical.BH.Occupation B) (i : Bool) (h : R ≥ A.first)
    (d : Mesh) (s₀ : ℕ) (ε δ : ℝ) (sections : Fin n → frame.Z.E) where
  rounded : s₀ = QG.Canonical.BH.Driven.startLevel d B i R
  old : ℕ
  cost : max (Real.log old) (Real.log (count cut sections)) ≤ (QG.Canonical.BH.oldEntropy B.pair F i 120+ε)*R^2
  spare : ℕ
  fits : count cut sections + spare ≤ D d R s₀
  O : Iso (Dits old) frame.O
  joined : Hilbert
  split : Split (Dits old) (Dits (count cut sections)) joined
  place : Iso joined x.H
  physical : ∀ u v, place (split.pair u v) =
    x.J (frame.divide.pair (O u) (inputIso cut sections v))
  ψ : Iso Letters joined
  approach : graphDistance x (QG.Canonical.BH.Driven.arrival A i R h) (place.comp ψ) δ
  weight : ∀ v y, ‖v‖ = 1 → ‖y‖ = 1 →
    (ev (ψ v) (split.right.pull (QG.ScalarModel.outer y y))).re ≤
      Real.exp ((ε-QG.Canonical.BH.oldEntropy B.pair F i 120)*R^2)
  cell : Fin (count cut sections) → ℝ
  τ : ℝ
  widths : τ ∈ Set.Ioc (0 : ℝ) (1/2048) ∧
    ∀ v, ‖v‖ = 1 →
      (∑ j : Fin (count cut sections),
        (cell j-massLevel d R s₀)^2 * (ev (ψ v) (split.right.pull (diag j))).re) ≤ R^(2*ε)
  incomingPrice : Spectrum frame.Z

variable {frame cut} {sections : Fin n → frame.Z.E}

/-- Assemble the certified load with an ambient prior shared by the physical charts. -/
def LoadInputs.loadWithPrior (L : LoadInputs frame cut A i h d s₀ ε δ sections)
    (prior : ℕ → frame.Z.E) (hdense : Dense (span ℂ (range prior) : Set frame.Z.E))
    (hprefix : ∀ j : Fin n, prior j.val = sections j) :
    QG.Canonical.BH.Driven.Load A i h d s₀ ε δ where
  rounded := L.rounded
  frame := frame
  old := L.old
  rem := count cut sections
  cost := L.cost
  O := L.O
  P := inputIso cut sections
  prior := prior
  order := ordered_of_prefix cut sections prior hdense hprefix
  H := L.joined
  split := L.split
  place := L.place
  physical := L.physical
  ψ := L.ψ
  approach := L.approach
  weight := L.weight
  cell := L.cell
  τ := L.τ
  widths := L.widths
  incomingPrice := L.incomingPrice
  W := levelIso cut sections d R s₀ ((Nat.le_add_right _ _).trans L.fits)

/-- Assemble the certified load using the fixed dense extension of the common raw prefix. -/
def LoadInputs.load (L : LoadInputs frame cut A i h d s₀ ε δ sections) :
    QG.Canonical.BH.Driven.Load A i h d s₀ ε δ :=
  L.loadWithPrior (ambientPrior sections) ((ambientPrior_dense sections).mono subset_span)
    (ambientPrior_prefix sections)

theorem LoadInputs.load_prior_prefix (L : LoadInputs frame cut A i h d s₀ ε δ sections)
    (j : Fin n) : L.load.prior j.val = sections j :=
  ambientPrior_prefix sections j

theorem LoadInputs.load_input_ket (L : LoadInputs frame cut A i h d s₀ ε δ sections)
    (j : Fin (count cut sections)) : L.load.P (ket j) = column cut sections (order cut sections j) :=
  inputIso_ket cut sections j

theorem LoadInputs.load_level_ket (L : LoadInputs frame cut A i h d s₀ ε δ sections)
    (j : Fin (count cut sections)) :
    L.load.W (ket j) = ket (Fin.castLE ((Nat.le_add_right _ _).trans L.fits) j) :=
  levelIso_ket cut sections d R s₀ _ j

theorem LoadInputs.load_level_spare (L : LoadInputs frame cut A i h d s₀ ε δ sections) :
    L.spare ≤ finrank ℂ L.load.W.rangeᗮ :=
  levelIso_spare_at_least cut sections d R s₀ L.spare L.fits

end DrivenLoad

end QG.Scalar.Binding.OrderedEntrance
