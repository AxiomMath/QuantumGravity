import QG.Scalar.BlackHoles.Binding.Receipts.AxialNumberReadout
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The two axial number factors in the physical five-mode oscillator columns. See
`sp:IV:axial-entrance`. -/

noncomputable section

open Filter
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records QG.Canonical.NumberRails

namespace QG.Scalar.Binding.AxialNumberSplit

abbrev Spectator (rails : Fin 2 ↪ Fin 5) := Others rails → ℕ

/-- Restrict a five-mode occupation to the two ordered rails and the other modes. -/
def occupations (rails : Fin 2 ↪ Fin 5) :
    (Fin 5 → ℕ) ≃ Pattern × Spectator rails :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range rails) (fun _ => ℕ)).trans
    (Equiv.prodCongr
      (Equiv.piCongrLeft' (fun _ : Set.range rails => ℕ) (Equiv.ofInjective rails rails.injective).symm)
      (Equiv.refl _))

@[simp] theorem occupations_apply (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) :
    occupations rails n = (n ∘ rails, fun j => n j.val) := by
  apply Prod.ext
  · funext j
    change n ((Equiv.ofInjective rails rails.injective) j).val = n (rails j)
    rfl
  · rfl

variable {c : Constants} {x : Realized c} {w : Field x}
variable (T : OscFrame w (Fin 5)) (rails : Fin 2 ↪ Fin 5)

/-- Each spectator occupation retains a full copy of the frame multiplicity. -/
abbrev remainder : Hilbert := joint T.rem (Spectator rails)

/-- Insert a vector at the specified spectator occupation. -/
def rest (p : Spectator rails) : Iso T.rem (remainder T rails) where
  toLinearMap := (lp.singleContinuousLinearMap ℂ (fun _ : Spectator rails => T.rem.E) 2 p).toLinearMap
  norm_map' v := by
    change ‖(lp.single 2 p v : Idle T.rem (Spectator rails))‖ = ‖v‖
    exact lp.norm_single (p := 2) (E := fun _ : Spectator rails => T.rem.E) (by norm_num) p v

@[simp] theorem rest_apply (p : Spectator rails) (v : T.rem.E) :
    rest T rails p v = lp.single 2 p v := rfl

private def numberBasis : HilbertBasis Pattern ℂ Number.E :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply (a : Pattern) : numberBasis a = basis a :=
  (numberBasis.repr_symm_single a).symm

private abbrev Coordinates := joint (remainder T rails) Pattern

private theorem splitCoordinates_exists :
    ∃ S : Split Number (remainder T rails) (Coordinates T rails),
      ∀ t y, S.pair t y = tensorVector numberBasis y t := by
  let : TopologicalSpace.SeparableSpace (remainder T rails).E := (remainder T rails).separable
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (remainder T rails).E
  let _ := QG.Registration.countableBasisIndex b
  obtain ⟨V, hV⟩ := flipExists b numberBasis
  let U : Unitary (Coordinates T rails) (joint Number ι) := V
  let I : Unitary (Coordinates T rails) (Coordinates T rails) := LinearIsometryEquiv.refl ℂ _
  suffices ∃ J : Split (remainder T rails) Number (Coordinates T rails),
      ∀ y t, J.pair y t = tensorVector numberBasis y t by
    obtain ⟨J, hJ⟩ := this
    exact ⟨swapLegs J, fun t y => hJ y t⟩
  refine ⟨⟨tensorVector numberBasis, fun y t z u => tensorInner numberBasis y z t u, ?_,
    firstChannel I, firstChannel U, ?_, ?_⟩, fun _ _ => rfl⟩
  · apply ((totalSpan _).mp (tensorTotal (remainder T rails) numberBasis)).mono
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  · intro A y t
    rw [firstChannelApply]
    exact lp.ext (funext fun i => map_smul A ⟪numberBasis i, t⟫_ℂ y)
  · intro A y t
    rw [firstChannelApply, U.symm_apply_eq]
    change amplify ι A (V (tensorVector numberBasis y t)) =
      V (tensorVector numberBasis y (A t))
    rw [hV, hV]
    exact lp.ext (funext fun i => map_smul A ⟪b i, y⟫_ℂ t)

private def splitCoordinates : Split Number (remainder T rails) (Coordinates T rails) :=
  (splitCoordinates_exists T rails).choose

private theorem splitCoordinates_pair (a : Pattern) (y : (remainder T rails).E) :
    (splitCoordinates T rails).pair (basis a) y = lp.single 2 a y := by
  unfold splitCoordinates
  rw [(splitCoordinates_exists T rails).choose_spec, ← numberBasis_apply]
  apply lp.ext
  funext b
  change ⟪numberBasis b, numberBasis a⟫_ℂ • y = (lp.single 2 a y : (Coordinates T rails).E) b
  rw [orthonormal_iff_ite.mp numberBasis.orthonormal, lp.single_apply]
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

private def coordinateColumn (n : Fin 5 → ℕ) (v : T.rem.E) : (Coordinates T rails).E :=
  lp.single 2 (occupations rails n).1 (rest T rails (occupations rails n).2 v)

private theorem coordinateTotal :
    Total fun p : (Fin 5 → ℕ) × T.rem.E => coordinateColumn T rails p.1 p.2 := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ (Set.range fun p : (Fin 5 → ℕ) × T.rem.E =>
    coordinateColumn T rails p.1 p.2)
  have hsingle (a : Pattern) (p : Spectator rails) (v : T.rem.E) :
      (lp.single 2 a (rest T rails p v) : (Coordinates T rails).E) ∈ S := by
    apply Submodule.subset_span
    refine ⟨((occupations rails).symm (a, p), v), ?_⟩
    dsimp only [coordinateColumn]
    rw [Equiv.apply_symm_apply]
  have houter (a : Pattern) (y : (remainder T rails).E) :
      (lp.single 2 a y : (Coordinates T rails).E) ∈ S.topologicalClosure := by
    let A := lp.singleContinuousLinearMap ℂ (fun _ : Pattern => (remainder T rails).E) 2 a
    have hsum := (lp.hasSum_single ENNReal.ofNat_ne_top y).map A A.continuous
    have hA (u : (remainder T rails).E) : A u = lp.single 2 a u := rfl
    rw [← hA, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => S.sum_mem fun p _ => ?_)
    simpa only [Function.comp_apply, hA, rest_apply] using hsingle a p (y p)
  intro z
  change z ∈ closure (S : Set (Coordinates T rails).E)
  rw [← Submodule.topologicalClosure_coe S, ← S.isClosed_topologicalClosure.closure_eq]
  exact mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top z)
    (Eventually.of_forall fun s => S.topologicalClosure.sum_mem fun a _ => houter a (z a))

private theorem physicalTotal : Total fun p : (Fin 5 → ℕ) × T.rem.E => T.V p.1 p.2 := by
  apply (totalSpan _).mpr
  apply T.total.mono
  apply Submodule.span_mono
  intro z hz
  obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.mp hz
  exact ⟨(n, v), rfl⟩

private theorem single_inner {H : Hilbert} {ι : Type} [DecidableEq ι] (a b : ι) (v u : H.E) :
    ⟪(lp.single 2 a v : Idle H ι), lp.single 2 b u⟫_ℂ =
      if a = b then ⟪v, u⟫_ℂ else 0 := by
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

private theorem coordinateGram (n m : Fin 5 → ℕ) (v u : T.rem.E) :
    ⟪coordinateColumn T rails n v, coordinateColumn T rails m u⟫_ℂ =
      ⟪T.V n v, T.V m u⟫_ℂ := by
  unfold coordinateColumn
  rw [single_inner (H := remainder T rails)]
  by_cases h : n = m
  · subst m
    rw [ite_eq_left rfl, (rest T rails _).inner_map_map, (T.V n).inner_map_map]
  · rw [T.orthogonal n m h v u]
    by_cases ha : (occupations rails n).1 = (occupations rails m).1
    · have hb : (occupations rails n).2 ≠ (occupations rails m).2 :=
        fun hb => h ((occupations rails).injective (Prod.ext ha hb))
      rw [ite_eq_left ha, rest_apply, rest_apply, single_inner (H := T.rem), ite_eq_right hb]
    · rw [ite_eq_right ha]

private theorem coordinateUnitary_exists :
    ∃ U : Unitary (Coordinates T rails) x.H, ∀ n v,
      U (coordinateColumn T rails n v) = T.V n v := by
  obtain ⟨U, hU⟩ := totalEquiv (coordinateTotal T rails) (physicalTotal T)
    (Matrix.ext fun p q => coordinateGram T rails p.1 q.1 p.2 q.2)
  exact ⟨U, fun n v => hU (n, v)⟩

/-- Transport the normal tensor channels along the unitary matching the full columns. -/
def split : Split Number (remainder T rails) x.H :=
  transportSplit (splitCoordinates T rails) (coordinateUnitary_exists T rails).choose.symm

/-- Every full five-mode column is exactly the product of its rail basis vector
and its spectator column with the original multiplicity vector. -/
theorem columns (n : Fin 5 → ℕ) (v : T.rem.E) :
    (split T rails).pair (basis (n ∘ rails)) (rest T rails (fun j => n j.val) v) = T.V n v := by
  change (coordinateUnitary_exists T rails).choose
    ((splitCoordinates T rails).pair (basis (n ∘ rails)) (rest T rails (fun j => n j.val) v)) = _
  rw [splitCoordinates_pair]
  have hv := (coordinateUnitary_exists T rails).choose_spec n v
  simpa only [coordinateColumn, occupations_apply] using hv

/-- Install the coherent number readout once the physical Weyl algebra is identified. -/
def physical (h : Set.range (split T rails).left.pull = T.axes (Set.range rails)) :
    Physical T rails where
  remainder := remainder T rails
  rest := rest T rails
  split := split T rails
  columns := columns T rails
  algebra := h
  readout := AxialNumberReadout.readout

end QG.Scalar.Binding.AxialNumberSplit
