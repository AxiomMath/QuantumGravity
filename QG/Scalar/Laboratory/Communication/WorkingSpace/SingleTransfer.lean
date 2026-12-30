import QG.Scalar.Laboratory.Communication.WorkingSpace.SingleVacuum

/-! Ordered products of the plane vacuum projections and level changes
on the full occupation decomposition. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Approximation Oscillator Recognition Fields Canonical.InstalledSupply
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

variable {c : Constants} {x : Realized c} {K : Hilbert} {ι : Type}
  (D : Columns x.H (ι → ℕ))

private theorem singleVacuum_list_apply (R : ι → Op x.H)
    (hR : ∀ i b v, R i (D.V b v) = if b i = 0 then D.V b v else 0)
    (axes : List ι) (b : ι → ℕ) (v : D.rem.E) :
    ((axes.map R).prod) (D.V b v) = if ∀ i ∈ axes, b i = 0 then D.V b v else 0 := by
  induction axes with
  | nil => simp
  | cons i axes ih =>
    rw [List.map_cons, List.prod_cons]
    change R i (((axes.map R).prod) (D.V b v)) = _
    rw [ih]
    by_cases h : ∀ j ∈ axes, b j = 0
    · rw [ite_eq_left h, hR]
      by_cases hi : b i = 0
      · have hAll : ∀ j ∈ i :: axes, b j = 0 := List.forall_mem_cons.mpr ⟨hi, h⟩
        rw [ite_eq_left hi, ite_eq_left hAll]
      · have hAll : ¬ ∀ j ∈ i :: axes, b j = 0 :=
          fun hall => hi (List.forall_mem_cons.mp hall).1
        rw [ite_eq_right hi, ite_eq_right hAll]
    · have hAll : ¬ ∀ j ∈ i :: axes, b j = 0 :=
        fun hall => h (List.forall_mem_cons.mp hall).2
      rw [ite_eq_right h, map_zero, ite_eq_right hAll]

private theorem singleVacuum_list_eq (R : ι → Op x.H)
    (hR : ∀ i b v, R i (D.V b v) = if b i = 0 then D.V b v else 0)
    (axes : List ι) (hCover : ∀ i, i ∈ axes) :
    (axes.map R).prod = projector (D.V 0) := by
  apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
  rintro ⟨b, v⟩
  change ((axes.map R).prod) (D.V b v) = projector (D.V 0) (D.V b v)
  rw [singleVacuum_list_apply D R hR axes b v]
  by_cases hb : b = 0
  · subst b
    have ho : ∀ i ∈ axes, (0 : ι → ℕ) i = 0 := fun _ _ => rfl
    rw [ite_eq_left ho]
    change D.V 0 v = D.V 0 ((D.V 0).toContinuousLinearMap.adjoint (D.V 0 v))
    rw [adjointIso]
  · rw [ite_eq_right (fun h => hb (funext fun j => h j (hCover j)))]
    have hZero : (D.V 0).toContinuousLinearMap.adjoint (D.V b v) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact D.orthogonal 0 b (Ne.symm hb) _ v
    change 0 = D.V 0 ((D.V 0).toContinuousLinearMap.adjoint (D.V b v))
    rw [hZero, map_zero]

private theorem singleChange_list_apply (a : ι → ℕ) (R : ι → Op x.H)
    (hR : ∀ i b v, b i = 0 → R i (D.V b v) = D.V (changeNumber b i (a i)) v)
    (axes : List ι) (hAxes : axes.Nodup) (v : D.rem.E) :
    ((axes.map R).prod) (D.V 0 v) = D.V (fun j => if j ∈ axes then a j else 0) v := by
  induction axes with
  | nil =>
    simp
    rfl
  | cons i axes ih =>
    obtain ⟨hi, hAxes⟩ := List.nodup_cons.mp hAxes
    rw [List.map_cons, List.prod_cons]
    change R i (((axes.map R).prod) (D.V 0 v)) = _
    rw [ih hAxes, hR i _ _ (ite_eq_right hi)]
    apply congrArg (fun b : ι → ℕ => D.V b v)
    funext j
    by_cases hj : j = i
    · subst j
      simp [changeNumber]
    · simp [changeNumber, hj]

variable (A : ι → PlaneAction x.H (1+0)) (B : Resolution 1 0)
  (U : K.E ≃ₗᵢ[ℂ] Osc (1+0)) (ht : Total (ket one_pos B U))
  {Q P : ι → Spectrum x.H}
  (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
  (hQ : ∀ i, Stone (Q i) fun t => (A i).W (PlaneAction.point B (t • axisKick B 0)))
  (hP : ∀ i, Stone (P i) fun t => (A i).W (PlaneAction.point B (t • phaseTurn (axisKick B 0))))

include B U ht hD hQ hP

/-- The ordered product of all the axis vacuum projections is the
projection onto the full zero column. -/
theorem singlePlane_vacuumProduct (axes : List ι) (hCover : ∀ i, i ∈ axes) :
    (axes.map (fun i => vacuumProjection (A i))).prod = projector (D.V 0) :=
  singleVacuum_list_eq D _ (fun i =>
    singlePlane_vacuumProjection (A i) B U ht D (hD i) (hQ i) (hP i)) axes hCover

/-- In a duplicate-free enumeration, each level change meets its own
axis at zero and leaves the levels of the other axes intact. -/
theorem singlePlane_changeProduct (a : ι → ℕ) (R : ι → Op x.H)
    (hR : ∀ i (u : (A i).spectator.E),
      R i ((A i).includeGround u) = ((A i).columns B U ht).V (fun _ => a i) u)
    (axes : List ι) (hAxes : axes.Nodup) (hCover : ∀ i, i ∈ axes) (v : D.rem.E) :
    ((axes.map R).prod) (D.V 0 v) = D.V a v := by
  rw [singleChange_list_apply D a R (fun i =>
    singlePlane_change (A i) B U ht D (hD i) (hQ i) (hP i) (a i) (R i) (hR i)) axes hAxes v]
  apply congrArg (fun b : ι → ℕ => D.V b v)
  funext j
  exact ite_eq_left (hCover j)

end QG.Scalar.Measurements.Laboratory
