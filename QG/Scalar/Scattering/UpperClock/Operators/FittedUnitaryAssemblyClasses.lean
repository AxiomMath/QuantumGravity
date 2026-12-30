import QG.Scalar.Integration.SlowRows.RegisteredUpperFit
import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

/-! The physical small-leg classes give mutually orthogonal projections and
a pointwise Hilbert resolution. Refining a cell by these classes and adjoining
the exterior gives a resolution on the full fitted space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock QG.Scalar.Integration

open private smallLegCount countClass countClass_measurable countClass_perm countProjection
  projection_mul projection_absorb_right from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private fixedSubspace fixedSubspaces_orthogonal mem_fixedSubspace projection_norm_sq_summable
  from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

private theorem hasSum_of_complete_projections {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hP : ∀ i, CellFrame.IsProjection (P i)) (hApart : ∀ i j, i ≠ j → P i * P j = 0)
    (hTotal : ∀ v : H.E, (∀ i, P i v = 0) → v = 0) (v : H.E) :
    HasSum (fun i => P i v) v := by
  have hI (i : ι) (u : H.E) : P i (P i u) = P i u := DFunLike.congr_fun (hP i).2 u
  have hD ⦃i j : ι⦄ (h : i ≠ j) (u : H.E) : P i (P j u) = 0 := DFunLike.congr_fun (hApart i j h) u
  have hA (i : ι) : (P i).adjoint = P i := (hP i).1.star_eq
  let z (i : ι) : fixedSubspace (P i) := ⟨P i v, (mem_fixedSubspace _ _).mpr (hI i v)⟩
  have hOrtho := fixedSubspaces_orthogonal P hA hD
  have hs : Summable (fun i => P i v) :=
    (hOrtho.summable_iff_norm_sq_summable z).mpr (projection_norm_sq_summable P hA hI hD v)
  have hi (i : ι) : P i (∑' j, P j v) = P i v := by
    have hsingle : HasSum (fun j => P i (P j v)) (P i (P i v)) :=
      hasSum_single i fun j hj => hD hj.symm v
    exact ((hs.hasSum.mapL (P i)).unique hsingle).trans (hI i v)
  have h : v - ∑' j, P j v = 0 := hTotal _ fun i => by rw [map_sub, hi, sub_self]
  exact Eq.mp (congrArg (HasSum (fun i => P i v)) (sub_eq_zero.mp h).symm) hs.hasSum

variable {c : Constants} (x : Realized c) {M : RadialDelay.UpperMesh}

private theorem upperCountClass_wave (B : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ)
    (n : ℕ) (v : x.H.E) :
    x.F.wave n (upperCountClass x B j m v) =ᵐ[volume] fun k =>
      if k ∈ countClass c (B.d j) m n then x.F.wave n v k else 0 :=
  CellRegion.shellSetProjection_wave x _ _ _ n v

private theorem countClass_label_eq {b : ℝ} {n : ℕ} {k : Shell n} {m : Option ℕ}
    (h : k ∈ countClass c b m n) :
    (if (smallLegCount c b k : ℝ) ≤ b^8 then none else some (smallLegCount c b k)) = m := by
  cases m with
  | none => exact ite_eq_left h
  | some m =>
    have hm : b^8 < (m : ℝ) ∧ smallLegCount c b k = m := h
    rw [hm.2, ite_eq_right hm.1.not_ge]

private theorem countClass_label_exists (b : ℝ) {n : ℕ} (k : Shell n) :
    ∃ m, k ∈ countClass c b m n := by
  by_cases h : (smallLegCount c b k : ℝ) ≤ b^8
  · exact ⟨none, h⟩
  · exact ⟨some (smallLegCount c b k), lt_of_not_ge h, rfl⟩

/-- Two different small-leg classes at the same cell have disjoint ranges. -/
theorem upperCountClass_mul_eq_zero (B : CellReserve.Blocks M) (j : ℕ)
    {m l : Option ℕ} (h : m ≠ l) :
    upperCountClass x B j m * upperCountClass x B j l = 0 := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  filter_upwards [upperCountClass_wave x B j m n (upperCountClass x B j l v),
    upperCountClass_wave x B j l n v, Fields.wave_zero S n] with k h₁ h₂ h₀
  change x.F.wave n (upperCountClass x B j m (upperCountClass x B j l v)) k = _
  change x.F.wave n 0 k = 0 at h₀
  rw [zero_apply, h₁, h₂, h₀]
  by_cases hm : k ∈ countClass c (B.d j) m n
  · have hl : k ∉ countClass c (B.d j) l n :=
      fun hl => h ((countClass_label_eq hm).symm.trans (countClass_label_eq hl))
    simp only [ite_eq_left hm, ite_eq_right hl]
  · exact ite_eq_right hm

/-- The small-leg classes resolve the identity on the Fock Hilbert space. -/
theorem upperCountClass_hasSum (B : CellReserve.Blocks M) (j : ℕ) (v : x.H.E) :
    HasSum (fun m => upperCountClass x B j m v) v := by
  apply hasSum_of_complete_projections _ (countProjection x B j)
    (fun _ _ h => upperCountClass_mul_eq_zero x B j h) _ v
  intro u hu
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hMask (m : Option ℕ) :
      ∀ᵐ k ∂volume, (if k ∈ countClass c (B.d j) m n then x.F.wave n u k else 0) = 0 := by
    filter_upwards [upperCountClass_wave x B j m n u, Fields.wave_zero S n] with k h₁ h₀
    rw [hu m] at h₁
    exact h₁.symm.trans h₀
  filter_upwards [ae_all_iff.mpr hMask, Fields.wave_zero S n] with k hk hz
  obtain ⟨m, hm⟩ := countClass_label_exists (c := c) (B.d j) k
  change x.F.wave n 0 k = 0 at hz
  exact (by simpa only [ite_eq_left hm] using hk m : x.F.wave n u k = 0).trans hz.symm

/-- A singleton count index below the threshold describes the empty class. -/
theorem upperCountClass_eq_zero_of_not_valid (B : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ)
    (h : ¬m.elim True (fun n => (B.d j)^8 < (n : ℝ))) :
    upperCountClass x B j m = 0 := by
  cases m with
  | none => exact (h trivial).elim
  | some m =>
    ext v : 1
    apply wave_extensionality x.F
    intro n
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    filter_upwards [upperCountClass_wave x B j (some m) n v, Fields.wave_zero S n] with k hk h₀
    have hEmpty : k ∉ countClass c (B.d j) (some m) n := fun hk' => h hk'.1
    exact hk.trans ((ite_eq_right hEmpty).trans h₀.symm)

private def refinedCellProjection {H : Hilbert} (X : Op H) (P : ℕ → Op H)
    (Q : ℕ → Option ℕ → Op H) : Option (ℕ × Option ℕ) → Op H
  | none => 1 - X
  | some i => X * Q i.1 i.2 * P i.1

private theorem refinedCellProjection_resolution {H : Hilbert} (X : Op H)
    (P : ℕ → Op H) (Q : ℕ → Option ℕ → Op H)
    (hX : CellFrame.IsProjection X) (hP : ∀ j, CellFrame.IsProjection (P j))
    (hQ : ∀ j m, CellFrame.IsProjection (Q j m))
    (hXP : ∀ j, Commute X (P j)) (hXQ : ∀ j m, Commute X (Q j m))
    (hQP : ∀ j m, Commute (Q j m) (P j))
    (hPApart : ∀ i j, i ≠ j → P i * P j = 0)
    (hQApart : ∀ j m l, m ≠ l → Q j m * Q j l = 0)
    (hPSum : ∀ v, HasSum (fun j => (X * P j) v) (X v))
    (hQSum : ∀ j v, HasSum (fun m => Q j m v) v) :
    let Z := refinedCellProjection X P Q
    (∀ i, IsStarProjection (Z i)) ∧
      (∀ i j, i ≠ j → Z i * Z j = 0) ∧
      (∀ v, HasSum (fun i => Z i v) v) := by
  intro Z
  have hProj : ∀ i, CellFrame.IsProjection (Z i) := by
    intro i
    cases i with
    | none =>
      have h : IsStarProjection X := ⟨hX.2, hX.1⟩
      exact ⟨h.one_sub.isSelfAdjoint, h.one_sub.isIdempotentElem.eq⟩
    | some i =>
      exact projection_mul (projection_mul hX (hQ i.1 i.2) (hXQ i.1 i.2)) (hP i.1)
        ((hXP i.1).mul_left (hQP i.1 i.2))
  have hXfix (i : ℕ × Option ℕ) : X * Z (some i) = Z (some i) := by
    change X * (X * Q i.1 i.2 * P i.1) = X * Q i.1 i.2 * P i.1
    rw [← mul_assoc, ← mul_assoc, hX.2]
  have hPfix (i : ℕ × Option ℕ) : P i.1 * Z (some i) = Z (some i) := by
    change P i.1 * (X * Q i.1 i.2 * P i.1) = X * Q i.1 i.2 * P i.1
    rw [← mul_assoc, ← ((hXP i.1).mul_left (hQP i.1 i.2)).eq, mul_assoc, (hP i.1).2]
  have hQfix (i : ℕ × Option ℕ) : Q i.1 i.2 * Z (some i) = Z (some i) := by
    change Q i.1 i.2 * (X * Q i.1 i.2 * P i.1) = X * Q i.1 i.2 * P i.1
    rw [← mul_assoc, ← mul_assoc, ← (hXQ i.1 i.2).eq, mul_assoc X, (hQ i.1 i.2).2]
  have hExterior (i : ℕ × Option ℕ) : Z none * Z (some i) = 0 := by
    change (1 - X) * Z (some i) = 0
    rw [sub_mul, one_mul, hXfix, sub_self]
  have hApart : ∀ i j, i ≠ j → Z i * Z j = 0 := by
    intro i j hij
    rcases i with (_ | i) <;> rcases j with (_ | j)
    · exact (hij rfl).elim
    · exact hExterior j
    · simpa only [star_mul, (hProj _).1.star_eq, star_zero] using congrArg star (hExterior i)
    · by_cases h : i.1 = j.1
      · have h' : i.2 ≠ j.2 := fun h₂ => hij (congrArg some (Prod.ext h h₂))
        calc
          _ = (Z (some i) * Q i.1 i.2) * (Q j.1 j.2 * Z (some j)) := by
            rw [projection_absorb_right (hQ i.1 i.2) (hProj _) (hQfix i), hQfix]
          _ = Z (some i) * (Q i.1 i.2 * Q j.1 j.2) * Z (some j) := by simp only [mul_assoc]
          _ = 0 := by rw [← h, hQApart _ _ _ h', mul_zero, zero_mul]
      · calc
          _ = (Z (some i) * P i.1) * (P j.1 * Z (some j)) := by
            rw [projection_absorb_right (hP i.1) (hProj _) (hPfix i), hPfix]
          _ = Z (some i) * (P i.1 * P j.1) * Z (some j) := by simp only [mul_assoc]
          _ = 0 := by rw [hPApart _ _ h, mul_zero, zero_mul]
  refine ⟨fun i => ⟨(hProj i).2, (hProj i).1⟩, hApart, ?_⟩
  apply hasSum_of_complete_projections Z hProj hApart
  intro v hv
  have hCell (j : ℕ) : (X * P j) v = 0 := by
    have hi (m : Option ℕ) : Q j m ((X * P j) v) = 0 := by
      have h := hv (some (j, m))
      change (X * Q j m * P j) v = 0 at h
      rwa [(hXQ j m).eq, mul_assoc] at h
    exact ((hQSum j ((X * P j) v)).congr_fun fun m => (hi m).symm).unique hasSum_zero
  have hzero : X v = 0 := ((hPSum v).congr_fun fun j => (hCell j).symm).unique hasSum_zero
  have he := hv none
  change (1-X) v = 0 at he
  rwa [sub_apply, one_apply_eq_self, hzero, sub_zero] at he

end QG.Scalar.Scattering
