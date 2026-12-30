import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditive
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowNumberExt

/-! The raw upward shell increases the particle count in its enlarged annulus by one. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Scalar.Fields

open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Low annular count projections intertwine the upward shell with the threshold shifted by one. -/
theorem broad_raw_count_shift {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (a : ℝ) :
    let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
    (N.P (Iic (a+1))).comp U = U.comp (N.P (Iic a)) := by
  intro Nband
  let ann := wickVertexDyadic_annulus s ℓ
  have hAnn : MeasurableSet ann := wickVertexDyadic_annulus_measurable s ℓ
  let w (k : Space3) : ℝ := if k ∈ ann then 0 else 1
  have hw : Measurable w := measurable_const.ite hAnn measurable_const
  let A := relativeEntry_countBandNumber ann hAnn
  let B := sharpAdditiveObservable w hw
  let E := B.spectral S
  let Q := countNumberSector S
  have hDisjoint : Disjoint {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} {k | w k ≠ 0} :=
    Set.disjoint_left.mpr fun k hk hNZ => hNZ (ite_eq_left (show k ∈ ann from hk))
  have hSum (n : ℕ) (k : Shell n) : A.value n k + B.value n k = (n : ℝ) := by
    change (∑ i : Fin n, if k i ∈ ann then (1:ℝ) else 0) +
      (∑ i : Fin n, if k i ∈ ann then (0:ℝ) else 1) = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, (1:ℝ) := Finset.sum_congr rfl fun i _ => by
        by_cases hi : k i ∈ ann <;> simp [hi]
      _ = _ := by simp
  have hSector (n : ℕ) (b : ℝ) (v : H.E) :
      Nband.P (Iic b) (Q n v) = E.P (Ici ((n:ℝ)-b)) (Q n v) := by
    apply S.ext
    intro m
    filter_upwards [A.spectral_event S (Iic b) measurableSet_Iic m (Q n v),
      B.spectral_event S (Ici ((n:ℝ)-b)) measurableSet_Ici m (Q n v),
      ShellObservable.number.spectral_event S {(n:ℝ)} (measurableSet_singleton _) m v]
      with k hA hB hQ
    change S.wave m ((A.spectral S).P (Iic b) (Q n v)) k =
      S.wave m (E.P (Ici ((n:ℝ)-b)) (Q n v)) k
    change S.wave m (Q n v) k =
      (if ShellObservable.number.value m k ∈ ({(n : ℝ)} : Set ℝ) then S.wave m v k else 0) at hQ
    rw [hA, hB]
    by_cases hm : m = n
    · subst m
      have hMem : A.value n k ∈ Iic b ↔ B.value n k ∈ Ici ((n:ℝ)-b) := by
        change A.value n k ≤ b ↔ (n:ℝ)-b ≤ B.value n k
        constructor <;> intro h <;> linarith [hSum n k]
      by_cases hInside : B.value n k ∈ Ici ((n : ℝ) - b) <;> simp [hMem, hInside]
    · have hOut : ShellObservable.number.value m k ∉ ({(n:ℝ)} : Set ℝ) := by
        intro h
        have hCast : (m:ℝ) = (n:ℝ) := mem_singleton_iff.mp h
        exact hm (by exact_mod_cast hCast)
      simp only [hQ, ite_eq_right hOut, ite_self]
  have hCommNumber (n : ℕ) (b : ℝ) (v : H.E) :
      E.P (Ici b) (Q n v) = Q n (E.P (Ici b) v) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S B ShellObservable.number
      measurableSet_Ici (measurableSet_singleton (n:ℝ))) v
  have hNonadjacent {n m : ℕ} (hn : n ≠ m+1) (u v : H.E) :
      ⟪Q n u, U (Q m v)⟫_ℂ = 0 := by
    rw [hU, wickVertexDyadic_windowForm_number, dite_eq_right]
    rintro ⟨k, hk₁, hk₂⟩
    exact hn (by omega)
  apply sub_eq_zero.mp
  apply wickVertexDyadic_numberExt S
  intro n m
  ext v
  apply ext_inner_left ℂ
  intro u
  simp only [ContinuousLinearMap.comp_apply, sub_apply, zero_apply, inner_zero_right]
  rw [← (Q n).adjoint_inner_left, countNumberSector_adjoint, inner_sub_right]
  apply sub_eq_zero.mpr
  rw [← (Nband.P (Iic (a+1))).adjoint_inner_left, (Nband.symm _ measurableSet_Iic).adjoint_eq,
    hSector n, hSector m]
  by_cases hn : n = m+1
  · have hThreshold : (n:ℝ)-(a+1) = (m:ℝ)-a := by
      rw [hn, Nat.cast_add, Nat.cast_one]
      ring
    rw [hThreshold]
    let P := E.P (Ici ((m:ℝ)-a))
    have hComm : U.comp P = P.comp U :=
      colour_rawShell_additive_event C c R ρ hs hℓ I hI S cap F D U hU hw hDisjoint measurableSet_Ici
    have hAt : U (P (Q m v)) = P (U (Q m v)) := DFunLike.congr_fun hComm (Q m v)
    have hSelf : P.adjoint = P := E.symm _ measurableSet_Ici
    change ⟪P (Q n u), U (Q m v)⟫_ℂ = ⟪Q n u, U (P (Q m v))⟫_ℂ
    rw [hAt, ← P.adjoint_inner_left, hSelf]
  · rw [hCommNumber n, hCommNumber m, hNonadjacent hn, hNonadjacent hn]

end QG.Scalar.Dynamics.Radiation
