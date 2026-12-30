import QG.Scalar.Scattering.Radial.RadialClipGraphAssembly
import QG.Scalar.Scattering.RadialRegistration

/-! A common clipped number bound passes through disjoint energy windows
and their fixed complement. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open private radialClip_commute_energy fixes_projected_output
  from QG.Scalar.Scattering.Radial.RadialClipGraphAssembly

set_option autoImplicit false

private theorem spectral_partition_parseval {H : Hilbert} (E : Spectrum H) (S : ℕ → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hApart : Pairwise fun i j => Disjoint (S i) (S j))
    (hCover : (⋃ i, S i) = univ) (v : H.E) :
    HasSum (fun i => ‖E.P (S i) v‖ ^ 2) (‖v‖ ^ 2) := by
  have hv : HasSum (fun i => E.P (S i) v) v := by
    simpa only [hCover, E.unit, one_apply_eq_self] using E.add S hS hApart v
  let T := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hProj (i : ℕ) : T (E.P (S i) v) = ‖E.P (S i) v‖ ^ 2 := by
    let P := E.P (S i)
    have hIdem : P (P v) = P v := by
      change (P * P) v = P v
      rw [show P * P = P by rw [← E.inter _ _ (hS i) (hS i), inter_self]]
    change (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    calc
      ⟪v, P v⟫_ℂ = ⟪v, P (P v)⟫_ℂ := by rw [hIdem]
      _ = ⟪P v, P v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (E.symm _ (hS i)).adjoint_eq]
  simpa only [hProj, show T v = ‖v‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm]
    using hv.mapL T

private theorem project_unitary_of_inverse_on {H : Hilbert} {P : Op H}
    (hSelf : P.adjoint = P) (Q A : Unitary H H)
    (hInv : ∀ v, Q.symm (P v) = A.symm (P v)) (v : H.E) : P (Q v) = P (A v) := by
  apply ext_inner_left ℂ
  intro z
  calc
    ⟪z, P (Q v)⟫_ℂ = ⟪P z, Q v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hSelf]
    _ = ⟪Q.symm (P z), v⟫_ℂ := by
      rw [← Q.inner_map_map (Q.symm (P z)) v, Q.apply_symm_apply]
    _ = ⟪A.symm (P z), v⟫_ℂ := by rw [hInv]
    _ = ⟪P z, A v⟫_ℂ := by
      rw [← A.inner_map_map (A.symm (P z)) v, A.apply_symm_apply]
    _ = ⟪z, P (A v)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hSelf]

/-- The exact installed unitary and its inverse inherit the same clipped
number bound as the local actions on their own energy windows. -/
theorem radialClip_partition_bound (c : Constants) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary completedHilbert completedHilbert)
    (A : ℕ → Unitary completedHilbert completedHilbert)
    (hReduce : ∀ j (v : completedHilbert.E),
      (base c).F.energy.P (J j) (A j v) = A j ((base c).F.energy.P (J j) v))
    (hOn : ∀ j (v : completedHilbert.E),
      Q ((base c).F.energy.P (J j) v) = A j ((base c).F.energy.P (J j) v))
    (hOff : ∀ v : completedHilbert.E,
      Q ((base c).F.energy.P (⋃ j, J j)ᶜ v) = (base c).F.energy.P (⋃ j, J j)ᶜ v)
    {K : ℝ} (hK : 1 ≤ K) (r : ℕ)
    (hClip : ∀ (j L : ℕ) (v : completedHilbert.E),
      let W := radialClip (radialNumber (base c)) 0 L r
      ‖W (A j v)‖ ≤ K * ‖W v‖ ∧ ‖W ((A j).symm v)‖ ≤ K * ‖W v‖) :
    ∀ (L : ℕ) (v : completedHilbert.E),
      let W := radialClip (radialNumber (base c)) 0 L r
      ‖W (Q v)‖ ≤ K * ‖W v‖ ∧ ‖W (Q.symm v)‖ ≤ K * ‖W v‖ := by
  let x := base c
  let E : Spectrum completedHilbert := x.F.energy
  let R := (⋃ j, J j)ᶜ
  let P (j : ℕ) : Op completedHilbert := E.P (J j)
  have hR : MeasurableSet R := (MeasurableSet.iUnion hJ).compl
  let S : ℕ → Set ℝ
    | 0 => R
    | j+1 => J j
  have hS (i : ℕ) : MeasurableSet (S i) := by
    cases i with
    | zero => exact hR
    | succ j => exact hJ j
  have hOffApart (j : ℕ) : Disjoint R (J j) :=
    disjoint_left.mpr fun _ hR' hJ' => hR' (mem_iUnion.mpr ⟨j,hJ'⟩)
  have hSApart : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j => exact hOffApart j
    | succ i =>
      cases j with
      | zero => exact (hOffApart i).symm
      | succ j => exact hApart (fun h => hij (congrArg Nat.succ h))
  have hCover : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro e
    by_cases he : e ∈ ⋃ j, J j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨j+1,hj⟩
    · exact mem_iUnion.mpr ⟨0,he⟩
  have hAdj (j : ℕ) : (P j).adjoint = P j := (E.symm _ (hJ j)).adjoint_eq
  have hInvReduce (j : ℕ) (v : completedHilbert.E) :
      P j ((A j).symm v) = (A j).symm (P j v) := by
    apply (A j).injective
    exact ((hReduce j ((A j).symm v)).symm.trans
      (congrArg (P j) ((A j).apply_symm_apply v))).trans
        ((A j).apply_symm_apply (P j v)).symm
  have hInvOn (j : ℕ) (v : completedHilbert.E) :
      Q.symm (P j v) = (A j).symm (P j v) := by
    apply Q.injective
    calc
      Q (Q.symm (P j v)) = P j v := Q.apply_symm_apply _
      _ = A j (P j ((A j).symm v)) :=
        (congrArg (P j) ((A j).apply_symm_apply v)).symm.trans (hReduce j ((A j).symm v))
      _ = Q (P j ((A j).symm v)) := (hOn j ((A j).symm v)).symm
      _ = Q ((A j).symm (P j v)) := congrArg Q (hInvReduce j v)
  have hInvOff (v : completedHilbert.E) : Q.symm (E.P R v) = E.P R v := by
    apply Q.injective
    exact (Q.apply_symm_apply _).trans (hOff v).symm
  have hOutput (j : ℕ) (v : completedHilbert.E) : P j (Q v) = A j (P j v) :=
    (project_unitary_of_inverse_on (hAdj j) Q (A j) (hInvOn j) v).trans (hReduce j v)
  have hInvOutput (j : ℕ) (v : completedHilbert.E) :
      P j (Q.symm v) = (A j).symm (P j v) :=
    (project_unitary_of_inverse_on (hAdj j) Q.symm (A j).symm (hOn j) v).trans (hInvReduce j v)
  intro L v
  let W : Op completedHilbert := radialClip (radialNumber x) 0 L r
  have hW (i : ℕ) (w : completedHilbert.E) : E.P (S i) (W w) = W (E.P (S i) w) :=
    DFunLike.congr_fun (radialClip_commute_energy x (hS i) L r).eq w
  have hGlobal (U : Unitary completedHilbert completedHilbert)
      (B : ℕ → Unitary completedHilbert completedHilbert)
      (hU : ∀ j w, P j (U w) = B j (P j w))
      (hFixed : ∀ w, U (E.P R w) = E.P R w)
      (hB : ∀ j w, ‖W (B j w)‖ ≤ K * ‖W w‖) :
      ‖W (U v)‖ ≤ K * ‖W v‖ := by
    have hPiece (i : ℕ) : ‖E.P (S i) (W (U v))‖ ≤ K * ‖E.P (S i) (W v)‖ := by
      rw [hW i (U v), hW i v]
      cases i with
      | zero =>
        change ‖W (E.P R (U v))‖ ≤ K * ‖W (E.P R v)‖
        have hProj : E.P R (U v) = E.P R v := fixes_projected_output (x := x) U hR hFixed v
        rw [hProj]
        exact le_mul_of_one_le_left (norm_nonneg _) hK
      | succ j =>
        change ‖W (P j (U v))‖ ≤ K * ‖W (P j v)‖
        rw [hU j v]
        exact hB j (P j v)
    have hi := (spectral_partition_parseval E S hS hSApart hCover (W v)).mul_left (K^2)
    have ho := spectral_partition_parseval E S hS hSApart hCover (W (U v))
    have hTerm (i : ℕ) : ‖E.P (S i) (W (U v))‖ ^ 2 ≤ K^2 * ‖E.P (S i) (W v)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hPiece i) 2
    have hSum := ho.summable.tsum_le_tsum hTerm hi.summable
    rw [ho.tsum_eq, hi.tsum_eq, ← mul_pow] at hSum
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _))).mp hSum
  exact ⟨hGlobal Q A hOutput hOff (fun j w => (hClip j L w).1),
    hGlobal Q.symm (fun j => (A j).symm) hInvOutput hInvOff (fun j w => (hClip j L w).2)⟩

end QG.Scalar.Integration.RegisteredSplitting
