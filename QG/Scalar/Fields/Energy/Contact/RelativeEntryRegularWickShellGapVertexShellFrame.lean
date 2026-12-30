import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellCover

/-! The physical cube coefficient uses the same template frame as its three modes. -/

noncomputable section

open Set
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel

open private wickVertexCubeChart_affine
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauCoefficient

private theorem wickVertexShellFrameEntry_smooth (P : WickVertexFramePatch)
    (b : Option Bool) (a : Component) :
    ContDiff ℝ ∞ (fun k => (wickVertexCubePatchFibre P b k a).re) := by
  cases b <;> cases a
  all_goals first
    | exact contDiff_const
    | simpa only [wickVertexCubePatchFibre, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_re] using P.entry_smooth _

/-- The frame contraction in the coefficient uses the same three real
frame components as the modes, evaluated in their unit template cells. -/
def wickVertexShellFrameMultiplier {N : ℕ} (C : WickVertexCubeFamily N)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Fin 3 → Component) (x : Fin 9 → ℝ) : ℝ :=
  let q := wickVertexCubeChart (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) x
  ∏ j, (wickVertexCubePatchFibre (C.patch (i j)) (b j) (wickVertexMomenta q j) (a j)).re

theorem wickVertexShellFrameMultiplier_smooth {N : ℕ} (C : WickVertexCubeFamily N)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Fin 3 → Component) :
    ContDiff ℝ ∞ (wickVertexShellFrameMultiplier C i b a) := by
  let w := fun _ : Fin 3 => 1 / (N : ℝ)
  let z := fun j => (i j).val
  let χ := wickVertexCubeChart w z
  have hχ : ContDiff ℝ ∞ χ := by
    have hEq := funext (wickVertexCubeChart_affine 1 w z)
    simp only [one_smul, one_mul] at hEq
    change ContDiff ℝ ∞ (fun x => wickVertexCubeChart w z x)
    rw [hEq]
    exact contDiff_const.add (ContinuousLinearMap.contDiff _)
  have hf (j : Fin 3) : ContDiff ℝ ∞ (fun x =>
      (wickVertexCubePatchFibre (C.patch (i j)) (b j) (wickVertexMomenta (χ x) j) (a j)).re) := by
    apply (wickVertexShellFrameEntry_smooth _ _ _).comp
    fin_cases j <;> first | exact hχ.fst | exact hχ.snd.fst | exact hχ.snd.snd
  unfold wickVertexShellFrameMultiplier
  simp only [Fin.prod_univ_three]
  exact ((hf 0).mul (hf 1)).mul (hf 2)

/-- The template factor costs one constant through order eighteen,
uniformly over all cube positions, spin and component triples. -/
theorem wickVertexShellFrameMultiplier_jets {N : ℕ} (C : WickVertexCubeFamily N) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
        (b : Fin 3 → Option Bool) (a : Fin 3 → Component),
      ∀ k ≤ 18, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ k (wickVertexShellFrameMultiplier C i b a) x‖ ≤ A := by
  let τ := (Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) ×
    (Fin 3 → Option Bool) × (Fin 3 → Component)
  let X : Set (Fin 9 → ℝ) := univ.pi fun _ => Icc 0 1
  have hX : IsCompact X := isCompact_univ_pi fun _ => isCompact_Icc
  have h (t : τ) := relativeEntry_wickShell_compactJet_bound hX
    (fun x _ => (wickVertexShellFrameMultiplier_smooth C t.1 t.2.1 t.2.2).contDiffAt (x := x)) 18
  choose J hJ hBound using h
  let _ : Fintype τ := inferInstanceAs (Fintype ((Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) ×
    (Fin 3 → Option Bool) × (Fin 3 → Component)))
  refine ⟨1 + ∑ t, J t, le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => (hJ t).trans' zero_le_one), ?_⟩
  intro i b a k hk x hx
  let t : τ := (i,b,a)
  refine (hBound t k hk x (fun j _ => hx j)).trans ?_
  exact (Finset.single_le_sum (fun u _ => zero_le_one.trans (hJ u)) (Finset.mem_univ t)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- At the physical coordinates, the multiplier contracts the original
components with the same rescaled template polarisations as the modes. -/
theorem wickVertexShellFrameMultiplier_physical {N : ℕ} (C : WickVertexCubeFamily N)
    (d : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Fin 3 → Component) (q : WickVertexMomenta) :
    wickVertexShellFrameMultiplier C i b a
      (wickVertexCubeUnitCoordinates (fun j => (2 : ℝ)^d j * (1 / (N : ℝ))) (fun j => (i j).val) q) =
        ∏ j, (wickVertexCubePatchFibre (C.patch (i j)) (b j)
          (((2 : ℝ)^d j)⁻¹ • wickVertexMomenta q j) (a j)).re := by
  unfold wickVertexShellFrameMultiplier
  apply Finset.prod_congr rfl
  intro j _
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hScale : (2 : ℝ)^d j ≠ 0 := by positivity
  have hLeg : (WithLp.toLp 2 (fun k : Axis => (1 / (N : ℝ)) * ((i j).val k +
      ((wickVertexMomenta q j) k / ((2 : ℝ)^d j * (1 / (N : ℝ))) - (i j).val k))) : Space3) =
      ((2 : ℝ)^d j)⁻¹ • wickVertexMomenta q j := by
    ext k
    change (1 / (N : ℝ)) * ((i j).val k +
      ((wickVertexMomenta q j) k / ((2 : ℝ)^d j * (1 / (N : ℝ))) - (i j).val k)) =
      ((2 : ℝ)^d j)⁻¹ * (wickVertexMomenta q j) k
    field_simp [hN.ne', hScale]; ring
  congr 2
  convert hLeg using 1; fin_cases j <;> simp [wickVertexCubeChart, wickVertexCubeUnitCoordinates,
    wickVertexMomenta]

end QG.Scalar.Fields
