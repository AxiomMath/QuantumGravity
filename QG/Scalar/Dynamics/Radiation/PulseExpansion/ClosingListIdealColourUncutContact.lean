import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutLimit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedNumberBand

/-! The uncompressed owning-cell Wick form on the fixed reference prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_energyCuts_tendsto from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem idealColourUncut_inner_of_block (S : Sectors H) {a b : ℕ}
    {A B : Op H}
    (h : (countNumberSector S a).comp (A.comp (countNumberSector S b)) =
      (countNumberSector S a).comp (B.comp (countNumberSector S b)))
    {u v : H.E} (hu : countNumberSector S a u = u) (hv : countNumberSector S b v = v) :
    ⟪u, A v⟫_ℂ = ⟪u, B v⟫_ℂ := by
  have he := DFunLike.congr_fun h v
  change countNumberSector S a (A (countNumberSector S b v)) =
    countNumberSector S a (B (countNumberSector S b v)) at he
  rw [hv] at he
  have hAdj : ∀ y : H.E, ⟪u, countNumberSector S a y⟫_ℂ = ⟪u, y⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_left, countNumberSector_adjoint, hu]
  have hx := congrArg (fun y : H.E => ⟪u, y⟫_ℂ) he
  simpa only [hAdj] using hx

/-- On either orientation of an adjacent pair the fixed-prefix limit has
the exact signed owning-cell contact, followed by the physical symmetry
projection. The form uses the original unrestricted sector waves. -/
theorem idealColourUncut_prefix_contact
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (i : Fin 2) (M : ℕ)
    (T : (((S.fock c.hbar).energy).power 253).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (((S.fock c.hbar).energy).power 253).domain,
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T v)))
    (m : ℕ) :
    ∃ B : ℕ → Op H,
      (∀ n (x y : H.E),
        let K (u v : H.E) := ∫ p, wickVertexShellFramedKernel P c R ρ
          (wickVertexDyadicStageLength (w.J n)) (idealColourCutRadius w n)
          (w.I n) (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m
        ⟪x, B n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) * (K x y + conj (K y x))) ∧
      ∀ {a b : ℕ}, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        ∀ (u : H.E) (v : (((S.fock c.hbar).energy).power 253).domain),
        countNumberSector S a u = u → countNumberSector S b (v : H.E) = (v : H.E) →
        ⟪u, T v⟫_ℂ = ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
          ⟪u, wickVertexDyadic_physicalSymmetry S (B n) (v : H.E)⟫_ℂ := by
  let E := (S.fock c.hbar).energy
  let d (k : ℕ) : ℝ := (2*w.C₁+1)*((k:ℝ)+1)
  let Q (k : ℕ) := E.P (Iic (d k))
  have hC : 0 < 2*w.C₁+1 := by linarith [w.energy, c.quantum]
  have hQ (v : H.E) : Tendsto (fun k => Q k v) atTop (𝓝 v) :=
    wickVertexDyadic_energyCuts_tendsto E hC v
  choose B hB hBlock using fun (k n : ℕ) =>
    idealColourCut_reference_plane P R hρ hρ₀ hρ₁ w S (d k) n m (V k n) (hV k n)
  have hSame (k n : ℕ) : B k n = B 0 n := by
    ext v
    apply ext_inner_left ℂ
    intro u
    exact (hB k n u v).trans (hB 0 n u v).symm
  refine ⟨B 0, hB 0, ?_⟩
  intro a b hab u v hu hv
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  let G (n : ℕ) := wickVertexDyadic_physicalSymmetry S (B 0 n)
  have hForm (k n : ℕ) :
      ⟪u, idealColourCutShell w S n (V k n) (v : H.E)⟫_ℂ =
        ⟪Q k u, G n (Q k (v : H.E))⟫_ℂ := by
    have h := hBlock k n a b hab
    rw [hSame k n] at h
    have hInner := idealColourUncut_inner_of_block S h hu hv
    change ⟪u, idealColourCutShell w S n (V k n) (v : H.E)⟫_ℂ =
      ⟪u, Q k (G n (Q k (v : H.E)))⟫_ℂ at hInner
    have hAdj : (Q k).adjoint = Q k := E.symm _ measurableSet_Iic
    calc
      _ = ⟪u, Q k (G n (Q k (v : H.E)))⟫_ℂ := hInner
      _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
  have hSum (k : ℕ) :
      ⟪u, idealColourCutReferencePrefix w S V i M k (v : H.E)⟫_ℂ =
        ∑ n ∈ J, ⟪Q k u, G n (Q k (v : H.E))⟫_ℂ := by
    unfold idealColourCutReferencePrefix
    simp only [sum_apply, inner_sum, hForm, J]
  have hStrong : Tendsto
      (fun k => ∑ n ∈ J, ⟪Q k u, G n (Q k (v : H.E))⟫_ℂ) atTop
      (𝓝 (∑ n ∈ J, ⟪u, G n (v : H.E)⟫_ℂ)) := by
    apply tendsto_finsetSum
    intro n _
    exact (hQ u).inner ((G n).continuous.tendsto (v : H.E) |>.comp (hQ (v : H.E)))
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (hT v))
    (hStrong.congr fun k => (hSum k).symm)

/-- The same fixed-prefix limit has zero contact on every number pair
outside the physical adjacent band. -/
theorem idealColourUncut_prefix_nonadjacent
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (i : Fin 2) (M : ℕ)
    (T : (((S.fock c.hbar).energy).power 253).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (((S.fock c.hbar).energy).power 253).domain,
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T v)))
    {a b : ℕ} (hab : ¬∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m))
    (u : H.E) (v : (((S.fock c.hbar).energy).power 253).domain)
    (hu : countNumberSector S a u = u) (hv : countNumberSector S b (v : H.E) = (v : H.E)) :
    ⟪u, T v⟫_ℂ = 0 := by
  let d (k : ℕ) := (2*w.C₁+1)*((k:ℝ)+1)
  have hBlock (k n : ℕ) :
      (countNumberSector S a).comp
        ((idealColourCutShell w S n (V k n)).comp (countNumberSector S b)) = 0 :=
    wickVertexDyadic_projectedWindow_nonadjacent P c R ρ (idealColourCutRadius w n)
      (wickVertexDyadicStageLength (w.J n)) (w.I n) S
      (idealColourCutReferenceCap w (d k) n) (idealColourCutReferenceProfile w (d k) n) (d k)
      (w.C₁/idealColourCutRadius w n) (w.C₂/(idealColourCutRadius w n)^2) (V k n) (hV k n) hab
  have hShell (k n : ℕ) : ⟪u, idealColourCutShell w S n (V k n) (v : H.E)⟫_ℂ = 0 := by
    have h : (countNumberSector S a).comp
        ((idealColourCutShell w S n (V k n)).comp (countNumberSector S b)) =
      (countNumberSector S a).comp ((0 : Op H).comp (countNumberSector S b)) := by
      simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] using hBlock k n
    simpa only [zero_apply, inner_zero_right] using
      idealColourUncut_inner_of_block S h hu hv
  have hSum (k : ℕ) : ⟪u, idealColourCutReferencePrefix w S V i M k (v : H.E)⟫_ℂ = 0 := by
    unfold idealColourCutReferencePrefix
    simp only [sum_apply, inner_sum, hShell, Finset.sum_const_zero]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (hT v))
    (tendsto_const_nhds.congr fun k => (hSum k).symm)

end QG.Scalar.Dynamics.Radiation
