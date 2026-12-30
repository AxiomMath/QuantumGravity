import QG.Scalar.Integration.LocalTests.RegisteredVisibleSum
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent
import QG.Scalar.Integration.LocalTests.RegisteredVisibleResidual

/-! Mixed thresholds in the hidden comparison, `sp:I:qu:outer`. The uncertainty at a
visible bin is confined to a hidden slice. Those slices are disjoint even if the original
cut has a closed edge. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- On each assignment of occupied slots, C is the sum of A on
the visible slots and B on the remaining slots. -/
def ShellAddition (V : Set Space3) (A B C : ShellObservable ℝ) : Prop :=
  ∀ {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n),
    (∀ j, k (e (Sum.inl j)) ∈ Vᶜ) → (∀ j, k (e (Sum.inr j)) ∈ V) →
    C.value n k = A.value a (k ∘ e ∘ Sum.inl) + B.value b (k ∘ e ∘ Sum.inr)

variable {S : Set ℝ} {c : Constants} {V : Set Space3} {A B C : ShellObservable ℝ}
    {v w : (base c).H.E}

private def below (S : Set ℝ) (x : ℝ) : Set ℝ := {y | x + y ∈ S}

private theorem below_measurable (hS : MeasurableSet S) (x : ℝ) :
    MeasurableSet (below S x) := (measurable_const.add measurable_id) hS

private theorem below_anti (h : IsLowerSet S) : Antitone (below S) :=
  fun _ _ hle _ hy => h (add_le_add hle le_rfl) hy

private theorem disjoint_slices (h : IsLowerSet S) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    Pairwise fun k l : Fin N =>
      Disjoint (below S (k.val * δ) \ below S (((k.val : ℝ) + 1)*δ))
        (below S (l.val * δ) \ below S (((l.val : ℝ) + 1)*δ)) := by
  have sep {k l : Fin N} (hkl : k < l) :
      below S (l.val * δ) ⊆ below S (((k.val : ℝ)+1)*δ) := by
    apply below_anti h
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact_mod_cast Nat.succ_le_of_lt hkl
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro y hy hz
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · exact hy.2 (sep hlt hz.1)
  · exact hz.2 (sep hlt hy.1)

/-- The passed part is a product. The uncertain part remains under
the original total projection until after summing the bins. -/
private theorem project_bin (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (hadd : ShellAddition V A B C)
    (hS : MeasurableSet S) (h : IsLowerSet S)
    {I : Set ℝ} (hI : MeasurableSet I) {l u : ℝ} (hl : l ≤ u) (hi : I ⊆ Icc l u) :
    let P : Op (base c).H := (C.spectral completedSectors).P S
    let vi := inRegion_project hv A hI
    P (join hV vi hw) = join hV vi (inRegion_project hw B (below_measurable hS u)) +
      P (join hV vi (inRegion_project hw B
        ((below_measurable hS l).diff (below_measurable hS u)))) := by
  intro P vi
  have hu := below_measurable hS u
  have hl' := below_measurable hS l
  have hPass := join_project_fix hV hv hw A B C hI hu hS (by
    intro a b n e k h₁ h₂ hA hB
    rw [hadd e k h₁ h₂]
    exact h (add_le_add (hi hA).2 le_rfl) hB)
  have hOff := join_project_zero hV hv hw A B C hI hl'.compl hS (by
    intro a b n e k h₁ h₂ hA hB
    rw [hadd e k h₁ h₂]
    exact fun ht => hB (h (add_le_add (hi hA).1 le_rfl) ht))
  rw [join_three hV vi hw B hu hl' (below_anti h hl), map_add, map_add]
  rw [show P (join hV vi (inRegion_project hw B hu)) = _ from hPass,
    show P (join hV vi (inRegion_project hw B hl'.compl)) = 0 from hOff, add_zero]

/-- The zero level may have positive spectral mass. Its threshold
is evaluated exactly, with the endpoint of S. -/
private theorem project_zero_level (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (hadd : ShellAddition V A B C)
    (hS : MeasurableSet S) (h : IsLowerSet S) :
    let v₀ := inRegion_project hv A (measurableSet_singleton (0:ℝ))
    let P : Op (base c).H := (C.spectral completedSectors).P S
    P (join hV v₀ hw) =
      join hV v₀ (inRegion_project hw B (below_measurable hS 0)) := by
  intro v₀ P
  have hm := below_measurable hS 0
  have h₀ := join_project_zero hV hv hw A B C (measurableSet_singleton (0:ℝ)) (hm.diff hm) hS
    (fun _ _ _ _ _ hb => False.elim (hb.2 hb.1))
  have hBin := project_bin hV hv hw hadd hS h (measurableSet_singleton (0:ℝ))
    (le_refl 0) (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩)
  exact hBin.trans ((congrArg (fun x => join hV v₀ (inRegion_project hw B hm) + x) h₀).trans
    (add_zero _))

/-- A visible interval norm and a tail norm bounded by ε give a
uniform error at most 2ε‖w‖, independent of the number of intervals. -/
private theorem join_mesh_bound (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : InRegion (base c) V w) (hadd : ShellAddition V A B C)
    (hA : ∀ n k, 0 ≤ A.value n k) (hS : MeasurableSet S) (h : IsLowerSet S)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 ≤ ε) (N : ℕ)
    (htail : ‖(A.spectral completedSectors).P (Ioi ((N:ℝ)*δ)) v‖ ≤ ε)
    (hmesh : ∀ k : Fin N, ‖(A.spectral completedSectors).P
      (Ioc ((k.val : ℝ)*δ) (((k.val : ℝ)+1)*δ)) v‖ ≤ ε) :
    let P : Op (base c).H := (C.spectral completedSectors).P S
    ‖P (join hV hv hw) -
      (join hV (inRegion_project hv A (measurableSet_singleton (0:ℝ)))
          (inRegion_project hw B (below_measurable hS 0)) +
        ∑ k : Fin N, join hV (inRegion_project hv A
          (S := Ioc ((k.val : ℝ)*δ) (((k.val : ℝ)+1)*δ)) measurableSet_Ioc)
          (inRegion_project hw B (below_measurable hS (((k.val : ℝ)+1)*δ))))‖ ≤
      ε * ‖w‖ + ε * ‖w‖ := by
  intro P
  let l (k : Fin N) := (k.val : ℝ) * δ
  let u (k : Fin N) := ((k.val : ℝ)+1) * δ
  let D (k : Fin N) := below S (l k) \ below S (u k)
  have hD (k : Fin N) : MeasurableSet (D k) :=
    (below_measurable hS (l k)).diff (below_measurable hS (u k))
  let x (k : Fin N) := (A.spectral completedSectors).P (Ioc (l k) (u k)) v
  have hx (k : Fin N) : InRegion (base c) Vᶜ (x k) := inRegion_project hv A measurableSet_Ioc
  let s := ∑ k : Fin N, join hV (hx k) (inRegion_project hw B (hD k))
  let z := join hV (inRegion_project hv A (S := Ioi ((N:ℝ)*δ)) measurableSet_Ioi) hw
  have hs : ‖s‖ ≤ ε * ‖w‖ :=
    join_disjoint_bound hV B D hD (disjoint_slices h hd N) x hx hw he hmesh
  have hz : ‖z‖ ≤ ε * ‖w‖ := (join_norm hV _ hw).trans_le
    (mul_le_mul_of_nonneg_right htail (norm_nonneg w))
  have hbin (k : Fin N) : P (join hV (hx k) hw) =
      join hV (hx k) (inRegion_project hw B (below_measurable hS (u k))) +
      P (join hV (hx k) (inRegion_project hw B (hD k))) :=
    project_bin hV hv hw hadd hS h (I := Ioc (l k) (u k)) measurableSet_Ioc
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le) Ioc_subset_Icc_self
  have hError : ‖P s + P z‖ ≤ ε * ‖w‖ + ε * ‖w‖ :=
    (norm_add_le _ _).trans (add_le_add
      (((fromSpectral (C.spectral completedSectors)).contract hS s).trans hs)
      (((fromSpectral (C.spectral completedSectors)).contract hS z).trans hz))
  have hz' : P (join hV (inRegion_project hv A (measurableSet_singleton (0:ℝ))) hw) =
      join hV (inRegion_project hv A (measurableSet_singleton (0:ℝ)))
        (inRegion_project hw B (below_measurable hS 0)) := project_zero_level hV hv hw hadd hS h
  rw [join_mesh hV hv hw A hA hd N, map_add, map_add, map_sum, hz']
  change ‖_ + (∑ k : Fin N, P (join hV (hx k) hw)) + P z - _‖ ≤ _
  simp_rw [hbin]
  rw [Finset.sum_add_distrib, ← map_sum, ← add_assoc, add_sub_right_comm, add_sub_cancel_left]
  exact hError

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
