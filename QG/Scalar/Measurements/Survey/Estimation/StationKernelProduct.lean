import QG.ScalarModel.Processes

/-! Product estimates for amplified finite kernels in the Euclidean norm. -/

noncomputable section
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The bilinear test for the operator norm with a finite spectator index. -/
def StationFormBound {ι α : Type} [Fintype ι] [Fintype α]
    (X : ι → ι → α → α → ℂ) (C : ℝ) : Prop :=
  ∀ u v : ι → α → ℂ,
    ‖∑ i, ∑ j, ∑ a, ∑ b, conj (u i a) * X i j a b * v j b‖ ≤
      C * Real.sqrt (∑ i, ∑ a, ‖u i a‖^2) * Real.sqrt (∑ j, ∑ b, ‖v j b‖^2)

/-- A kernel maps every finite amplification with the stated norm bound. -/
def StationKernelBound {α β : Type} [Fintype α] [Fintype β]
    (g : α → α → β → β → ℂ) (δ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : ι → ι → β → β → ℂ) {C : ℝ}, 0 ≤ C →
    StationFormBound X C →
    StationFormBound (fun i j a b => ∑ y, ∑ z, X i j y z * g a b y z) (δ*C)

private theorem stationFormBound_sum {ι α : Type} [Fintype ι] [Fintype α]
    (f : (ι × α) → (ι × α) → ℂ) :
    (∑ p, ∑ q, f p q) = ∑ i, ∑ j, ∑ a, ∑ b, f (i,a) (j,b) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem stationFormBound_flat {ι α : Type} [Fintype ι] [Fintype α]
    (X : ι → ι → α → α → ℂ) (C : ℝ) :
    StationFormBound X C ↔ ∀ u v : ι × α → ℂ,
      ‖∑ p : ι × α, ∑ q : ι × α, conj (u p) * X p.1 q.1 p.2 q.2 * v q‖ ≤
        C * Real.sqrt (∑ p, ‖u p‖^2) * Real.sqrt (∑ q, ‖v q‖^2) := by
  constructor
  · intro h u v
    rw [stationFormBound_sum]
    simpa only [Fintype.sum_prod_type] using h (fun i a => u (i,a)) (fun j b => v (j,b))
  · intro h u v
    have hTest := h (fun p => u p.1 p.2) (fun q => v q.1 q.2)
    rw [stationFormBound_sum] at hTest
    simpa only [Fintype.sum_prod_type] using hTest

private theorem stationFormBound_reindex {ι α κ γ : Type}
    [Fintype ι] [Fintype α] [Fintype κ] [Fintype γ]
    (e : κ × γ ≃ ι × α) (X : ι → ι → α → α → ℂ) {C : ℝ} (h : StationFormBound X C) :
    StationFormBound (fun i j a b =>
      X (e (i,a)).1 (e (j,b)).1 (e (i,a)).2 (e (j,b)).2) C := by
  apply (stationFormBound_flat _ _).mpr
  intro u v
  let u' := u ∘ e.symm
  let v' := v ∘ e.symm
  have hu : (∑ p : κ × γ, ‖u p‖^2) = ∑ p : ι × α, ‖u' p‖^2 :=
    Fintype.sum_equiv e _ _ fun p => by simp [u']
  have hv : (∑ q : κ × γ, ‖v q‖^2) = ∑ q : ι × α, ‖v' q‖^2 :=
    Fintype.sum_equiv e _ _ fun q => by simp [v']
  have hForm :
      (∑ p : κ × γ, ∑ q : κ × γ, conj (u p) * X (e p).1 (e q).1 (e p).2 (e q).2 * v q) =
        ∑ p : ι × α, ∑ q : ι × α, conj (u' p) * X p.1 q.1 p.2 q.2 * v' q :=
    Fintype.sum_equiv e _ _ fun p => Fintype.sum_equiv e _ _ fun q => by simp [u', v']
  change ‖∑ p : κ × γ, ∑ q : κ × γ, conj (u p) * X (e p).1 (e q).1 (e p).2 (e q).2 * v q‖ ≤ _
  rw [hForm, hu, hv]
  exact (stationFormBound_flat X C).mp h u' v'

private theorem stationKernelBound_reindex {α β γ η : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
    (e : γ ≃ α) (f : η ≃ β) (g : α → α → β → β → ℂ) {δ : ℝ}
    (hg : StationKernelBound g δ) :
    StationKernelBound (fun a b y z => g (e a) (e b) (f y) (f z)) δ := @(by
  intro ι _ X C hC hX
  let X' := fun (i j : ι) (y z : β) => X i j (f.symm y) (f.symm z)
  have hX' : StationFormBound X' C :=
    stationFormBound_reindex (Equiv.prodCongr (Equiv.refl ι) f.symm) X hX
  let Y (i j : ι) (a b : α) := ∑ y : β, ∑ z : β, X' i j y z * g a b y z
  have hY : StationFormBound Y (δ*C) := @hg ι _ X' C hC hX'
  have hResult : StationFormBound (fun (i j : ι) (a b : γ) =>
      ∑ y : β, ∑ z : β, X' i j y z * g (e a) (e b) y z) (δ*C) :=
    stationFormBound_reindex (Equiv.prodCongr (Equiv.refl ι) e) Y hY
  have hEntry (i j : ι) (a b : γ) :
      (∑ y : η, ∑ z : η, X i j y z * g (e a) (e b) (f y) (f z)) =
        ∑ y : β, ∑ z : β, X' i j y z * g (e a) (e b) y z :=
    Fintype.sum_equiv f _ _ fun y => Fintype.sum_equiv f _ _ fun z => by simp [X']
  rw [funext fun i => funext fun j => funext fun a => funext fun b => hEntry i j a b]
  exact hResult)

private theorem stationKernelPair {α β γ η : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
    (g : α → α → β → β → ℂ) (h : γ → γ → η → η → ℂ)
    {δ ε : ℝ} (hε : 0 ≤ ε) (hg : StationKernelBound g δ) (hh : StationKernelBound h ε) :
    StationKernelBound (fun (a b : α × γ) (y z : β × η) =>
      g a.1 b.1 y.1 z.1 * h a.2 b.2 y.2 z.2) (δ*ε) := @(by
  intro ι _ X C hC hX
  let X' (i j : ι × β) (y z : η) := X i.1 j.1 (i.2,y) (j.2,z)
  have hX' : StationFormBound X' C := stationFormBound_reindex (Equiv.prodAssoc ι β η) X hX
  let Y (i j : ι × β) (a b : γ) := ∑ y, ∑ z, X' i j y z * h a b y z
  have hY : StationFormBound Y (ε*C) := @hh (ι × β) _ X' C hC hX'
  let Y' (i j : ι × γ) (y z : β) := Y (i.1,y) (j.1,z) i.2 j.2
  let swap := (Equiv.prodAssoc ι γ β).trans
    ((Equiv.prodCongr (Equiv.refl ι) (Equiv.prodComm γ β)).trans (Equiv.prodAssoc ι β γ).symm)
  have hY' : StationFormBound Y' (ε*C) := stationFormBound_reindex swap Y hY
  let Z (i j : ι × γ) (a b : α) := ∑ y : β, ∑ z : β, Y' i j y z * g a b y z
  have hZ : StationFormBound Z (δ*(ε*C)) := @hg (ι × γ) _ Y' (ε*C) (mul_nonneg hε hC) hY'
  let join := (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodComm α γ)).trans (Equiv.prodAssoc ι γ α).symm
  have hJoined : StationFormBound (fun (i j : ι) (a b : α × γ) =>
      ∑ y : β, ∑ z : β, (∑ u : η, ∑ v : η, X i j (y,u) (z,v) * h a.2 b.2 u v) * g a.1 b.1 y z)
      (δ*(ε*C)) := stationFormBound_reindex join Z hZ
  have hEntry (i j : ι) (a b : α × γ) :
      (∑ y : β × η, ∑ z : β × η, X i j y z * (g a.1 b.1 y.1 z.1 * h a.2 b.2 y.2 z.2)) =
        ∑ y : β, ∑ z : β, (∑ u : η, ∑ v : η, X i j (y,u) (z,v) * h a.2 b.2 u v) *
          g a.1 b.1 y z := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [funext fun i => funext fun j => funext fun a => funext fun b => hEntry i j a b, mul_assoc]
  exact hJoined)

/-- Independent kernels multiply their amplified bounds over a finite band family. -/
theorem stationKernelProduct {α β : Type} [Fintype α] [Fintype β] {s : ℕ}
    (g : Fin s → α → α → β → β → ℂ) (d : Fin s → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hg : ∀ j, StationKernelBound (g j) (d j)) :
    StationKernelBound (fun (a b : Fin s → α) (y z : Fin s → β) =>
      ∏ j, g j (a j) (b j) (y j) (z j)) (∏ j, d j) := @(by
  induction s with
  | zero =>
    simp only [Fin.prod_univ_zero]
    intro ι _ X C hC hX
    let e : (Fin 0 → α) ≃ (Fin 0 → β) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => Fin.elim0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    have hEntry (i j : ι) (a b : Fin 0 → α) :
        (∑ y : Fin 0 → β, ∑ z : Fin 0 → β, X i j y z * 1) = X i j (e a) (e b) := by
      rw [Fintype.sum_subsingleton _ (e a), Fintype.sum_subsingleton _ (e b), mul_one]
    rw [funext fun i => funext fun j => funext fun a => funext fun b => hEntry i j a b, one_mul]
    exact stationFormBound_reindex (Equiv.prodCongr (Equiv.refl ι) e) X hX
  | succ s ih =>
    let tail (a b : Fin s → α) (y z : Fin s → β) :=
      ∏ j : Fin s, g j.succ (a j) (b j) (y j) (z j)
    have hTail : StationKernelBound tail (∏ j : Fin s, d j.succ) := @(by
      intro ι inst X C hC hX
      exact @ih (fun j => g j.succ) (fun j => d j.succ) (fun j => hd j.succ)
        (fun j => hg j.succ) ι inst X C hC hX)
    have hTailNonneg : 0 ≤ ∏ j : Fin s, d j.succ := Finset.prod_nonneg fun j _ => hd j.succ
    let pair (a b : α × (Fin s → α)) (y z : β × (Fin s → β)) :=
      g 0 a.1 b.1 y.1 z.1 * tail a.2 b.2 y.2 z.2
    have hPair : StationKernelBound pair (d 0 * ∏ j : Fin s, d j.succ) := @(by
      intro ι inst X C hC hX
      exact @stationKernelPair α β (Fin s → α) (Fin s → β) _ _ _ _ (g 0) tail
        (d 0) (∏ j : Fin s, d j.succ) hTailNonneg (hg 0) hTail ι inst X C hC hX)
    have hStep : StationKernelBound (fun (a b : Fin (s+1) → α) (y z : Fin (s+1) → β) =>
        g 0 (a 0) (b 0) (y 0) (z 0) * ∏ j : Fin s, g j.succ (a j.succ) (b j.succ) (y j.succ) (z j.succ))
          (d 0 * ∏ j : Fin s, d j.succ) := @(by
      intro ι inst X C hC hX
      exact @stationKernelBound_reindex (α × (Fin s → α)) (β × (Fin s → β))
        (Fin (s+1) → α) (Fin (s+1) → β) _ _ _ _
        (Fin.consEquiv (fun _ : Fin (s+1) => α)).symm
        (Fin.consEquiv (fun _ : Fin (s+1) => β)).symm pair _ hPair ι inst X C hC hX)
    intro ι inst X C hC hX
    simpa only [Fin.prod_univ_succ] using @hStep ι inst X C hC hX)

end QG.Scalar.Measurements.Stations
