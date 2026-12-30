import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedShell
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerIsometry

/-! Momentum and spin layouts obtained from nonzero symmetrized marker coefficients. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel hiding assemble
open QG.ScalarModel.BH
open QG.ScalarModel.Null
open QG.Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.MovingBlockSymmetrization (assemble)
open private oneDate_compose_shell_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerIsometry

namespace QG.Scalar.Binding.PrivateMarkedLayout

variable {b : Radius} (p : Body.Calibration b) (c : Constants) (a : Cell)

/-- The filling shell estimates for any allowed spin string. -/
def base (C τ : ℝ) {n : ℕ} (u : Shell n) (_σu : Spins n) : Prop :=
  (∀ i, frequency c (u i) ∈ Body.filling a.scale) ∧
  |Body.energy c u - MovingFilling.target p a| ≤ a.scale ^ (-1 + 2*τ : ℝ) ∧
  ‖Body.momentum c u‖ ≤ a.scale ^ (-1 + 2*τ : ℝ) ∧
  |Body.charge p true (a.scale * Body.energy c u) - a.mid| ≤ C * a.scale ^ (-5/3 + 2*τ : ℝ) ∧
  Body.charge p true (a.scale * Body.energy c u) ∈ Icc 0 (4*a.scale)

/-- An ordered filling block and an optional secondary marker, with
the parity required after the primary marker is attached. -/
def inner (C τ : ℝ) {n : ℕ} (l : ℕ) (k : Shell (n+l)) (σ : Spins (n+l)) : Prop :=
  (l = 3 ∨ l = 0) ∧
    ∃ (π : Equiv.Perm (Fin (n+l))) (u : Shell n) (w : Shell l) (σu : Spins n) (σw : Spins l),
      k ∘ π = Fin.append u w ∧ σ ∘ π = Fin.append σu σw ∧
      base p c a C τ u σu ∧
      Even ((Finset.univ.filter (fun j => σu j = sc)).card + l + 3) ∧
      (∀ i, Body.secondMarker a.scale (frequency c (w i))) ∧
      (∀ i, σw i = sc) ∧ ‖Body.momentum c w‖ ≤ a.scale ^ (-1 + τ : ℝ)

private theorem assemble_addSlot_support {n : ℕ} {f : Sector n} {g : Sector 3}
    {P : Shell n → Spins n → Prop} {Q : Shell 3 → Spins 3 → Prop}
    (hf : ∀ᵐ k ∂volume, ∀ σ, f k σ ≠ 0 → P k σ)
    (hg : ∀ k σ, g k σ ≠ 0 → Q k σ) :
    ∀ᵐ k ∂volume, ∀ σ, assemble (n := n) (h := 0) (l := 3) (addSlot f g) k σ ≠ 0 →
      ∃ (π : Equiv.Perm (Fin (n+3))) (u : Shell n) (v : Shell 3) (σu : Spins n) (σv : Spins 3),
        k ∘ π = Fin.append u v ∧ σ ∘ π = Fin.append σu σv ∧ P u σu ∧ Q v σv := by
  filter_upwards [oneDate_compose_shell_ae hf] with k hk σ hn
  have hnonzero : ∃ π : Equiv.Perm (Fin (n+3)), addSlot f g (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    exact hn (by simp [assemble, symmetrize, hzero])
  obtain ⟨π, hπ⟩ := hnonzero
  let u : Shell n := fun i => (k ∘ π) (Fin.castAdd 3 i)
  let v : Shell 3 := fun i => (k ∘ π) (Fin.natAdd n i)
  let σu : Spins n := fun i => (σ ∘ π) (Fin.castAdd 3 i)
  let σv : Spins 3 := fun i => (σ ∘ π) (Fin.natAdd n i)
  change f u σu * g v σv ≠ 0 at hπ
  rcases mul_ne_zero_iff.mp hπ with ⟨hfu, hgv⟩
  exact ⟨π, u, v, σu, σv, Fin.append_castAdd_natAdd.symm, Fin.append_castAdd_natAdd.symm,
    hk π σu hfu, hg v σv hgv⟩

/-- A filling with the final scalar parity already correct can carry an empty
secondary block. -/
theorem inner_zero {C τ : ℝ} {n : ℕ} {u : Shell n} {σu : Spins n}
    (hbase : base p c a C τ u σu)
    (hEven : Even ((Finset.univ.filter (fun j => σu j = sc)).card + 0 + 3)) :
    inner p c a C τ (n := n) 0 u σu := by
  refine ⟨Or.inr rfl, Equiv.refl _, u, Fin.elim0, σu, Fin.elim0, ?_, ?_, hbase, hEven,
    fun i => i.elim0, fun i => i.elim0, ?_⟩
  · simp
  · simp
  · have hscale : 0 ≤ a.scale := by
      unfold Cell.scale QG.Canonical.BindingRanges.scale
      positivity
    simpa [Body.momentum] using Real.rpow_nonneg hscale (-1 + τ)

/-- Reading a nonzero secondary attachment gives the filling and scalar
secondary blocks in a common momentum and spin layout. -/
theorem assemble_secondary {C τ : ℝ} {n : ℕ} {f : Sector n} {g : Sector 3}
    (hf : ∀ᵐ k ∂volume, ∀ σ, f k σ ≠ 0 →
      base p c a C τ k σ ∧ Even ((Finset.univ.filter (fun j => σ j = sc)).card + 3 + 3))
    (hg : ∀ k σ, g k σ ≠ 0 → σ = (fun _ => sc) ∧
      ‖Body.momentum c k‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
      ∀ i, Body.secondMarker a.scale (frequency c (k i))) :
    ∀ᵐ k ∂volume, ∀ σ, assemble (n := n) (h := 0) (l := 3) (addSlot f g) k σ ≠ 0 →
      inner p c a C τ (n := n) 3 k σ := by
  filter_upwards [assemble_addSlot_support hf hg] with k hk σ hn
  obtain ⟨π, u, w, σu, σw, hku, hσu, ⟨hbase, hEven⟩, hspin, hwm, hw⟩ := hk σ hn
  exact ⟨Or.inl rfl, π, u, w, σu, σw, hku, hσu, hbase, hEven, hw,
    fun i => congrFun hspin i, hwm⟩

/-- Every leg in the intermediate shell is in the filling or secondary band. -/
theorem inner_support {C τ : ℝ} {n l : ℕ} {k : Shell (n+l)} {σ : Spins (n+l)}
    (h : inner p c a C τ (n := n) l k σ) :
    ∀ i, frequency c (k i) ∈ Body.filling a.scale ∨ Body.secondMarker a.scale (frequency c (k i)) := by
  obtain ⟨_, π, u, w, σu, σw, hku, _, hbase, _, hw, _, _⟩ := h
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  change frequency c ((k ∘ π) j) ∈ Body.filling a.scale ∨
    Body.secondMarker a.scale (frequency c ((k ∘ π) j))
  rw [hku]
  refine Fin.addCases ?left ?right j
  case left =>
    intro t
    exact Or.inl (by simpa only [Fin.append_left] using hbase.1 t)
  case right =>
    intro t
    exact Or.inr (by simpa only [Fin.append_right] using hw t)

private def extendPerm {n r : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+r)) :=
  (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n+r)).permCongr (Equiv.sumCongr ρ (Equiv.refl (Fin r)))

private theorem append_extendPerm {α : Type*} {n r : ℕ} (ρ : Equiv.Perm (Fin n))
    (u : Fin n → α) (v : Fin r → α) :
    Fin.append u v ∘ extendPerm ρ = Fin.append (u ∘ ρ) v := by
  let e := (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n+r))
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    change Fin.append u v (e (Equiv.sumCongr ρ (Equiv.refl (Fin r)) (e.symm (e (.inl j))))) =
      Fin.append (u ∘ ρ) v (e (.inl j))
    simp [e, Fin.append_left]
  | inr j =>
    change Fin.append u v (e (Equiv.sumCongr ρ (Equiv.refl (Fin r)) (e.symm (e (.inr j))))) =
      Fin.append (u ∘ ρ) v (e (.inr j))
    simp [e, Fin.append_right]

/-- A nonzero primary attachment has the full filling, scale-separation,
and price conclusions for either allowed secondary occupation. -/
theorem assemble_primary {C τ : ℝ} {n l : ℕ} {f : Sector (n+l)} {g : Sector 3}
    (hBands : MovingFilling.Bands p a) (hscale : 10 ≤ a.scaleIndex)
    (hτ : 0 < τ) (hτmax : τ ≤ 1/2048) (hC : 3 ≤ C)
    (hf : ∀ᵐ k ∂volume, ∀ σ, f k σ ≠ 0 → inner p c a C τ (n := n) l k σ)
    (hg : ∀ k σ, g k σ ≠ 0 → σ = (fun _ => sc) ∧
      ‖Body.momentum c k‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
      ∀ i, Body.marker a.scale true (frequency c (k i)) ≠ 0) :
    ∀ᵐ k ∂volume, ∀ σ, assemble (n := n+l) (h := 0) (l := 3) (addSlot f g) k σ ≠ 0 →
      PrivateMarkedShell.conclusions p c a C τ k σ := by
  filter_upwards [assemble_addSlot_support hf hg] with k hk σ hn
  obtain ⟨π, t, v, σt, σv, hkt, hσt, hinner, hspin, hvm, hv⟩ := hk σ hn
  obtain ⟨hl, ρ, u, w, σu, σw, htu, hσu, hbase, hEven, hw, hσw, hwm⟩ := hinner
  obtain ⟨hu, henergy, hum, hprice, hguard⟩ := hbase
  let ξ := (extendPerm (r := 3) ρ).trans π
  have hku : k ∘ ξ = Fin.append (Fin.append u w) v := by
    change (k ∘ π) ∘ extendPerm ρ = _
    rw [hkt, append_extendPerm, htu]
  have hσk : σ ∘ ξ = Fin.append (Fin.append σu σw) σv := by
    change (σ ∘ π) ∘ extendPerm ρ = _
    rw [hσt, append_extendPerm, hσu]
  exact PrivateMarkedShell.of_append_perm p c a ξ hku hσk hBands hscale hτ hτmax hC hl
    hu henergy hum hEven hw hv hσw (fun i => congrFun hspin i) hwm hvm hprice hguard


end QG.Scalar.Binding.PrivateMarkedLayout
