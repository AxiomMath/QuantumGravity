import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateScaleApart
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMesh
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

/-! Pointwise reads of a filling shell with the physical primary and optional secondary markers. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Binding.PrivateMarkedShell

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BodyPlacement (bandMomentum bandLegs)
open private markerCentre from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private primary secondary primary_eq secondary_bounds boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {b : Radius} (p : Body.Calibration b) (c : Constants) (a : Cell)

/-- The canonical moving-row filling test, the cross-scale shell pattern, and the price guard. -/
def conclusions (C τ : ℝ) {m : ℕ} (k : Shell m) (σ : Spins m) : Prop :=
  let D := Body.bandSum c k (Body.filling a.scale)
  ((|D - MovingFilling.target p a| ≤ a.scale ^ (-1 + 2*τ : ℝ) ∧
    ‖bandMomentum c k (Body.filling a.scale)‖ ≤ a.scale ^ (-1 + 2*τ : ℝ) ∧
    ‖bandMomentum c k (primary a.scale)‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
    ‖bandMomentum c k (secondary a.scale)‖ ≤ a.scale ^ (-1 + τ : ℝ) ∧
    ‖Body.momentum c k‖ ≤ C * a.scale ^ (-1 + 2*τ : ℝ) ∧
    |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5/3 + 2*τ : ℝ) ∧
    Even (Finset.univ.filter (fun j => σ j = sc)).card ∧
    ∀ j, frequency c (k j) ∈ Body.filling a.scale ∪ primary a.scale ∪ secondary a.scale) ∧
    PrivateScaleApart.pattern p a c k ∧ PrivateMesh.price p c a.scale k ∈ Icc 0 (4*a.scale))

private theorem sum_of_layout {α β : Type*} [AddCommMonoid β] {n l r : ℕ}
    {u : Fin n → α} {w : Fin l → α} {v : Fin r → α} {k : Fin (n+l+r) → α}
    (π : Equiv.Perm (Fin (n+l+r))) (hk : k ∘ π = Fin.append (Fin.append u w) v)
    (g : α → β) :
    (∑ i, g (k i)) = (∑ i, g (u i)) + (∑ i, g (w i)) + (∑ i, g (v i)) := by
  calc
    _ = ∑ i, g ((k ∘ π) i) := (Equiv.sum_comp π (fun i => g (k i))).symm
    _ = _ := by rw [hk]; simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem legs_of_layout {α : Type*} {n l r : ℕ}
    {u : Fin n → α} {w : Fin l → α} {v : Fin r → α} {k : Fin (n+l+r) → α}
    (π : Equiv.Perm (Fin (n+l+r))) (hk : k ∘ π = Fin.append (Fin.append u w) v)
    (P : α → Prop) (hu : ∀ i, P (u i)) (hw : ∀ i, P (w i)) (hv : ∀ i, P (v i)) :
    ∀ i, P (k i) := by
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  change P ((k ∘ π) j)
  rw [hk]
  refine Fin.addCases ?left ?right j
  case left =>
    intro i
    rw [Fin.append_left]
    refine Fin.addCases ?first ?second i
    case first =>
      intro t
      simpa only [Fin.append_left] using hu t
    case second =>
      intro t
      simpa only [Fin.append_right] using hw t
  case right =>
    intro i
    simpa only [Fin.append_right] using hv i

private theorem energy_bounds {m : ℕ} (q : Shell m) (hq : ∀ j, frequency c (q j) ≤ 1) :
    0 ≤ Body.energy c q ∧ Body.energy c q ≤ m := by
  unfold Body.energy
  refine ⟨Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), ?_⟩
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hq j)
    _ = _ := by simp

/-- Appending the two certified marker blocks preserves the canonical filling data,
independently of the common labeling of momenta and spins. -/
theorem of_append_perm {C τ : ℝ} {n l : ℕ}
    {u : Shell n} {w : Shell l} {v : Shell 3} {σu : Spins n} {σw : Spins l} {σv : Spins 3}
    {k : Shell (n+l+3)} {σ : Spins (n+l+3)} (π : Equiv.Perm (Fin (n+l+3)))
    (hk : k ∘ π = Fin.append (Fin.append u w) v)
    (hσ : σ ∘ π = Fin.append (Fin.append σu σw) σv)
    (hBands : MovingFilling.Bands p a) (hscale : 10 ≤ a.scaleIndex)
    (hτ : 0 < τ) (hτmax : τ ≤ 1/2048) (hC : 3 ≤ C) (hl : l = 3 ∨ l = 0)
    (hu : ∀ j, frequency c (u j) ∈ Body.filling a.scale)
    (huEnergy : |Body.energy c u - MovingFilling.target p a| ≤ a.scale ^ (-1 + 2*τ : ℝ))
    (huMomentum : ‖Body.momentum c u‖ ≤ a.scale ^ (-1 + 2*τ : ℝ))
    (hEven : Even ((Finset.univ.filter (fun j => σu j = sc)).card + l + 3))
    (hw : ∀ j, Body.secondMarker a.scale (frequency c (w j)))
    (hv : ∀ j, Body.marker a.scale true (frequency c (v j)) ≠ 0)
    (hσw : ∀ j, σw j = sc) (hσv : ∀ j, σv j = sc)
    (hwMomentum : ‖Body.momentum c w‖ ≤ a.scale ^ (-1 + τ : ℝ))
    (hvMomentum : ‖Body.momentum c v‖ ≤ a.scale ^ (-1 + τ : ℝ))
    (hprice : |Body.charge p true (a.scale * Body.energy c u) - a.mid| ≤ C*a.scale ^ (-5/3 + 2*τ : ℝ))
    (hguard : Body.charge p true (a.scale * Body.energy c u) ∈ Icc 0 (4*a.scale)) :
    conclusions p c a C τ k σ := by
  let F := Body.filling a.scale
  let P := primary a.scale
  let S := secondary a.scale
  have hOne : 1 ≤ a.scale := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ a.scaleIndex by omega))
  have hPrimary {t : ℝ} (ht : t ∈ P) :
      markerCentre a.scale true - a.scale ^ (-3 / 4 : ℝ) / 20 < t ∧
        t < markerCentre a.scale true + a.scale ^ (-3 / 4 : ℝ) / 20 := by
    change t ∈ primary a.scale at ht
    rw [primary_eq hBands.scale] at ht
    exact Set.mem_Ioo.mp ht
  have hPF : Disjoint P F := by
    apply Set.disjoint_left.mpr
    intro t ht hF
    have ht' := (hPrimary ht).2
    exact (hF.1.trans_lt (ht'.trans hBands.primaryFilling)).false
  have hSF : Disjoint S F := by
    apply Set.disjoint_left.mpr
    intro t ht hF
    exact (hF.1.trans_lt (((secondary_bounds).mp ht).2.trans_lt (boundaries p hBands).2.1)).false
  have hSP : Disjoint S P := by
    apply Set.disjoint_left.mpr
    intro t ht hP
    have hP' := (hPrimary hP).1
    exact (((secondary_bounds).mp ht).2.trans_lt (hBands.secondPrimary.trans hP')).false
  have huF (j : Fin n) : frequency c (u j) ∈ F := hu j
  have hwF (j : Fin l) : frequency c (w j) ∉ F := Set.disjoint_left.mp hSF (hw j)
  have hvF (j : Fin 3) : frequency c (v j) ∉ F := Set.disjoint_left.mp hPF (hv j)
  have huP (j : Fin n) : frequency c (u j) ∉ P := Set.disjoint_left.mp hPF.symm (hu j)
  have huS (j : Fin n) : frequency c (u j) ∉ S := Set.disjoint_left.mp hSF.symm (hu j)
  have hwP (j : Fin l) : frequency c (w j) ∉ P := Set.disjoint_left.mp hSP (hw j)
  have hvS (j : Fin 3) : frequency c (v j) ∉ S := Set.disjoint_left.mp hSP.symm (hv j)
  have hD : Body.bandSum c k F = Body.energy c u := by
    unfold Body.bandSum Body.energy
    rw [sum_of_layout π hk (fun q => if frequency c q ∈ F then frequency c q else 0)]
    simp only [huF, hwF, hvF, ite_true, ite_false, Finset.sum_const_zero, add_zero]
  have hmF : bandMomentum c k F = Body.momentum c u := by
    simp only [bandMomentum, bandLegs, Finset.sum_filter, Body.momentum]
    rw [sum_of_layout π hk (fun q => if frequency c q ∈ F then q else 0)]
    simp only [huF, hwF, hvF, ite_true, ite_false, Finset.sum_const_zero, add_zero]
  have hmP : bandMomentum c k P = Body.momentum c v := by
    simp only [bandMomentum, bandLegs, Finset.sum_filter, Body.momentum]
    rw [sum_of_layout π hk (fun q => if frequency c q ∈ P then q else 0)]
    have hvP (j : Fin 3) : frequency c (v j) ∈ P := hv j
    simp only [huP, hwP, hvP, ite_true, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  have hmS : bandMomentum c k S = Body.momentum c w := by
    simp only [bandMomentum, bandLegs, Finset.sum_filter, Body.momentum]
    rw [sum_of_layout π hk (fun q => if frequency c q ∈ S then q else 0)]
    have hwS (j : Fin l) : frequency c (w j) ∈ S := hw j
    simp only [huS, hwS, hvS, ite_true, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  have hmAll : Body.momentum c k = Body.momentum c u + Body.momentum c w + Body.momentum c v := by
    unfold Body.momentum
    have hsum := sum_of_layout π hk id
    simp only [id_eq] at hsum
    rw [hsum, smul_add, smul_add]
  have hDom : a.scale ^ (-1 + τ : ℝ) ≤ a.scale ^ (-1 + 2*τ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (by linarith)
  have hmBound : ‖Body.momentum c k‖ ≤ C * a.scale ^ (-1 + 2*τ : ℝ) := by
    rw [hmAll]
    calc
      _ ≤ ‖Body.momentum c u‖ + ‖Body.momentum c w‖ + ‖Body.momentum c v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ a.scale ^ (-1 + 2*τ : ℝ) + a.scale ^ (-1 + 2*τ : ℝ) + a.scale ^ (-1 + 2*τ : ℝ) :=
        add_le_add (add_le_add huMomentum (hwMomentum.trans hDom)) (hvMomentum.trans hDom)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hBands.scale.le (-1 + 2*τ))]
  have hcount : (Finset.univ.filter (fun j => σ j = sc)).card =
      (Finset.univ.filter (fun j => σu j = sc)).card + l + 3 := by
    have hsum := sum_of_layout π hσ (fun t => if t = sc then (1 : ℕ) else 0)
    simpa only [hσw, hσv, ite_true, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id] using hsum
  have hsupport : ∀ j, frequency c (k j) ∈ F ∪ P ∪ S :=
    legs_of_layout π hk (fun q => frequency c q ∈ F ∪ P ∪ S)
      (fun j => Or.inl (Or.inl (hu j))) (fun j => Or.inr (hw j)) (fun j => Or.inl (Or.inr (hv j)))
  have hfloor : a.scale ^ (-2/5 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hOne (by norm_num)
  have hwEnergy := energy_bounds c w (fun j =>
    (((secondary_bounds).mp (hw j)).2.trans (boundaries p hBands).2.1.le).trans hfloor)
  have hvEnergy := energy_bounds c v (fun j =>
    (((hPrimary (hv j)).2.trans hBands.primaryFilling).le).trans hfloor)
  have hEnergy : Body.energy c k = Body.energy c u + Body.energy c w + Body.energy c v :=
    sum_of_layout π hk (frequency c)
  have hwindow : |Body.energy c k - MovingFilling.target p a| ≤ 13 := by
    have hSmall := Real.rpow_le_one_of_one_le_of_nonpos hOne (by linarith : (-1 + 2*τ : ℝ) ≤ 0)
    have hErr := abs_le.mp (huEnergy.trans hSmall)
    have hl₃ : (l : ℝ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
    have hvUpper : Body.energy c v ≤ (3 : ℝ) := by exact_mod_cast hvEnergy.2
    rw [hEnergy, abs_le]
    exact ⟨by linarith only [hErr.1, hwEnergy.1, hvEnergy.1],
      by linarith only [hErr.2, hwEnergy.2, hvUpper, hl₃]⟩
  have hpattern : PrivateScaleApart.pattern p a c k := by
    refine ⟨hwindow, ?_, ?_⟩
    · refine ⟨π (Fin.natAdd (n+l) (0 : Fin 3)), ?_⟩
      change Body.marker a.scale true (frequency c ((k ∘ π) (Fin.natAdd (n+l) (0 : Fin 3)))) ≠ 0
      rw [hk, Fin.append_right]
      exact hv 0
    · intro j
      rcases hsupport j with (hf | hp) | hs
      · exact Or.inr (Or.inr (Or.inl hf))
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
  refine ⟨?_, hpattern, ?_⟩
  · rw [show Body.bandSum c k (Body.filling a.scale) = Body.energy c u from hD,
      show bandMomentum c k (Body.filling a.scale) = Body.momentum c u from hmF, hmP, hmS, hcount]
    exact ⟨huEnergy, huMomentum, hvMomentum, hwMomentum, hmBound, hprice, hEven, hsupport⟩
  · rw [PrivateMesh.price, show Body.bandSum c k (Body.filling a.scale) = Body.energy c u from hD]
    exact hguard


end QG.Scalar.Binding.PrivateMarkedShell
