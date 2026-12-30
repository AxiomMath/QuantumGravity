import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFiniteWindow

/-! The actual cut-minus-plane defect on the full bounded Fock energy window. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option maxHeartbeats 950000 in
/-- An auxiliary count cut with plateau above the entire chosen energy
window represents the exact uncut plane on that window. The difference
from the physical cut has the original number and both energy floors on
the full Fock space. -/
theorem wickVertexDyadic_windowDefect {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (cap refCap : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (hG : ∀ a, |G a| ≤ 1) (hRef : ∀ a, refCap < a → G a = 0)
    (threshold refThreshold : ℝ)
    (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    (hRefOne : ∀ a : ℕ, (a : ℝ) < refThreshold → G a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    (D : ℝ) (hRefFloor : D < (c.hbar / (24*s*ℓ)) * (refThreshold + 1))
    (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S refCap G D u v) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let e := c.hbar / (24*s*ℓ)
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    let avg (X : Op H) := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
      X wickVertexPlateauWindow_integrable
    let M := avg (U + U.adjoint)
    let L := avg (V + V.adjoint)
    (M - L).comp P = 0 ∧
    (M - L).comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
    (M - L).comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 := by
  intro E Sq e ann ha P avg M L
  let Q := E.P (Iic D)
  let Pn (n : ℕ) := countNumberSector S n
  let Z := E.P (Iio (e * (threshold+1)))
  let Zs := Sq.P (Iio (e^2 * (threshold+1)))
  have hBlocks (a b : ℕ) : ∃ T : Op H, T.comp P = 0 ∧ T.comp Z = 0 ∧ T.comp Zs = 0 ∧
      (Pn a).comp ((M-L).comp (Pn b)) = (Pn a).comp ((Q.comp (T.comp Q)).comp (Pn b)) := by
    by_cases h : ∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)
    · obtain ⟨m, hm⟩ := h
      obtain ⟨B, X, hX, hP, _, hZ, hZs, hB⟩ :=
        wickVertexDyadic_windowPlane C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
          S m cap F hF hCap threshold hOne hC₁ hC₂ D U hU
      obtain ⟨B', X', hX', _, _, hFloor', _, hB'⟩ :=
        wickVertexDyadic_windowPlane C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
          S m refCap G hG hRef refThreshold hRefOne hC₁ hC₂ D V hV
      have hXX : X' = X := by
        ext v
        apply ext_inner_left ℂ
        intro u
        rw [hX', hX]
      subst X'
      have hBQ : B'.comp Q = X.comp Q := sub_eq_zero.mp (by
        rw [← ContinuousLinearMap.sub_comp]
        exact wickVertexDyadic_zero_energy_window E (B'-X) hRefFloor hFloor')
      refine ⟨B-X, hP, hZ, hZs, ?_⟩
      have hBM : (Pn a).comp (M.comp (Pn b)) =
          (Pn a).comp ((Q.comp (B.comp Q)).comp (Pn b)) := hB a b hm
      have hBL : (Pn a).comp (L.comp (Pn b)) =
          (Pn a).comp ((Q.comp (X.comp Q)).comp (Pn b)) := by
        have hBLRef : (Pn a).comp (L.comp (Pn b)) =
            (Pn a).comp ((Q.comp (B'.comp Q)).comp (Pn b)) := hB' a b hm
        rwa [hBQ] at hBLRef
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hBM, hBL]
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    · have hM : (Pn a).comp (M.comp (Pn b)) = 0 :=
        wickVertexDyadic_windowNonadjacent C c R ρ s ℓ I S cap F D (C₁/s) (C₂/s^2) U hU h
      have hL : (Pn a).comp (L.comp (Pn b)) = 0 :=
        wickVertexDyadic_windowNonadjacent C c R ρ s ℓ I S refCap G D (C₁/s) (C₂/s^2) V hV h
      refine ⟨0, ContinuousLinearMap.zero_comp _, ContinuousLinearMap.zero_comp _,
        ContinuousLinearMap.zero_comp _, ?_⟩
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hM, hL, sub_zero,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  constructor
  · exact wickVertexDyadic_windowFloor_of_blocks S c.hbar D (relativeEntry_countBandNumber ann ha)
      measurableSet_Iio M L fun a b => by
        obtain ⟨T, hT, _, _, hEq⟩ := hBlocks a b
        exact ⟨T, hT, hEq⟩
  constructor
  · exact wickVertexDyadic_windowFloor_of_blocks S c.hbar D (ShellObservable.charge c.hbar)
      (measurable_fst (measurableSet_Iio (a := e * (threshold+1)))) M L fun a b => by
        obtain ⟨T, _, hT, _, hEq⟩ := hBlocks a b
        exact ⟨T, hT, hEq⟩
  · exact wickVertexDyadic_windowFloor_of_blocks S c.hbar D (relativeEntry_countSquareEnergy c.hbar)
      measurableSet_Iio M L fun a b => by
        obtain ⟨T, _, _, hT, hEq⟩ := hBlocks a b
        exact ⟨T, hT, hEq⟩

end QG.Scalar.Fields
