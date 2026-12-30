import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect

/-! The owning-cell plane for the actual shell on an annular count cut. -/

open Set MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option autoImplicit false

/-- On the annular count cut, the actual shell agrees with the reference
owning-cell plane on either adjacent sector block. -/
theorem newton_colour_plane {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (t : ℕ) (hOne : ∀ a : ℕ, a < t → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1/(24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio ((t : ℝ)+1))
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        ((countNumberSector S a).comp (M.comp (countNumberSector S b))).comp P =
          ((countNumberSector S a).comp
            ((Q.comp ((wickVertexDyadic_physicalSymmetry S L).comp Q)).comp
              (countNumberSector S b))).comp P := by
  intro Q M ann ha P
  let e := c.hbar / (24 * s * ℓ)
  have he : 0 < e := div_pos c.quantum (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (D / e)
  let k := max t k₀
  have htk : t ≤ k := le_max_left _ _
  have hk : D / e < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_right t k₀))
  have hFloor : D < e * ((k : ℝ) + 1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hk.trans_le (by linarith))
  let G (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by
    unfold G
    split <;> norm_num
  have hCapG (a : ℕ) (ha : k < a) : G a = 0 := ite_eq_right ha.not_ge
  have hOneG (a : ℕ) (ha : (a : ℝ) < (k : ℝ)) : G a = 1 :=
    ite_eq_left (Nat.cast_le.mp ha.le)
  have hEqual (a : ℕ) (ha : (a : ℝ) < (t : ℝ)) : F a = G a := by
    have hat : a < t := Nat.cast_lt.mp ha
    exact (hOne a hat).trans (ite_eq_left (hat.le.trans htk)).symm
  obtain ⟨_, _, hRef⟩ := wickVertexDyadic_windowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _⟩ := hRef hs hℓ I hI hCover S hD k G hG hCapG
    (div_le_div_of_nonneg_right hC₁ hs.le) (div_le_div_of_nonneg_right hC₂ (sq_nonneg s))
  obtain ⟨hDefect, _, _, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI
    S cap k F G hF hG hCap hCapG hEqual D (C₁/s) (C₂/s^2) U V hU hV
  obtain ⟨L, hL, hBlock⟩ := wickVertexDyadic_projectedReferencePlane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S m k G hG hCapG (k : ℝ) hOneG hC₁ hC₂ D hFloor V hV
  refine ⟨L, hL, fun a b hab => ?_⟩
  let VShell := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (V + V.adjoint)
  have hComm : Commute (countNumberSector S b) P :=
    shell_commute S ShellObservable.number (relativeEntry_countBandNumber ann ha)
      (measurableSet_singleton (b : ℝ)) measurableSet_Iio
  apply ContinuousLinearMap.ext
  intro v
  have hSwap : countNumberSector S b (P v) = P (countNumberSector S b v) :=
    DFunLike.congr_fun hComm.eq v
  have hAgree := DFunLike.congr_fun hDefect (countNumberSector S b v)
  change (M - VShell) (P (countNumberSector S b v)) = 0 at hAgree
  rw [sub_apply, sub_eq_zero] at hAgree
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hSwap, hAgree, ← hSwap]
  exact DFunLike.congr_fun (hBlock a b hab) (P v)

end QG.Scalar.Fields
