import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardRow
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardMount
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-! Pointwise identification of an admitted copy-false product with the
literal section coefficient. -/

noncomputable section

open Set
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Scalar.Binding

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- The actual marker kernel, with its fibre weight and scalar spin. -/
def markerFactor (c : Constants) (a : ℝ) (ζ : Space3 → ℂ)
    (z : Shell 3) (σ : Spins 3) : ℂ :=
  if ∀ i, σ i = sc then
    (∏ i, Body.marker a false (frequency c (z i))) * ζ (c.length • ∑ i, z i)
  else 0

private def fillingLegs {l : ℕ} {E : Type*} (k : Fin (l + 8) → E) : Fin l → E :=
  k ∘ Fin.castAdd 8

private def hardLegs {l : ℕ} {E : Type*} (k : Fin (l + 8) → E) : Fin 8 → E :=
  k ∘ Fin.natAdd l

/-- Explicit residual section of a scalar filling and a scalar hard wave. -/
def scalarResidual {l : ℕ} (ζ : Space3 → ℂ) (F : Shell l → ℂ) (H : Shell 8 → ℂ)
    (q : Space3) (k : Shell (l + 8)) (σ : Spins (l + 8)) : ℂ :=
  if ∀ i, σ i = sc then ζ q * (F (fillingLegs k) * H (hardLegs k)) else 0

/-- The complex section coefficient is the permutation sum of the marker,
filling and hard products whenever their whole ordered support is allowed. -/
theorem sectionWave_scalarProduct {l : ℕ} {a : ℝ} {U : Set ℝ}
    {ζ : Space3 → ℂ} {F : Shell l → ℂ} {H : Shell 8 → ℂ}
    (allowed : ∀ q y k, ζ q ≠ 0 → F y ≠ 0 → H k ≠ 0 →
      Body.row p c a false true q (Fin.append y k) (vacancyScalarSpin (l + 8)) ∧
      Body.price p c a true (Fin.append y k) ∈ U)
    (v : Shell ((l + 8) + 3)) (σ : Spins ((l + 8) + 3)) :
    Body.sectionWave p x a false true U (scalarResidual ζ F H) v σ =
      ∑ π : Equiv.Perm (Fin ((l + 8) + 3)),
        let z := v ∘ π ∘ Fin.natAdd (l + 8)
        let k := v ∘ π ∘ Fin.castAdd 3
        let sin := σ ∘ π ∘ Fin.castAdd 3
        markerFactor c a ζ z (σ ∘ π ∘ Fin.natAdd (l + 8)) *
          (if ∀ i, sin i = sc then F (fillingLegs k) * H (hardLegs k) else 0) := by
  unfold Body.sectionWave
  refine Finset.sum_congr rfl fun π _ => ?_
  let z := v ∘ π ∘ Fin.natAdd (l + 8)
  let k := v ∘ π ∘ Fin.castAdd 3
  let sz := σ ∘ π ∘ Fin.natAdd (l + 8)
  let sk := σ ∘ π ∘ Fin.castAdd 3
  let q := c.length • ∑ i, z i
  let mark : ℂ := (∏ i, Body.marker a false (frequency c (z i)) : ℝ)
  change (if (∀ i, sz i = sc) ∧ Body.row p c a false true q k sk ∧
    Body.price p c a true k ∈ U then mark * scalarResidual ζ F H q k sk else 0) = _
  by_cases hz : ∀ i, sz i = sc
  · by_cases hs : ∀ i, sk i = sc
    · by_cases hprod : ζ q * (F (fillingLegs k) * H (hardLegs k)) = 0
      · change _ = markerFactor c a ζ z sz * (if ∀ i, sk i = sc then _ else _)
        simp only [markerFactor, ite_eq_left hz, ite_eq_left hs, scalarResidual, hprod,
          mul_zero, ite_self]
        change (0 : ℂ) = (mark * ζ q) * (F (fillingLegs k) * H (hardLegs k))
        rw [mul_assoc, hprod, mul_zero]
      · have hsplit : Fin.append (fillingLegs k) (hardLegs k) = k := by
          funext i
          exact Fin.addCases (motive := fun i => Fin.append (fillingLegs k) (hardLegs k) i = k i)
            (fun j => by simp [fillingLegs]) (fun j => by simp [hardLegs]) i
        have hspin : sk = vacancyScalarSpin (l + 8) := funext hs
        have hab := allowed q (fillingLegs k) (hardLegs k) (left_ne_zero_of_mul hprod)
          (left_ne_zero_of_mul (right_ne_zero_of_mul hprod))
          (right_ne_zero_of_mul (right_ne_zero_of_mul hprod))
        rw [hsplit, ← hspin] at hab
        change _ = markerFactor c a ζ z sz * (if ∀ i, sk i = sc then _ else _)
        have hcut : (∀ i, sz i = sc) ∧ Body.row p c a false true q k sk ∧
            Body.price p c a true k ∈ U := ⟨hz, hab⟩
        simp only [ite_eq_left hcut, ite_eq_left hz, ite_eq_left hs, scalarResidual, markerFactor]
        change mark * (ζ q * (F (fillingLegs k) * H (hardLegs k))) = _
        exact (mul_assoc _ _ _).symm
    · change _ = markerFactor c a ζ z sz * (if ∀ i, sk i = sc then _ else _)
      simp [scalarResidual, hs]
  · change _ = markerFactor c a ζ z sz * (if ∀ i, sk i = sc then _ else _)
    simp [markerFactor, hz]


open Filter MeasureTheory QG.Canonical.BH.Driven
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure)
open private bandSum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

private theorem append_legs {l : ℕ} {E : Type*} (k : Fin (l + 8) → E) :
    Fin.append (fillingLegs k) (hardLegs k) = k := by
  funext i
  exact Fin.addCases (motive := fun i => Fin.append (fillingLegs k) (hardLegs k) i = k i)
    (fun j => by simp [fillingLegs]) (fun j => by simp [hardLegs]) i

private theorem phase_scalarResidual {l : ℕ} {a β : ℝ} {ζ : Space3 → ℂ}
    {F : Shell l → ℂ} {H : Shell 8 → ℂ}
    (hF : ∀ y, F y ≠ 0 → ∀ i, frequency c (y i) ∉ Body.hardBand a)
    (hH : ∀ k, H k ≠ 0 → ∀ i, frequency c (k i) ∈ Body.hardBand a)
    (q : Space3) (k : Shell (l + 8)) (σ : Spins (l + 8)) :
    outgoingHardPhaseSymbol β (Body.bandSum c k (Body.hardBand a)) * scalarResidual ζ F H q k σ =
      scalarResidual ζ F (fun h => outgoingHardPhaseSymbol β (Body.energy c h) * H h) q k σ := by
  by_cases hs : ∀ i, σ i = sc
  · by_cases hf : F (fillingLegs k) = 0
    · simp [scalarResidual, hf, hs]
    by_cases hh : H (hardLegs k) = 0
    · simp [scalarResidual, hh, hs]
    have hsum : Body.bandSum c k (Body.hardBand a) = Body.energy c (hardLegs k) := by
      conv_lhs => rw [← append_legs k, bandSum_append]
      simp [Body.bandSum, Body.energy, hF _ hf, hH _ hh]
    rw [hsum]
    simp only [scalarResidual, ite_eq_left hs]
    ring
  · simp [scalarResidual, hs]

/-- With the product wave identified, the actual old-vacuum split mounts
the phased column and retains the explicit phased hard factor in every
permutation summand of the canonical section. -/
theorem mount_scalarProduct {l m first : ℕ} {R : ℝ} {U : Set ℝ}
    (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} {ζ : Space3 → ℂ} {F : Shell l → ℂ} {H : Shell 8 → ℂ} (β : ℝ)
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first)
    (hm : max 1024 first ≤ m) (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hoffF : ∀ y, F y ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (y i))
    (hoffH : ∀ k, H k ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hF : ∀ y, F y ≠ 0 → ∀ i, frequency c (y i) ∉ Body.hardBand (scale m))
    (hH : ∀ k, H k ≠ 0 → ∀ i, frequency c (k i) ∈ Body.hardBand (scale m))
    (hzero : ∀ j, j ≠ (l + 8) + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hwave : x.F.wave ((l + 8) + 3) v =ᵐ[volume]
      Body.sectionWave p x (scale m) false true U (scalarResidual ζ F H)) :
    ∃ w : T.Z.E, ‖w‖ = ‖v‖ ∧ T.divide.pair old w = outgoingHardPhase x m β v ∧
      T.divide.pair old w ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ)))
        (T.divide.pair old w) = 0 ∧
      x.F.wave ((l + 8) + 3) (T.divide.pair old w) =ᵐ[volume]
        Body.sectionWave p x (scale m) false true U
          (scalarResidual ζ F (fun k => outgoingHardPhaseSymbol β (Body.energy c k) * H k)) := by
  have hoff : ∀ q k σ, scalarResidual ζ F H q k σ ≠ 0 →
      ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i) := by
    intro q k σ h i
    have hs : ∀ j, σ j = sc := by
      by_contra hn
      exact h (by simp [scalarResidual, hn])
    simp only [scalarResidual, ite_eq_left hs] at h
    exact Fin.addCases (motive := fun i => R ^ (-7 / 8 : ℝ) < frequency c (k i))
      (hoffF (fillingLegs k) (left_ne_zero_of_mul (right_ne_zero_of_mul h)))
      (hoffH (hardLegs k) (right_ne_zero_of_mul (right_ne_zero_of_mul h))) i
  obtain ⟨w, hn, hp, hr, hcap⟩ :=
    outgoingHardPhase_mount T hold hblank β E hm ha hmark hoff hzero hwave
  obtain ⟨_, hw⟩ := outgoingHardPhase_section ((le_max_left 1024 first).trans hm) β hzero hwave
  refine ⟨w, hn, hp, hr, hcap, ?_⟩
  rw [hp]
  convert hw using 2
  funext q k σ
  exact (phase_scalarResidual hF hH q k σ).symm


open QG.Canonical.ReserveFibre (symmetrization)
open MovingBlockSymmetrization

/-- The ordered coefficient before normalized Fock symmetrization. Its
three slots are filling, hard, and marker. -/
def orderedScalarProduct {l : ℕ} (c : Constants) (a : ℝ) (ζ : Space3 → ℂ)
    (F : Shell l → ℂ) (H : Shell 8 → ℂ) : Sector ((l + 8) + 3) :=
  fun v σ =>
    let z := v ∘ Fin.natAdd (l + 8)
    let k := v ∘ Fin.castAdd 3
    let sk := σ ∘ Fin.castAdd 3
    markerFactor c a ζ z (σ ∘ Fin.natAdd (l + 8)) *
      (if ∀ i, sk i = sc then F (fillingLegs k) * H (hardLegs k) else 0)

/-- The section normalization is the standard disjoint-block Fock
normalization, absorbed in the marker's fibre weight. -/
def sectionNormalization (l : ℕ) : ℂ :=
  (symmetrization l 8 3 : ℂ) / (((l + 8) + 3).factorial : ℂ)

theorem sectionWave_eq_assemble_scalarProduct {l : ℕ} {a : ℝ} {U : Set ℝ}
    {ζ : Space3 → ℂ} {F : Shell l → ℂ} {H : Shell 8 → ℂ}
    (allowed : ∀ q y k, ζ q ≠ 0 → F y ≠ 0 → H k ≠ 0 →
      Body.row p c a false true q (Fin.append y k) (vacancyScalarSpin (l + 8)) ∧
      Body.price p c a true (Fin.append y k) ∈ U) :
    Body.sectionWave p x a false true U
      (scalarResidual (fun q => sectionNormalization l * ζ q) F H) =
      MovingBlockSymmetrization.assemble (n := l) (h := 8) (l := 3) (orderedScalarProduct c a ζ F H) := by
  funext v σ
  rw [sectionWave_scalarProduct (fun q y k hz hf hh => allowed q y k
    (right_ne_zero_of_mul hz) hf hh)]
  unfold MovingBlockSymmetrization.assemble symmetrize
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (symmetrization l 8 3 : ℂ) *
        ((∑ π : Equiv.Perm (Fin (l + (8 + 3))), orderedScalarProduct c a ζ F H (v ∘ π) (σ ∘ π)) /
          ((l + (8 + 3)).factorial : ℂ)) =
      sectionNormalization l *
        (∑ π : Equiv.Perm (Fin (l + (8 + 3))), orderedScalarProduct c a ζ F H (v ∘ π) (σ ∘ π)) by
    unfold sectionNormalization
    ring]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [orderedScalarProduct, Function.comp_assoc]
  let z := v ∘ π ∘ Fin.natAdd (l + 8)
  let sz := σ ∘ π ∘ Fin.natAdd (l + 8)
  by_cases hz : ∀ i, sz i = sc
  · change markerFactor c a (fun q => sectionNormalization l * ζ q) z sz * _ =
      sectionNormalization l * (markerFactor c a ζ z sz * _)
    simp only [markerFactor, ite_eq_left hz]
    ring
  · change markerFactor c a (fun q => sectionNormalization l * ζ q) z sz * _ =
      sectionNormalization l * (markerFactor c a ζ z sz * _)
    simp [markerFactor, hz]

/-- Ordered block data realize the product as an actual canonical
single-sector wave. The norm is the norm of its ordered coefficient. -/
theorem exists_section_scalarProduct {l : ℕ} {a : ℝ} {U : Set ℝ}
    {ζ : Space3 → ℂ} {F : Shell l → ℂ} {H : Shell 8 → ℂ}
    {band : Block → Set Space3}
    (hband : Pairwise (fun i j => Disjoint (band i) (band j)))
    (hordered : OrderedBlocks (n := l) (h := 8) (l := 3) band
      (orderedScalarProduct c a ζ F H))
    (allowed : ∀ q y k, ζ q ≠ 0 → F y ≠ 0 → H k ≠ 0 →
      Body.row p c a false true q (Fin.append y k) (vacancyScalarSpin (l + 8)) ∧
      Body.price p c a true (Fin.append y k) ∈ U) :
    ∃ v : x.H.E, ‖v‖ ^ 2 = (sectorInner (orderedScalarProduct c a ζ F H)
        (orderedScalarProduct c a ζ F H)).re ∧
      (∀ j, j ≠ (l + 8) + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave ((l + 8) + 3) v =ᵐ[volume] Body.sectionWave p x a false true U
        (scalarResidual (fun q => sectionNormalization l * ζ q) F H) := by
  obtain ⟨v, hv, hzero⟩ := vacancyFock_singleSector x.F (assemble_valid hordered)
  refine ⟨v, ?_, hzero, ?_⟩
  · have he := congrArg Complex.re (vacancyFock_pairing x.F hv hv hzero)
    have hn : Complex.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hn, assemble_mass hband hordered] at he
    exact he
  · rw [sectionWave_eq_assemble_scalarProduct allowed]
    exact hv

end QG.Scalar.Records.SmoothOutgoingHard
