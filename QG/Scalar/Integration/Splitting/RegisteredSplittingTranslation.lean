import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Spatial translations commute with the raw physical window before averaging. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} (S : Sectors H)

private theorem spatial_add (h : ℝ) (a b : Space3) (v : H.E) :
    countSpatial S h a (countSpatial S h b v) = countSpatial S h (a + b) v := by
  unfold countSpatial
  rw [translations_add, show ((0, -a) : Four) + (0, -b) = (0, -(a + b)) by
    refine Prod.ext (by simp) ?_
    change -a + -b = -(a + b)
    abel]

private theorem annihilation_spatial {h : ℝ} (hh : h ≠ 0) (n : ℕ) {f : Amp}
    (hf : Amplitude f) (b y : Space3) (v : H.E) :
    relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
        (countSpatial S h y v) =
      countSpatial S h y
        (relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf (b - y)) v) := by
  rw [relativeEntry_countAnnihilation_spatial S hh n hf _ b,
    relativeEntry_countAnnihilation_spatial S hh n hf v (b - y)]
  simp only [spatial_add S, show -b + y = -(b - y) by abel,
    show y + (b - y) = b by abel]

private theorem middle_spatial (h : ℝ) (M : Op H) (b y : Space3) (v : H.E) :
    countMiddleTranslate S h M b (countSpatial S h y v) =
      countSpatial S h y (countMiddleTranslate S h M (b - y) v) := by
  change countSpatial S h b (M (countSpatial S h (-b) (countSpatial S h y v))) =
    countSpatial S h y (countSpatial S h (b - y) (M (countSpatial S h (-(b - y)) v)))
  simp only [spatial_add S, show -b + y = -(b - y) by abel,
    show y + (b - y) = b by abel]

private theorem energy_spatial (h D : ℝ) (y : Space3) (v : H.E) :
    (S.fock h).energy.P (Iic D) (countSpatial S h y v) =
      countSpatial S h y ((S.fock h).energy.P (Iic D) v) := by
  let E := (S.fock h).charge
  have hm : MeasurableSet (Prod.fst ⁻¹' Iic D : Set Four) := measurable_fst measurableSet_Iic
  have hp := (S.fock h).totalEnergy (Iic D) measurableSet_Iic
  unfold countSpatial
  rw [translations_spectral, translations_spectral, hp, ← boundedInd E hm,
    boundedMul E (indBB hm) (charBB h (0, -y)),
    boundedMul E (charBB h (0, -y)) (indBB hm), mul_comm]

private theorem cube_spatial {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {h : ℝ} (hh : h ≠ 0) (m cap : ℕ)
    (F : ℕ → ℝ) (y : Space3) (u v : H.E) :
    wickVertexCubeTranslatedForm C l S h m cap F
        (countSpatial S h y u) (countSpatial S h y v) =
      wickVertexCubeTranslatedForm C l S h m cap F u v := by
  let M := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
  let A (b : Space3) (u : H.E) := relativeEntry_countAnnihilation S (m + 1)
    (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b) u
  let B (b : Space3) (v : H.E) := relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b) v
  let G (b : Space3) := ⟪A b u, countMiddleTranslate S h M b (B b v)⟫_ℂ
  have shift (b : Space3) :
      ⟪A b (countSpatial S h y u),
        countMiddleTranslate S h M b (B b (countSpatial S h y v))⟫_ℂ = G (b - y) := by
    dsimp only [A, B, G]
    rw [annihilation_spatial S hh (m + 1) (C.amplitude (l 0)) b y u,
      annihilation_spatial S hh m (C.amplitude (l 2)) b y v, middle_spatial S,
      (countSpatial S h y).inner_map_map]
  change (∫ b, ⟪A b (countSpatial S h y u),
    countMiddleTranslate S h M b (B b (countSpatial S h y v))⟫_ℂ) / _ = (∫ b, G b) / _
  congr 1
  calc
    _ = ∫ b, G (b - y) := integral_congr_ae (ae_of_all _ shift)
    _ = ∫ b, G b := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) G (-y)

private theorem window_form_spatial {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ)
    (y : Space3) (u v : H.E) :
    wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D
        (countSpatial S c.hbar y u) (countSpatial S c.hbar y v) =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v := by
  simp only [wickVertexDyadic_windowForm, energy_spatial S, wickVertexDyadic_shellContact,
    cube_spatial S C _ c.quantum.ne']

/-- The full raw window operator commutes with the spatial character on its
original Fock carrier at every position. -/
theorem window_spatial {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (s ℓ : ℝ) (I : Finset (WickVertexShellCell N))
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (y : Space3) (v : H.E) :
    let T := (S.fock c.hbar).charge.bounded (character c.hbar (0, y))
    U (T v) = T (U v) := by
  let A := countSpatial S c.hbar (-y)
  have phase (w : H.E) : A w = (S.fock c.hbar).charge.bounded (character c.hbar (0, y)) w := by
    simp only [A, countSpatial, translations_spectral, neg_neg]
  change U ((S.fock c.hbar).charge.bounded (character c.hbar (0, y)) v) =
    (S.fock c.hbar).charge.bounded (character c.hbar (0, y)) (U v)
  rw [← phase v, ← phase (U v)]
  apply ext_inner_left ℂ
  intro w
  obtain ⟨u, rfl⟩ := A.surjective w
  calc
    ⟪A u, U (A v)⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D (A u) (A v) :=
      hU _ _
    _ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v :=
      window_form_spatial S C c R ρ s ℓ I cap F D (-y) u v
    _ = ⟪u, U v⟫_ℂ := (hU _ _).symm
    _ = ⟪A u, A (U v)⟫_ℂ := (A.inner_map_map u (U v)).symm

end QG.Scalar.Integration.RegisteredSplitting
