import QG.Geometry.Hamiltonian.BallComparison
import QG.Geometry.Constraints.EinsteinChart
import QG.Geometry.Hamiltonian.MomentumL2
import QG.Canonical.Evolution
import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import QG.Scalar.Geometry.Flow.WordNorm

/-! The full weighted Einstein chart ball enters the energy space of the
signed flow, with a radius that can be fixed before the registrations. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Dirichlet
open QG.Geometry
open QG.Approximation (component flat_eq_inner inL2_apply)
open private sliceD_spectrum from QG.Scalar.Geometry.Flow.LabelHessianEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private def sliceWord (a : List Axis) (u : Slice) : Slice := a.foldr sliceD u

private theorem component_sliceWord (a : List Axis) (u : Slice) (i : QG.Approximation.Component) :
    component i (sliceWord a u) = testDerivatives a (component i u) := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    have h (v : Slice) : component i (sliceD j v) = testD j (component i v) := by
      rcases i with _ | ⟨k,l⟩ <;> rfl
    change component i (sliceD j (sliceWord a u)) = testD j (testDerivatives a (component i u))
    rw [h, ih]

private theorem testWord_l2_le {s d : ℕ} (a : List Axis) (ha : a.length + 1 ≤ s)
    (hd : 1 ≤ d + a.length) (f : Test) :
    ‖scalarL2 (testDerivatives a f)‖ ≤ ‖sobL2 0‖ * ‖includeTest s d f‖ := by
  rw [← sobL2_test 0 (testDerivatives a f)]
  refine ((sobL2 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply includeTest_norm_le (norm_nonneg _)
  intro b hb
  rw [← testDerivatives_append]
  refine (componentNorm_mono ?_ _).trans (derivative_le_norm s d f ?_)
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega

private theorem flat_sliceWord_le {s d : ℕ} (a : List Axis) (ha : a.length + 1 ≤ s)
    (hd : 1 ≤ d + a.length) (u : Slice) {r : ℝ}
    (hu : ‖includeSlice s d u‖ ≤ r) :
    flat (sliceWord a u) (sliceWord a u) ≤ 10 * (‖sobL2 0‖ * r)^2 := by
  have hComp (i : QG.Approximation.Component) : ‖includeTest s d (component i u)‖ ≤ r := by
    refine le_trans ?_ hu
    rcases i with _ | ⟨i,j⟩
    · change ‖(includeSlice s d u).2‖ ≤ ‖includeSlice s d u‖
      rw [Prod.norm_def]; exact le_max_right _ _
    · change ‖(includeSlice s d u).1 i j‖ ≤ ‖includeSlice s d u‖
      rw [Prod.norm_def]
      exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (le_max_left _ _))
  rw [flat_eq_inner, PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq, inL2_apply, component_sliceWord]
  have hSquare (i : QG.Approximation.Component) :
      ‖(testDerivatives a (component i u)).toLp 2 MeasureTheory.volume‖^2 ≤ (‖sobL2 0‖ * r)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (testWord_l2_le a ha hd _).trans
      (mul_le_mul_of_nonneg_left (hComp i) (norm_nonneg (sobL2 0)))
  calc
    _ ≤ ∑ _ : QG.Approximation.Component, (‖sobL2 0‖ * r)^2 := Finset.sum_le_sum fun i _ => hSquare i
    _ = _ := by
      have hcard : Fintype.card QG.Approximation.Component = 10 := by decide
      simp [hcard]

private theorem energyData_sliceD (c : Constants) (j : Axis) (z : Label) (k : Space3)
    (i : ScalarModel.Component) :
    energyData c (sliceD j z.1, sliceD j z.2) k i =
      (Complex.I * (k j : ℂ)) * energyData c z k i := by
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, Complex.real_smul,
    sliceD_spectrum]
  simp only [div_eq_mul_inv]
  ring

private theorem energyData_sliceWord (c : Constants) {n : ℕ} (a : Fin n → Axis) (z : Label) :
    energyData c (sliceWord (List.ofFn a) z.1, sliceWord (List.ofFn a) z.2) =
      (-1 : ℂ)^n • spatialWord a (energyData c z) := by
  induction n with
  | zero =>
    cases z
    simp [sliceWord]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, List.ofFn_succ, spatialWord_cons]
    funext k i
    change energyData c (sliceD (a 0) (sliceWord (List.ofFn (Fin.tail a)) z.1),
      sliceD (a 0) (sliceWord (List.ofFn (Fin.tail a)) z.2)) k i = _
    rw [energyData_sliceD c (a 0)
      (sliceWord (List.ofFn (Fin.tail a)) z.1, sliceWord (List.ofFn (Fin.tail a)) z.2) k i,
      ih (Fin.tail a)]
    simp only [spatialAxis, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

private theorem energyData_word_le (c : Constants) {r : ℝ} {z : Label} (hz : smallData r z)
    {n : ℕ} (hn : n ≤ 6) (a : Fin n → Axis) :
    X 0 (spatialWord a (energyData c z)) ∧
      normAmp (spatialWord a (energyData c z)) ≤ 5 * ‖sobL2 0‖ * r := by
  let b := List.ofFn a
  let w : Label := (sliceWord b z.1, sliceWord b z.2)
  let K := ‖sobL2 0‖ * r
  have hN : ‖includeLabel 5 z‖ < r := smallData_include hz
  have hr : 0 ≤ r := (norm_nonneg _).trans hN.le
  have hP : ‖includeSlice 8 0 z.1‖ ≤ r := (le_max_left _ _).trans hN.le
  have hM : ‖includeSlice 7 1 z.2‖ ≤ r := (le_max_right _ _).trans hN.le
  have hb : b.length = n := List.length_ofFn
  have hMomentum : flat w.2 w.2 ≤ 10 * K^2 :=
    flat_sliceWord_le b (by omega) (by omega) z.2 hM
  have hPosition (j : Axis) : flat (sliceD j w.1) (sliceD j w.1) ≤ 10 * K^2 :=
    flat_sliceWord_le (j :: b) (by simp only [List.length_cons]; omega)
      (by simp) z.1 hP
  have hEnergy : freeEnergy w ≤ 20 * K^2 := by
    rw [freeEnergy_flat, flat_lap, sub_neg_eq_add]
    have hSum : (∑ j : Axis, flat (sliceD j w.1) (sliceD j w.1)) ≤ 3 * (10 * K^2) := by
      calc
        _ ≤ ∑ _ : Axis, 10 * K^2 := Finset.sum_le_sum fun j _ => hPosition j
        _ = _ := by simp [Axis]
    linarith only [hMomentum, hSum]
  have hWord : X 0 (spatialWord a (energyData c z)) :=
    (spatialWord_bound 0 a (by simpa using Canonical.CarrierLabels.smoothLabels c z n)).1
  have hWordAmp : Amplitude (spatialWord a (energyData c z)) := by
    have hWeight : xWeight 0 (spatialWord a (energyData c z)) =
        spatialWord a (energyData c z) := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hWeight] using hWord
  have hNorm : normAmp (energyData c w) = normAmp (spatialWord a (energyData c z)) := by
    rw [show energyData c w = _ from energyData_sliceWord c a z,
      ← ampLp_norm (amplitude_smul _ hWordAmp), ampLp_smul _ hWordAmp, norm_smul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, ampLp_norm hWordAmp]
  refine ⟨hWord, ?_⟩
  have hSquare : normAmp (spatialWord a (energyData c z))^2 ≤ (5 * K)^2 := by
    rw [← hNorm, ← freeEnergy_eq_normAmp_sq]
    exact hEnergy.trans (by nlinarith only [sq_nonneg K])
  have hm : 0 ≤ normAmp (spatialWord a (energyData c z)) := Real.sqrt_nonneg _
  have hBound := (sq_le_sq₀ hm (show 0 ≤ 5*K by positivity [hr])).mp hSquare
  simpa only [K, mul_assoc] using hBound

/-- The weighted norms control the order-six energy of every label in the
ball. The positions use lengths 1–7 and the momenta use lengths 0–6. -/
theorem weightedEntrance_xNorm_six (c : Constants) {r : ℝ} {z : Label} (hz : smallData r z) :
    X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ (4^6 * 5 * ‖sobL2 0‖) * r := by
  simpa only [mul_assoc] using xNorm_bound_of_spatialWord 6 (fun n hn a => energyData_word_le c hz hn a)

/-- The Einstein chart, with both energy-space memberships at the same positive radius. The
additional relative bound uses the actual Einstein solve on this ball. -/
theorem weightedEntrance_exists (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > (0 : ℝ), s ≤ (einsteinChart c).radius ∧
      ∀ z, smallData s z →
        X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ δ ∧
        X 2 (energyData c z) ∧ xNorm 2 (energyData c z) ≤ δ ∧
        |(einsteinChart c).energy z - freeEnergy z| ≤ (1/2 : ℝ) * freeEnergy z := by
  obtain ⟨K, hK, hRelative⟩ := (einstein_bounds c).relative
  let B : ℝ := 4^6 * 5 * ‖sobL2 0‖
  let s := min (einsteinChart c).radius (min (δ/(B+1)) (1/(4*K)))
  have hB : 0 ≤ B := by positivity
  have hs : 0 < s := lt_min (einsteinChart c).radii.1
    (lt_min (div_pos hδ (by positivity)) (div_pos one_pos (by positivity)))
  have hsC : s ≤ (einsteinChart c).radius := min_le_left _ _
  have hsδ : s ≤ δ/(B+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hsK : s ≤ 1/(4*K) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s, hs, hsC, fun z hz => ?_⟩
  obtain ⟨hX, hNorm⟩ := weightedEntrance_xNorm_six c hz
  have hδ' : xNorm 6 (energyData c z) ≤ δ := calc
    _ ≤ B*s := hNorm
    _ ≤ (B+1)*s := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le
    _ ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < B+1)).mp hsδ
  obtain ⟨hX₂, hNorm₂⟩ := lower_X (by decide : 2 ≤ 6) hX
  have hPrice : K * s ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 4*K by positivity)).mp hsK
    nlinarith only [h]
  refine ⟨hX, hδ', hX₂, hNorm₂.trans hδ', (hRelative s hs hsC z hz).trans ?_⟩
  rw [freeEnergy_eq_normAmp_sq c]
  exact mul_le_mul_of_nonneg_right hPrice (sq_nonneg _)

/-- On the selected evolution the whole weighted ball has a strict entrance
margin, and its energy is the Einstein chart energy throughout that ball. -/
theorem weightedEntrance_onEvolution {c : Constants}
    (e : Canonical.Evolution (einsteinChart c)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) e.small, ∃ s > (0 : ℝ), s ≤ (einsteinChart c).radius ∧
      ∀ z, smallData s z →
        X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ δ ∧
        inBall e.radius (energyData c z) ∧
        |e.E (energyData c z) - freeEnergy z| ≤ (1/2 : ℝ) * freeEnergy z := by
  let δ := min e.small e.radius / 2
  have hδ : 0 < δ := half_pos (lt_min e.positive.2.1 e.positive.1)
  have hδsmall : δ < e.small :=
    (half_lt_self (lt_min e.positive.2.1 e.positive.1)).trans_le (min_le_left _ _)
  have hδradius : δ < e.radius :=
    (half_lt_self (lt_min e.positive.2.1 e.positive.1)).trans_le (min_le_right _ _)
  obtain ⟨s, hs, hsC, hEntrance⟩ := weightedEntrance_exists c hδ
  refine ⟨δ, ⟨hδ, hδsmall⟩, s, hs, hsC, fun z hz => ?_⟩
  obtain ⟨hX, hSix, hX₂, hTwo, hEnergy⟩ := hEntrance z hz
  have hBall : inBall e.radius (energyData c z) := ⟨hX₂, hTwo.trans_lt hδradius⟩
  rw [e.agrees z (smallData_mono hsC hz) hBall]
  exact ⟨hX, hSix, hBall, hEnergy⟩

end QG.Scalar.Geometry
