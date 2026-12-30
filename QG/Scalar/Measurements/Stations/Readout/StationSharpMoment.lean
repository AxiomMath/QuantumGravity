import QG.Scalar.Measurements.Stations.QuantumFields.StationExchange
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedMoments
import QG.Scalar.Laboratory.Controls.LabOpeningLocality

/-! Exact graph transport through the sharp station exchange. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Canonical.StationFlags
open private matrixEntry matrix_clear clear from QG.Scalar.Laboratory.Controls.LabOpeningLocality
open private stationSharp_involutive from QG.Scalar.Measurements.Stations.QuantumFields.StationExchange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {w : Field x}
variable {ι Key : Type} [Fintype ι]
variable {lab : Apparatus x} {T : OscFrame w ι}
variable {R : Columns lab.equipment ((ι → ℕ) × (Key → Bool))}
variable {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}

omit [Fintype ι] in
/-- A field operator commuting with the selected physical Weyl lines
commutes with their exchange, with the flags and both spectators retained. -/
theorem stationSharp_commutes_field (hF : Sharp lab T R I key F) (B : Op x.H)
    (hB : ∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) :
    Commute (lab.split.left.pull B) (unitaryOp F) := by
  have hInv := stationSharp_involutive lab T R I key F hF
  apply onTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨a, b, y⟩, u, v⟩
  apply eqByTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨d, e, z⟩, r, s⟩
  change ⟪lab.split.pair (T.V d r) (R.V (e,z) s),
    lab.split.left.pull B (F (lab.split.pair (T.V a u) (R.V (b,y) v)))⟫_ℂ =
    ⟪lab.split.pair (T.V d r) (R.V (e,z) s),
    F (lab.split.left.pull B (lab.split.pair (T.V a u) (R.V (b,y) v)))⟫_ℂ
  have hInner (p q : lab.H.E) : ⟪p,F q⟫_ℂ = ⟪F p,q⟫_ℂ := by
    rw [← F.inner_map_map (F p) q, hInv p]
  rw [hInner, hF, hF, lab.split.first, lab.split.first, lab.split.inner, lab.split.inner]
  change matrixEntry T B d (maskReplace a b I) r u *
      ⟪R.V (e,z) s, R.V (maskReplace b a I,Function.update y key (!y key)) v⟫_ℂ =
    matrixEntry T B (maskReplace d e I) a r u *
      ⟪R.V (maskReplace e d I,Function.update z key (!z key)) s, R.V (b,y) v⟫_ℂ
  have hClear (m n : ι → ℕ) : clear I (maskReplace m n I) = clear I m := by
    funext j
    by_cases hj : j ∈ I <;> simp [clear, maskReplace, hj]
  have hMatrix (b₁ b₂ : ι → ℕ) :
      (∀ i ∈ I, b₁ i = maskReplace a b₂ I i) ↔ (∀ i ∈ I, b₁ i = b₂ i) := by
    constructor <;> intro h i hi <;> simpa [maskReplace, hi] using h i hi
  have hMatrix' :
      (∀ i ∈ I, maskReplace d e I i = a i) ↔ (∀ i ∈ I, e i = a i) := by
    constructor <;> intro h i hi <;> simpa [maskReplace, hi] using h i hi
  have hFlip (y : Key → Bool) :
      Function.update (Function.update y key (!y key)) key
        (!(Function.update y key (!y key)) key) = y := by
    funext j
    by_cases hj : j = key
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  have hOn (m n l : ι → ℕ) :
      m = maskReplace n l I ↔ (∀ i ∈ I, m i = l i) ∧ (∀ i ∉ I, m i = n i) := by
    constructor
    · rintro rfl
      constructor <;> intro i hi <;> simp [maskReplace, hi]
    · rintro ⟨hi, ho⟩
      funext i
      by_cases h : i ∈ I
      · simpa [maskReplace, h] using hi i h
      · simpa [maskReplace, h] using ho i h
  have hOff (m n l : ι → ℕ) :
      maskReplace n l I = m ↔ (∀ i ∈ I, l i = m i) ∧ (∀ i ∉ I, n i = m i) := by
    simpa only [eq_comm] using hOn m n l
  have hCol (m n : (ι → ℕ) × (Key → Bool)) :
      ⟪R.V m s,R.V n v⟫_ℂ = if m = n then ⟪s,v⟫_ℂ else 0 := by
    by_cases hm : m = n
    · subst n
      simpa only [ite_true] using (R.V m).inner_map_map s v
    · simpa only [hm, ite_false] using R.orthogonal m n hm s v
  have hFlags : z = Function.update y key (!y key) ↔
      Function.update z key (!z key) = y := by
    constructor
    · rintro rfl
      exact hFlip y
    · intro h
      rw [← h]
      exact (hFlip z).symm
  rw [matrix_clear T B I hB, matrix_clear T B I hB (maskReplace d e I), hClear, hClear,
    hCol, hCol]
  simp only [hMatrix, hMatrix', Prod.mk.injEq, hOn, hOff, hFlags]
  by_cases ha : ∀ i ∈ I, e i = a i <;>
    by_cases hb : ∀ i ∈ I, d i = b i
  · simp only [eq_true ha, eq_true hb, true_and, ite_true]
  · simp only [eq_false hb, eq_true ha, false_and, ite_false, ite_true, mul_zero]
    split <;> simp
  · simp only [eq_false ha, eq_true hb, false_and, ite_false, ite_true, mul_zero]
    split <;> simp
  · simp only [eq_false ha, eq_false hb, false_and, ite_false]

end QG.Scalar.Measurements.Stations
