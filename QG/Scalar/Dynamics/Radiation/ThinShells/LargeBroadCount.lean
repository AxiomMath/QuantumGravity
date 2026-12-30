import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadProjection

/-! Exact annular count caps from high-frequency energy. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Canonical.BodyPlacement

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

/-- If the entire annulus lies above the high-frequency threshold, every
particle in the annulus contributes at least its lower edge to the cap. -/
theorem BroadHighCap.count {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {h A s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ)
    (hBand : h < c.hbar / (24*s*ℓ)) {v : x.H.E} (hv : BroadHighCap x h A v) :
    let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
    N.P (Iic (A / (c.hbar / (24*s*ℓ)))) v = v := by
  classical
  intro N
  let e := c.hbar / (24*s*ℓ)
  let ann := wickVertexDyadic_annulus s ℓ
  let B := relativeEntry_countBandNumber ann (wickVertexDyadic_annulus_measurable s ℓ)
  have he : 0 < e := by dsimp [e]; positivity [c.quantum]
  have hAnn (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    rw [show e = c.hbar*(1/(24*s*ℓ)) by unfold e; ring]
    exact mul_le_mul_of_nonneg_left hk.1 c.quantum.le
  have hLower {n : ℕ} (k : Shell n) :
      e * B.value n k ≤ ∑ i, if h < c.hbar * ‖k i‖ then c.hbar * ‖k i‖ else 0 := by
    change e * (∑ i : Fin n, if k i ∈ ann then (1 : ℝ) else 0) ≤ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : k i ∈ ann
    · have hFloor := hAnn (k i) hi
      simpa only [ite_eq_left hi, ite_eq_left (hBand.trans_le hFloor), mul_one] using hFloor
    · rw [ite_eq_right hi, mul_zero]
      split
      · exact mul_nonneg c.quantum.le (norm_nonneg _)
      · exact le_rfl
  unfold BroadHighCap Supported at hv
  rw [hF] at hv
  apply S.ext
  intro n
  filter_upwards [B.spectral_event S (Iic (A/e)) measurableSet_Iic n v, hv n] with k hk hCap
  rw [hk]
  by_cases hb : B.value n k ∈ Iic (A/e)
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb]
    symm
    funext σ
    by_contra hσ
    apply hb
    exact (le_div_iff₀ he).2 (by rw [mul_comm]; exact (hLower k).trans (hCap σ hσ))

/-- The annular number observable takes natural-number values on every shell. -/
theorem broad_count_floor {H : Hilbert} (S : Sectors H) (s ℓ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
    N.P (Iic a) = N.P (Iic (⌊a⌋₊ : ℝ)) := by
  classical
  intro N
  let ann := wickVertexDyadic_annulus s ℓ
  let B := relativeEntry_countBandNumber ann (wickVertexDyadic_annulus_measurable s ℓ)
  ext v
  apply S.ext
  intro n
  filter_upwards [B.spectral_event S (Iic a) measurableSet_Iic n v,
    B.spectral_event S (Iic (⌊a⌋₊ : ℝ)) measurableSet_Iic n v] with k hk hkFloor
  let m := (Finset.univ.filter fun i : Fin n => k i ∈ ann).card
  have hValue : B.value n k = (m : ℝ) := by
    change (∑ i : Fin n, if k i ∈ ann then (1 : ℝ) else 0) = (m : ℝ)
    simp [m, Finset.sum_boole]
  have hMem : B.value n k ∈ Iic a ↔ B.value n k ∈ Iic (⌊a⌋₊ : ℝ) := by
    rw [hValue]
    change (m : ℝ) ≤ a ↔ (m : ℝ) ≤ (⌊a⌋₊ : ℝ)
    exact ⟨fun hm => Nat.cast_le.mpr (Nat.le_floor hm), fun hm => hm.trans (Nat.floor_le ha)⟩
  rw [hk, hkFloor]
  by_cases hb : B.value n k ∈ Iic a
  · rw [ite_eq_left hb, ite_eq_left (hMem.mp hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hMem.mpr h))]

end QG.Scalar.Dynamics.Radiation
