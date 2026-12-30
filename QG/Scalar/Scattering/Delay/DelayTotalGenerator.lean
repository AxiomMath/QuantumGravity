import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Radial.OccupationRadialCarrier

/-! The contribution of the realized total transform to a fixed delayed block. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass


private theorem delayPna_high_projection {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) :
    (∀ v, Pna x A n a (fockHighCountProjection x.F v) = Pna x A n a v) ∧
      (∀ v, fockHighCountProjection x.F (Pna x A n a v) = Pna x A n a v) := by
  have hAdj : (fockHighCountProjection x.F).adjoint = fockHighCountProjection x.F :=
    fockHighCountProjection_selfAdjoint x.F
  have hnot (hn : n < 2) (k : Shell n) : k ∉ pieceSet c A.windows n a :=
    fun hk => by have h : 5 ≤ n := hk.1.1; omega
  constructor
  · intro v
    refine ext_inner_left ℂ fun u => ?_
    rw [delayPna_inner, delayPna_inner]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    by_cases hn : 2 ≤ n
    · filter_upwards [fockHighCountProjection_wave_high x.F hn v] with k hk
      rw [hk]
    · exact ae_of_all _ fun k => by simp [Recognition.ind, hnot (Nat.lt_of_not_ge hn) k]
  · intro v
    refine ext_inner_left ℂ fun u => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, delayPna_inner, delayPna_inner]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    by_cases hn : 2 ≤ n
    · filter_upwards [fockHighCountProjection_wave_high x.F hn u] with k hk
      rw [hk]
    · exact ae_of_all _ fun k => by simp [Recognition.ind, hnot (Nat.lt_of_not_ge hn) k]

private theorem delayFreeConjugate_mul {c : Constants} (x : Realized c)
    (T K : Op x.H) (t : ℝ) :
    delayFreeConjugate x (T * K) t = delayFreeConjugate x T t * delayFreeConjugate x K t := by
  ext v
  simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]

private theorem delayFreeConjugate_add {c : Constants} (x : Realized c)
    (T K : Op x.H) (t : ℝ) :
    delayFreeConjugate x (T + K) t = delayFreeConjugate x T t + delayFreeConjugate x K t := by
  ext v
  simp only [delayFreeConjugate_apply, add_apply, map_add]

private theorem delayFreeConjugate_smul {c : Constants} (x : Realized c)
    (s : ℂ) (T : Op x.H) (t : ℝ) :
    delayFreeConjugate x (s • T) t = s • delayFreeConjugate x T t := by
  ext v
  simp only [delayFreeConjugate_apply, smul_apply, map_smul]

private theorem delayFreeConjugate_commuting {c : Constants} (x : Realized c)
    (K : Op x.H) (hK : ∀ (t : ℝ) (v : x.H.E), K (x.F.free t v) = x.F.free t (K v))
    (t : ℝ) : delayFreeConjugate x K t = K := by
  ext v
  rw [delayFreeConjugate_apply, hK]
  simpa only [neg_neg] using delay_free_cancel x (-t) (K v)

/-- The unsandwiched anticommutator on one logarithmic momentum piece.
Here K is the bounded masked quartic on the full occupation, with
the active masks already inserted. -/
def delayTotalUnsandwiched {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ)
    (T K : Op x.H) : Op x.H :=
  (-1 / 4 : ℂ) • (Pna x A n a * (T * K + K * T) * Pna x A n a)

private theorem delayTotalUnsandwiched_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ)
    (ϑ : Cutoff) (hw : ∀ j, WidthValid (some (A.d j)))
    (K : Op x.H) (hK : ∀ (t : ℝ) (v : x.H.E), K (x.F.free t v) = x.F.free t (K v))
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x
      (delayTotalUnsandwiched x A n a (occupationRadialCarrier x ϑ
        (fun j => some (A.d j)) hw).op K) t v)
      (times out) (𝓝 ((-(if out then Complex.I else -Complex.I) / 2) •
        (Pna x A n a * K * Pna x A n a) v)) := by
  let P := Pna x A n a
  let T := (occupationRadialCarrier x ϑ (fun j => some (A.d j)) hw).op
  let Q := fockHighCountProjection x.F
  let s : ℂ := if out then Complex.I else -Complex.I
  have hQ := delayPna_high_projection x A n a
  have hT (w : x.H.E) : Tendsto (fun t => delayFreeConjugate x T t w) (times out) (𝓝 (s • Q w)) :=
    occupationRadialCarrier_tendsto x ϑ (fun j => some (A.d j)) hw out w
  have h₁ : Tendsto (fun t => P (delayFreeConjugate x T t (K (P v))))
      (times out) (𝓝 (s • P (K (P v)))) := by
    have h := (P.continuous.tendsto _).comp (hT (K (P v)))
    simp only [map_smul, P, Q, hQ.1] at h
    exact h
  have h₂ : Tendsto (fun t => P (K (delayFreeConjugate x T t (P v))))
      (times out) (𝓝 (s • P (K (P v)))) := by
    have h := ((P * K).continuous.tendsto _).comp (hT (P v))
    simp only [mul_apply_eq_comp, map_smul, P, Q, hQ.2] at h
    exact h
  have h := (h₁.add h₂).const_smul (-1 / 4 : ℂ)
  rw [← add_smul, smul_smul, show (-1 / 4 : ℂ) * (s + s) = -s / 2 by ring] at h
  refine h.congr fun t => ?_
  simp only [delayTotalUnsandwiched, delayFreeConjugate_smul, delayFreeConjugate_mul,
    delayFreeConjugate_add, delayFreeConjugate_commuting x K hK,
    delayFreeConjugate_commuting x (Pna x A n a) (delayPna_free_commute x A n a),
    smul_apply, mul_apply_eq_comp, add_apply, map_add, P, T]

private theorem delayWidthValid {c : Constants} {M : UpperMesh} (A : Design c M) (j : ℕ) :
    WidthValid (some (A.d j)) :=
  ⟨(A.d_bounds j).1, (A.d_bounds j).2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j)))⟩

/-- The exact delayed mask and actual total transform yield the signed
half-quartic limit on a fixed momentum piece, provided the bounded
masked quartic has been supplied and commutes with physical free time. -/
theorem delayTotalGenerator_graph_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (p : ℝ)
    (ϑ : Cutoff)
    (K : Op x.H) (hK : ∀ (t : ℝ) (v : x.H.E), K (x.F.free t v) = x.F.free t (K v))
    (out : Bool) (v : x.H.E) :
    let T := (occupationRadialCarrier x ϑ (fun j => some (A.d j)) (delayWidthValid A)).op
    let X := (1 - Lna x A n a) * delayTotalUnsandwiched x A n a T K * (1 - Lna x A n a)
    let Y := (-(if out then Complex.I else -Complex.I) / 2) • (Pna x A n a * K * Pna x A n a)
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (delayFreeConjugate x X t v - Y v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  dsimp only
  refine delayLna_sandwich_graph_tendsto x A n a out p _ _ (fun w => ?_)
    (delayTotalUnsandwiched_tendsto x A n a ϑ (delayWidthValid A) K hK out) v
  simp only [delayTotalUnsandwiched, smul_apply, mul_apply_eq_comp, map_smul,
    delayPna_energyProjection]

end QG.Scalar.Scattering
