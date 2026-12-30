import QG.Scalar.Scattering.Delay.DelayGraphLimits

/-! Passing the free limit through the close-position sandwich on a fixed piece. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay


private theorem tendsto_apply_uniformly_bounded {H : Hilbert} {l : Filter ℝ}
    {T : ℝ → Op H} {K : ℝ} (hK : ∀ t (w : H.E), ‖T t w‖ ≤ K * ‖w‖)
    {u : ℝ → H.E} {v w : H.E} (hu : Tendsto u l (𝓝 v))
    (hT : Tendsto (fun t => T t v) l (𝓝 w)) :
    Tendsto (fun t => T t (u t)) l (𝓝 w) := by
  have hdiff : Tendsto (fun t => T t (u t - v)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := ((hu.sub (tendsto_const_nhds (x := v))).norm.const_mul K)
    rw [sub_self, norm_zero, mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hK t _) h
  have h := hdiff.add hT
  rw [zero_add] at h
  exact h.congr fun t => by rw [map_sub, sub_add_cancel]

theorem delay_free_cancel {c : Constants} (x : Realized c)
    (t : ℝ) (v : x.H.E) : x.F.free t (x.F.free (-t) v) = v := by
  simp only [Fock.free, forwardWave]
  rw [boundedMul x.F.energy (waveBB _) (waveBB _), ← waveAdd,
    show -t / c.hbar + -(-t) / c.hbar = 0 by ring, waveZero, boundedOne]

/-- The free conjugate of a bounded operator on the realized Fock space. -/
def delayFreeConjugate {c : Constants} (x : Realized c) (T : Op x.H) (t : ℝ) : Op x.H :=
  x.F.free (-t) * T * x.F.free t

theorem delayFreeConjugate_apply {c : Constants} (x : Realized c)
    (T : Op x.H) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x T t v = x.F.free (-t) (T (x.F.free t v)) := rfl

private theorem delayFreeConjugate_bound {c : Constants} (x : Realized c)
    (T : Op x.H) (t : ℝ) (v : x.H.E) :
    ‖delayFreeConjugate x T t v‖ ≤ ‖T‖ * ‖v‖ := by
  simpa only [delayFreeConjugate_apply, free_norm] using T.le_opNorm (x.F.free t v)

private theorem delayFreeConjugate_sandwich {c : Constants} (x : Realized c)
    (L T : Op x.H) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x ((1 - L) * T * (1 - L)) t v =
      delayFreeConjugate x (1 - L) t
        (delayFreeConjugate x T t (delayFreeConjugate x (1 - L) t v)) := by
  simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]

private theorem times_le_cocompact (out : Bool) : times out ≤ cocompact ℝ := by
  cases out
  · exact atBot_le_cocompact
  · exact atTop_le_cocompact

/-- On each fixed piece the close-position sandwich leaves the strong end
limit of a bounded unsandwiched generator unchanged, with a separate
hypothesis for the unsandwiched limit at the selected signed end. -/
theorem delayLna_sandwich_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (out : Bool) (T Y : Op x.H)
    (hT : ∀ v, Tendsto (fun t => delayFreeConjugate x T t v) (times out) (𝓝 (Y v)))
    (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x ((1 - Lna x A n a) * T * (1 - Lna x A n a)) t v)
      (times out) (𝓝 (Y v)) := by
  let L := Lna x A n a
  have hD (w : x.H.E) :
      Tendsto (fun t => delayFreeConjugate x (1 - L) t w) (times out) (𝓝 w) := by
    have hz := (delay_free_conjugate_tendsto_of_right x L w
      (delayLna_free_tendsto x A n a w)).mono_left (times_le_cocompact out)
    have h := (tendsto_const_nhds (x := w)).sub hz
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    have hinv : x.F.free (-t) (x.F.free t w) = w := by
      simpa only [neg_neg] using delay_free_cancel x (-t) w
    simp only [delayFreeConjugate_apply, sub_apply, one_apply_eq_self, map_sub, hinv]
  have hinner := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x T)
    (hD v) (hT v)
  have hout := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x (1 - L))
    hinner (hD (Y v))
  exact hout.congr fun t => (delayFreeConjugate_sandwich x L T t v).symm

private theorem delayFreeConjugate_projection {c : Constants} (x : Realized c)
    {S : Set ℝ} (hS : MeasurableSet S) (T : Op x.H)
    (hfix : ∀ v, x.F.energy.P S (T v) = T v) (t : ℝ) (v : x.H.E) :
    x.F.energy.P S (delayFreeConjugate x T t v) = delayFreeConjugate x T t v := by
  simp only [delayFreeConjugate_apply, delayFreeCommutation_of_energyProjection x hS, hfix]

/-- If the unsandwiched generator is a bounded operator into the exact piece
band, its close-position sandwich has the same limit in every real energy
power graph. The conclusion uses the assumed strong end limit of the
unsandwiched generator and the proved limits for the exact position mask. -/
theorem delayLna_sandwich_graph_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (out : Bool) (p : ℝ)
    (T Y : Op x.H)
    (hfix : ∀ w, x.F.energy.P (Set.Icc 0 (delayPieceEnergyCap c A.windows n a)) (T w) = T w)
    (hT : ∀ w, Tendsto (fun t => delayFreeConjugate x T t w) (times out) (𝓝 (Y w)))
    (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p)
        (delayFreeConjugate x ((1 - Lna x A n a) * T * (1 - Lna x A n a)) t v - Y v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  let S := Set.Icc 0 (delayPieceEnergyCap c A.windows n a)
  let P := x.F.energy.P S
  let L := Lna x A n a
  let Z := (1 - L) * T * (1 - L)
  have hS : MeasurableSet S := measurableSet_Icc
  have hZ (w : x.H.E) : P (Z w) = Z w := by
    simp only [Z, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      map_sub, P, S, L, hfix, delayLna_energyProjection]
  have hY : P (Y v) = Y v := by
    let : (times out).NeBot := by cases out <;> simp only [times, Bool.false_eq_true,
      ite_false, ite_true] <;> infer_instance
    have hlim := (P.continuous.tendsto (Y v)).comp (hT v)
    have hsame := hlim.congr fun t => delayFreeConjugate_projection x hS T hfix t v
    exact tendsto_nhds_unique hsame (hT v)
  have hu :
      Tendsto (fun t => delayFreeConjugate x Z t v - Y v) (times out) (𝓝 0) := by
    simpa only [sub_self] using
      (delayLna_sandwich_tendsto x A n a out T Y hT v).sub_const (Y v)
  refine delay_graph_tendsto x.F.energy hS (delayPieceEnergyCap_nonneg c A.windows n a)
    (Set.Subset.rfl) hu fun t => ?_
  rw [map_sub, delayFreeConjugate_projection x hS Z hZ, hY]

end QG.Scalar.Scattering
