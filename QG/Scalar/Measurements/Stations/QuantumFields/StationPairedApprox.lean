import QG.Scalar.Measurements.Stations.Writing.StationWriterPair

/-! Simultaneous approximation on finite families for an operator and its adjoint. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Scalar.Measurements.Area
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One sequence from the original star subalgebra approximates both finite
families in the Hilbert space norm. -/
theorem stationPairedApprox {H : Hilbert} {ι : Type} [Fintype ι]
    (S : StarSubalgebra ℂ (Op H)) (T : Op H)
    (hT : T ∈ generated (S : Set (Op H))) (u v : ι → H.E) :
    ∃ A : ℕ → Op H, (∀ j, A j ∈ S) ∧
      (∀ i, Tendsto (fun j => A j (u i)) atTop (𝓝 (T (u i)))) ∧
      (∀ i, Tendsto (fun j => (A j).adjoint (v i)) atTop (𝓝 (T.adjoint (v i)))) := by
  classical
  let e : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let pack (w : ι → H.E) : Idle H ℕ := ∑ i, idleAxis H (e i) (w i)
  have hPack (w : ι → H.E) (i : ι) : pack w (e i) = w i := by
    rw [← idleAxisAdjoint (e i) (pack w)]
    change (idleAxis H (e i)).adjoint (∑ k, idleAxis H (e k) (w k)) = w i
    rw [map_sum]
    simp only [idleAxisAdjoint]
    simp only [idleAxis, lp.singleContinuousLinearMap_apply]
    rw [Finset.sum_eq_single i]
    · simp only [lp.single_apply, Pi.single_eq_same]
    · intro k _ hki
      have hne : e i ≠ e k := fun h => hki (e.injective h.symm)
      let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
      exact lp.single_apply_ne (E := fun _ : ℕ => H.E) 2 (e k) (w k) hne
    · simp
  let columns := pairedColumns (pack u) (pack v)
  obtain ⟨c, hc, hLimit⟩ := mem_closure_iff_seq_limit.mp
    (pairedColumns_closure S (pack u) (pack v) T hT)
  have hPreimage (j : ℕ) : ∃ A : Op H, A ∈ S ∧ columns A = c j := hc j
  choose A hA hColumns using hPreimage
  have hConverges : Tendsto (fun j => columns (A j)) atTop (𝓝 (columns T)) := by
    simpa only [hColumns] using hLimit
  refine ⟨A, hA, ?_, ?_⟩
  · intro i
    let read := (idleAxis H (e i)).adjoint
    have h := ((read.continuous.comp
      (WithLp.continuous_fst 2 (Idle H ℕ) (Idle H ℕ))).tendsto (columns T)).comp hConverges
    change Tendsto (fun j => read (amplify ℕ (A j) (pack u))) atTop
      (𝓝 (read (amplify ℕ T (pack u)))) at h
    simpa only [read, idleAxisAdjoint, amplifyApply, hPack] using h
  · intro i
    let read := (idleAxis H (e i)).adjoint
    have h := ((read.continuous.comp
      (WithLp.continuous_snd 2 (Idle H ℕ) (Idle H ℕ))).tendsto (columns T)).comp hConverges
    change Tendsto (fun j => read (amplify ℕ (A j).adjoint (pack v))) atTop
      (𝓝 (read (amplify ℕ T.adjoint (pack v)))) at h
    simpa only [read, idleAxisAdjoint, amplifyApply, hPack] using h

end QG.Scalar.Measurements.Stations
