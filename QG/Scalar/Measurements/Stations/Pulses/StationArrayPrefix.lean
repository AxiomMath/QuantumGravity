import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometryPrefix

/-! Full-array zeroth graph bounds in the joined station coordinates. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationRows
open QG.ScalarModel.Stations (groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem stationBoundedAxesOn.synthesisBound {ι : Type} [Fintype ι] {N : ℕ} {b C : ℝ}
    {f : ι → Bool → Amp} (h : stationBoundedAxesOn N b C f) :
    stationSynthesisBound (fun a : AxisIndex ι => f a.1 a.2) C := by
  intro a
  have hGraph := (h.2 (fun i s => a (i,s))).2.2.2 0 (by norm_num)
  have hWeight (u : Amp) : weightedAmp u (fun _ => 1) = u := by
    funext v
    exact one_smul ℝ (u v)
  simpa only [pow_zero, mul_one, hWeight, Fintype.sum_prod_type] using hGraph.2

private def stationPartitionAxes {Row ι : Type} {I : Row → Finset ι}
    (locate : ι → Row) (hI : ∀ i j, j ∈ I i ↔ locate j = i) :
    (Σ i, AxisIndex ↥(I i)) ≃ AxisIndex ι where
  toFun j := (j.2.1.val,j.2.2)
  invFun j := ⟨locate j.1,⟨⟨j.1,(hI (locate j.1) j.1).mpr rfl⟩,j.2⟩⟩
  left_inv := by
    rintro ⟨i,⟨⟨j,hj⟩,s⟩⟩
    have hi := (hI i j).mp hj
    subst i
    rfl
  right_inv := fun _ => rfl

/-- A partition of ports reindexes the synthesis and the real coordinate
norm by the same bijection, preserving the bound. -/
theorem stationPrefixSynthesisBound_of_partition {Row ι : Type} [Fintype Row] [Fintype ι]
    {I : Row → Finset ι} (locate : ι → Row) (hI : ∀ i j, j ∈ I i ↔ locate j = i)
    {f : AxisIndex ι → Amp} {C : ℝ} (h : stationSynthesisBound f C) :
    StationPrefixSynthesisBound (fun (i : Row) (j : AxisIndex ↥(I i)) => f (j.1.val,j.2))
      Finset.univ C := by
  intro a
  let e := stationPartitionAxes locate hI
  let u (j : AxisIndex ι) := a (e.symm j).1 (e.symm j).2
  have he (j : Σ i, AxisIndex ↥(I i)) : u (e j) = a j.1 j.2 := by
    dsimp only [u]
    rw [e.symm_apply_apply]
  have hs : stationPrefixSynthesis (fun i (j : AxisIndex ↥(I i)) => f (j.1.val,j.2)) Finset.univ a =
      ∑ j, u j • f j := by
    unfold stationPrefixSynthesis
    rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv e _ _ fun j => ?_
    rw [he]
    rfl
  have hn : stationPrefixCoordinateNorm Finset.univ a = Real.sqrt (∑ j, (u j)^2) := by
    unfold stationPrefixCoordinateNorm
    congr 1
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv e _ _ (fun j => by rw [he])
  rw [hs, hn]
  exact h u

variable {c : Constants} {x : Realized c} {N : ℕ} {k : Scale N}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H}

set_option backward.isDefEq.respectTransparency true in
/-- The row bounds give both ideal inputs of the predicted reader
covariance bound, on the same prior member and with the same constant. -/
theorem stationArray_idealSynthesis (A : Slots P k) (θ : P.box) {C : ℝ}
    (hRows : stationBoundedAxesOn N b C
      (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) :
    StationPrefixSynthesisBound (stationEquatorialWriterAxes A θ) Finset.univ C ∧
      StationPrefixSynthesisBound (stationEquatorialReaderAxes A θ) Finset.univ C := by
  have hWrite : stationBoundedAxesOn N b C
      (fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) :=
    stationArray_boundedAxes A θ hRows
  let fW (j : AxisIndex k.Ports) := (P.right θ.val θ.property).f (A.sample θ j.1 j.2)
  let fR (j : AxisIndex A.layout.Ports) := (P.right θ.val θ.property).f (A.rowSample θ j.1 j.2)
  have hW : stationSynthesisBound fW C :=
    stationBoundedAxesOn.synthesisBound (ι := k.Ports) (N := N) (b := b) (C := C)
      (f := fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) hWrite
  have hR : stationSynthesisBound fR C :=
    stationBoundedAxesOn.synthesisBound (ι := A.layout.Ports) (N := N) (b := b) (C := C)
      (f := fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)) hRows
  have hWriterGroup (i : Fin k.s) (j : k.Ports) : j ∈ groupAt k i none ↔ j.2.1 = i := by
    simp [groupAt]
  let readerGroup (j : A.layout.Ports) : Group k A.layout.rows := (j.2.1,j.2.2,j.1.1)
  have hReaderGroup (i : Group k A.layout.rows) (j : A.layout.Ports) :
      j ∈ A.layout.group i ↔ readerGroup j = i := by
    rw [Layout.mem_group]
    exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2),
      fun he => ⟨congrArg Prod.fst he, congrArg (fun i => i.2.1) he, congrArg (fun i => i.2.2) he⟩⟩
  exact ⟨stationPrefixSynthesisBound_of_partition (I := fun i => groupAt k i none)
    (fun j : k.Ports => j.2.1) hWriterGroup (f := fW) hW,
    stationPrefixSynthesisBound_of_partition (I := A.layout.group) readerGroup hReaderGroup (f := fR) hR⟩

end QG.Scalar.Measurements.Stations
