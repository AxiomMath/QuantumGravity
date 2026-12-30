import QG.Scalar.Fields.Peierls.WaitCausalCanonicalSlots
import QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! The spacetime Legendre slice of the stored wait uses its own canonical data. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Integration
open QG.Geometry.Hamiltonian

open private admSecondForm_kslice from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum

abbrev waitDevelopment {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) : Development := (Canonical.waitMetric e d i, Canonical.waitScalar e d i)

private theorem wait_assembled {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) (q : Four) :
    (waitDevelopment e d i).1 q =
      assemble (waitSpatialMetric e d i q) (waitLapse e d i q) (waitShift e d i q) := rfl

private theorem wait_coordinateValues {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {q : Four} (hq : q.1 ∈ interior d i) :
    spatialBlock ((waitDevelopment e d i).1 q) = waitSpatialMetric e d i q ∧
      lapseOf ((waitDevelopment e d i).1 q) = waitLapse e d i q ∧
      shiftOf ((waitDevelopment e d i).1 q) = (waitShift e d i q : Axis → ℝ) := by
  have h := wait_ADM_positive e hd hi hq
  rw [wait_assembled]
  exact ⟨Canonical.Energy.spatialBlock_assemble .., Canonical.Energy.lapseOf_assemble _ _ _ h.1 h.2.1,
    Canonical.Energy.shiftOf_assemble _ _ _ h.1⟩

theorem wait_development_regular {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length) :
    RegularOn (waitDevelopment e d i) (interior d i ×ˢ univ) := by
  obtain ⟨U,hU⟩ := wait_openADM e hd hi
  have hsub : interior d i ×ˢ (univ : Set Space3) ⊆ U ×ˢ univ := prod_mono hU.interior_subset subset_rfl
  refine ⟨fun a b n => ((hU.metric_smooth a b).mono hsub).of_le (by simp),
    fun n => (hU.scalar_smooth.mono hsub).of_le (by simp), ?_⟩
  intro q hq
  have h := wait_ADM_positive e hd hi hq.1
  have he := (wait_coordinateValues e hd hi hq.1).1
  refine ⟨?_,he.symm ▸ h.1,h.2.2⟩
  rw [wait_assembled]
  exact (assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp h.1.1))

theorem wait_development_sliceData {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) :
    let y := Canonical.segment e d i t
    let a := e.lift y
    sliceData c (waitDevelopment e d i) t =
      (spatialMetric c y a, spatialMomentum c y a, position y sc, velocity y sc) := by
  intro y a
  let B := waitDevelopment e d i
  have hReg := wait_development_regular e hd hi
  have hVal (r : Space3) := wait_coordinateValues e hd hi (q := (t,r)) ht
  refine Prod.ext (funext fun r => (hVal r).1)
    (Prod.ext (funext fun r => ?_) (Prod.ext rfl (funext fun r => ?_)))
  · let q : Four := (t,r)
    have hSig := hReg.signature q ⟨ht,mem_univ _⟩
    have hBlock : spatialBlock (B.1 q) = waitSpatialMetric e d i q := (hVal r).1
    have hShift : shiftOf (B.1 q) = (waitShift e d i q : Axis → ℝ) := (hVal r).2.2
    have hEq : Kslice B.1 q =
        Matrix.of (secondForm (waitSpatialMetric e d i) (waitLapse e d i) (fun k p => waitShift e d i p k) q) := by
      apply Matrix.ext
      intro j k
      have he := admSecondForm_kslice B.1 q (Matrix.isHermitian_iff_isSymm.mp hSig.2.1.1) j k
      rw [secondForm] at he
      change _ = secondForm (waitSpatialMetric e d i) (waitLapse e d i) (fun k p => waitShift e d i p k) q j k
      rw [← he,secondForm,(hVal r).2.1]
      congr 1
      have hn : ∀ᶠ p in 𝓝 q, p.1 ∈ interior d i := continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)
      have H (j k : Axis) : (fun p => spatialBlock (B.1 p) j k) =ᶠ[𝓝 q]
          fun p => waitSpatialMetric e d i p j k := hn.mono fun p hp =>
        congrArg (fun M : Mat3 => M j k) (wait_coordinateValues e hd hi hp).1
      have W (k : Axis) : (fun p => shiftOf (B.1 p) k) =ᶠ[𝓝 q]
          fun p => waitShift e d i p k := hn.mono fun p hp =>
        congrFun (wait_coordinateValues e hd hi hp).2.2 k
      have Hjet (j k : Axis) (a : Index) := congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 a)) (H j k).fderiv_eq
      have Wjet (j : Axis) (a : Index) := congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 a)) (W j).fderiv_eq
      simp only [lapseCurvature, normalD, shiftLower, hBlock, hShift, d4, Hjet, Wjet]
    change densitized c B.1 q = spatialMomentum c y a r
    have hU := wait_legendre_momenta_eq_canonical e hd hi (p := q) ht
    rw [← hU.1]
    have hSym : (waitSpatialMetric e d i q)⁻¹ᵀ = (waitSpatialMetric e d i q)⁻¹ :=
      (Matrix.isHermitian_iff_isSymm.mp (wait_ADM_positive e hd hi (p := q) ht).1.1).inv.eq
    simp only [densitized, tensorLegendreRate, legendreMomentum, hEq, hBlock,
      QG.Geometry.dot3_trace, hSym]
  · let q : Four := (t,r)
    change scalarPi B q = velocity y sc r
    rw [← (wait_legendre_momenta_eq_canonical e hd hi (p := q) ht).2]
    have hBlock : spatialBlock (B.1 q) = waitSpatialMetric e d i q := (hVal r).1
    have hLapse : lapseOf (B.1 q) = waitLapse e d i q := (hVal r).2.1
    have hShift : shiftOf (B.1 q) = (waitShift e d i q : Axis → ℝ) := (hVal r).2.2
    simp only [scalarPi, scalarLegendreRate, normalD, hBlock, hLapse, hShift]
    rfl

theorem wait_development_constraint {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) (r : Space3) :
    QG.Geometry.SpatialSimilarity.scalarResidual c
      (sliceFields c (sliceData c (waitDevelopment e d i) t)) slicePotentials r = 0 := by
  let y := Canonical.segment e d i t
  let a := e.lift y
  let z := Canonical.Energy.data y
  let b := Canonical.Energy.potentials a
  let A : SliceData := (spatialMetric c y a, spatialMomentum c y a, position y sc, velocity y sc)
  have hBr := segment_branch e hd hi ht
  have hC := (stationary_adm_equations hBr.smooth hBr.stationary r).1
  change QG.Geometry.SpatialSimilarity.scalarResidual c z b r = 0 at hC
  have hh : (sliceFields c A).metric c slicePotentials = z.metric c b :=
    (sliceFields_metric c A).trans (Canonical.Energy.metric_data c y a).symm
  have hP : (sliceFields c A).momentum c slicePotentials = z.momentum c b :=
    (sliceFields_momentum c A).trans (Canonical.Energy.momentum_data c y a).symm
  have hφ : (sliceFields c A).phi = z.phi := rfl
  have hπ : (sliceFields c A).pi = z.pi := rfl
  rw [wait_development_sliceData e hd hi ht]
  change QG.Geometry.SpatialSimilarity.scalarResidual c (sliceFields c A) slicePotentials r = 0
  simpa only [QG.Geometry.SpatialSimilarity.scalarResidual, hh, hP, hφ, hπ] using hC

end QG.Scalar.Fields
