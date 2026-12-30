import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedGraph
import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedPullback
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingMatrixTest
import QG.Scalar.Laboratory.Communication.Apertures.CompactTests

/-! Strong commutation for the whole family of admissible insertions.
The finite tests for each input use bounded coherent labels on the unit plane. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply OccupationSeries
open private workingMatrix_norm_le from QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingMatrixTest

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m : ℕ}

/-- Include all admissible placements, readers and working gauges.
No tail in the compactness argument may depend on those choices. -/
def insertedOperators (E₀ : Equipment w₀ 1 n) (F₀ : Canonical.Spares.Frame E₀.D m)
    (w : Field x) (j : ℕ) : Set (Op x.H) :=
  {Q | ∃ (E : Equipment w (physicalS j) n) (ε : ℝ) (U : Canonical.Timing.StockBand E.modes j ε)
      (F : Canonical.Spares.Frame U.D m) (order : ℕ) (P : Frame U F order)
      (G : Unitary x.H x.H) (T : x.H.E →L[ℂ] FrameSpace x.H),
    E.D = ScaledSpares.stageOrdinary E₀ E ∧
    P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q ∧
    P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p ∧
    QG.Scalar.Laboratory.LabWorkingGauge E.modes G ∧ BandReader x E₀.B j T ∧
    Q = insertedPullback x E₀.B j T U.E G}

variable (E₀ : Equipment w₀ 1 n) (F₀ : Canonical.Spares.Frame E₀.D m) (w : Field x)

theorem insertedOperators_norm (j : ℕ) : ∀ Q ∈ insertedOperators E₀ F₀ w j, ‖Q‖ ≤ 1 := by
  rintro _ ⟨_,_,U,_,_,_,G,_,_,_,_,_,hT,rfl⟩
  exact hT.insertedPullback_norm U.E G

private theorem insertedOperators_coherent (b : StageIndex n → ℕ)
    {z : Label} (hz : BoundedLabel c.hbar z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ Q ∈ insertedOperators E₀ F₀ w j,
      let M := matrixUnit E₀.D.toColumns b 0
      ‖(Q * M - M * Q) (E₀.B.expVec (amplitude c.hbar z))‖ ≤ ε := by
  obtain ⟨δ,hRapid,hTest⟩ := eventually_workingMatrixTest E₀ F₀ w b
  obtain ⟨C,hC⟩ := boundedLabel_jointGraph (x := x) E₀.B hz
  obtain ⟨d,hPrice⟩ := BandReader.eventually_coherent_jointGraph E₀.a E₀.B E₀.b E₀.hx w hz
  have hBound := ((hRapid.mul_right (PolynomialPrice.const C)).add
    (hRapid.mul_right (PolynomialPrice.monomial d))).bound 1
  have hLate : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ (-(1 : ℤ)) ≤ ε := by
    simpa only [zpow_neg, zpow_one, Pi.inv_apply] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually
        (ge_mem_nhds hε))
  filter_upwards [hTest,hPrice,hBound,hLate] with j hj hg hb hl
  rintro _ ⟨E,_,U,F,order,P,G,T,hD,hq,hp,hG,hT,rfl⟩
  have hI := hg U.E T hT P.packets P.distinctPackets
  rw [Nat.cast_one] at hI
  exact (hT.insertedPullback_commutator U.E G _ (hj E hD U P hq hp G hG) hC hI).trans
    (hb.trans hl)

/-- On every fixed vector the matrix-unit commutator tends to zero
uniformly over the admissible insertions at that scale. -/
theorem insertedOperators_commute (b : StageIndex n → ℕ) (v : x.H.E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ Q ∈ insertedOperators E₀ F₀ w j,
      let M := matrixUnit E₀.D.toColumns b 0
      ‖(Q * M - M * Q) v‖ ≤ ε := by
  let label (z : {z : Label // BoundedLabel c.hbar z}) := E₀.B.expVec (amplitude c.hbar z.1)
  have hd : Dense (Submodule.span ℂ (range label) : Set x.H.E) := by
    have hr : range label = (fun z => E₀.B.expVec (amplitude c.hbar z)) ''
        {z | BoundedLabel c.hbar z} := by
      ext u
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z.1,z.2,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,hz⟩,rfl⟩
    rw [hr]
    exact E₀.B.annular_dense c.quantum
  obtain ⟨I,η,hη,hTests⟩ := exists_compact_generator_tests label
    (isCompact_singleton (x := v)) (fun u _ => hd u) hε
  let M := matrixUnit E₀.D.toColumns b 0
  have hFinite : ∀ᶠ j in atTop, ∀ z ∈ I, ∀ Q ∈ insertedOperators E₀ F₀ w j,
      ‖(Q * M - M * Q) (label z)‖ ≤ η :=
    (eventually_all_finset I).mpr fun z _ => insertedOperators_coherent E₀ F₀ w b z.2 hη
  filter_upwards [hFinite] with j hj Q hQ
  have hM : ‖M‖ ≤ 1 := workingMatrix_norm_le E₀.D.toColumns b 0
  have hN := insertedOperators_norm E₀ F₀ w j Q hQ
  have hB : ‖Q * M - M * Q‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hN).trans hM)
      ((mul_le_of_le_one_left (norm_nonneg _) hM).trans hN)).trans_eq one_add_one_eq_two
  exact hTests x.H _ ((Q * M - M * Q).le_of_opNorm_le hB) (fun z hz => hj z hz Q hQ)
    v (mem_singleton v)

end QG.Scalar.Measurements.Laboratory
