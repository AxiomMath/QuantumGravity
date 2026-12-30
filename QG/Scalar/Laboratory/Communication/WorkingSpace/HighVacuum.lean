import QG.Scalar.Laboratory.Communication.WorkingSpace.HighWeight
import QG.Scalar.Laboratory.Communication.Apertures.BandInstalled
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisUnits
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! Polynomial joint graph control of the adjoint read on the ordinary
incident vacuum packet, uniform over the admissible envelopes and reads. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Approximation Fields Canonical.InstalledSupply
open OccupationSeries (matrixUnit wt)
open private Fields.packet_shift from QG.Scalar.Fields.Operators.MixedShift

variable {c : Constants} {x : Realized c}

/-- Each fixed graph order admits one sufficiently large date power
for the exact adjoint read of the vacuum packet. -/
theorem BandReader.eventually_vacuum_jointGraph (σ : Shear c) (S : Sectors x.H)
    (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β) (w : Field x) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ (E : Envelopes) (T : x.H.E →L[ℂ] FrameSpace x.H),
      BandReader x S j T →
      (∀ i,
        let f := packetAmp c E j i
        Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
          lowEdge x ≤ c.length * ‖k‖ ∧
          |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ) ∧ 0 < side i * k 2) →
      (∀ i l, i ≠ l → Disjoint (tsupport (packetAmp c E j i)) (tsupport (packetAmp c E j l))) →
      (S.jointEnergy c.hbar 1).graphBound m
        (T.adjoint ((packet_vector_memLp E j S.vac).toLp _)) ((j : ℝ)^d) := by
  obtain ⟨C, hC, hPrice⟩ := highPacket_axis_prices S m
  obtain ⟨G, hG, hUnit⟩ := axisOccupation_unitPrices (2*m)
  let p := (m+2) * 2 * m
  let q := (2*m+1) * Fintype.card (Fin 40)
  let s := 3 * Fintype.card (Fin 40)
  let a : Fin 40 → ℕ := fun _ => 1
  let M := (G*C)^s * wt a ^ q
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨p*s+1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N] with j hj hjN E T hT hPacket hDistinct
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  let e := packetAmp c E j
  have hShift := Fields.packet_shift e (fun i => (hPacket i).1)
    (fun i => (hPacket i).2.1) hDistinct
  obtain ⟨D, hD⟩ := Fields.ordinary_ladders σ S β hx w hShift
  have hStone (f : Amp) (hf : Amplitude f) := Fields.field_ordinary x σ S β hx w hf
  have hP := hPrice hj₁ E (fun i =>
    ⟨(hPacket i).1, (hPacket i).2.1, fun k hk => ⟨((hPacket i).2.2 k hk).1,
      ((hPacket i).2.2 k hk).2.1⟩⟩) hShift
  let Cj := C * (j : ℝ)^p
  have hCj : 1 ≤ Cj :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hj₁)
  have hPrices := hUnit (x := x) (S.jointEnergy c.hbar 1)
    (S.joint_nonnegative c.quantum zero_le_one) m Cj hCj S.displacement w.freeΦ hStone
    (fun h => ⟨ordinaryPlane S h, fun _ => rfl⟩) hShift D hD hP
  have hVac : (S.jointEnergy c.hbar 1).graphBound m S.vac 1 :=
    ⟨S.vac, relativeEntry_vacuum_joint_graph S c.hbar m, S.vac_norm.le⟩
  have hB := hPrices a 0 hVac
  have hRead := hT.packet_matrixUnit_vacuum (w := w) E hPacket hDistinct D
    (fun i => hStone _ (hShift.1 i).1) (fun i => hStone _ (hShift.1 i).2) hD
    (packet_vector_memLp E j S.vac) 0
  rw [ite_eq_left rfl] at hRead
  rw [← hRead]
  refine PlanePrice.bound_enlarge hB ?_
  change (G*Cj)^s * wt a ^ q * wt (0 : Fin 40 → ℕ)^q * 1 ≤ _
  simp only [OccupationSeries.wt_zero, one_pow, mul_one]
  have hMj : M ≤ (j : ℝ) := hN.trans (by exact_mod_cast hjN)
  calc
    _ = M * (j : ℝ)^(p*s) := by
      dsimp only [Cj, M]
      simp only [mul_pow, pow_mul]
      ring
    _ ≤ (j : ℝ) * (j : ℝ)^(p*s) := mul_le_mul_of_nonneg_right hMj (by positivity)
    _ = _ := by rw [pow_succ, mul_comm]

end QG.Scalar.Measurements.Laboratory
