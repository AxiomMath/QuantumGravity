import QG.Scalar.Fields.Flight.Instruments.FlightCompactBound
import QG.Scalar.Fields.Flight.Optics.FlightEnergyBaire
import QG.Scalar.Fields.Flight.Optics.FlightEnergyRead
import QG.Scalar.Fields.Flight.Optics.FlightIncidentSum
import QG.Scalar.Fields.Flight.Optics.FlightIncidentTrace

/-! The weighted real trace bound on the installed positive inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

private theorem moment_cost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y u : H) {a B : ℝ} (ha : 0 ≤ a) (h : |⟪y,u⟫_ℝ| ≤ B*a) :
    |⟪x,u⟫_ℝ| ≤ max B ‖u‖ * (a + dist x y) := by
  have hDiff : |⟪x,u⟫_ℝ - ⟪y,u⟫_ℝ| ≤ max B ‖u‖ * dist x y := by
    rw [← inner_sub_left,dist_eq_norm,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  rw [mul_add]
  have hSum := abs_add_le ⟪y,u⟫_ℝ (⟪x,u⟫_ℝ - ⟪y,u⟫_ℝ)
  rw [add_sub_cancel] at hSum
  exact hSum.trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)) hDiff)

/-- Smooth compact-source tests give a single loss of derivatives on
all moment kernels. The distance term allows arbitrary energy-dense
approximants, with no constraints on their moments. -/
theorem flight_green_trace {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b δ C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (hd : Canonical.Regular e (stripHistory z τ)) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ) :
    let D := P.realize hχ hz
    FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∀ V : Inverse modes D true C, V.read = W.read modes →
    ∃ K ≥ (0:ℝ), ∃ (j : ℕ) (N : Submodule ℝ FaceOneBody),
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K j ∧
        ∀ G (hG : completed D.B G), faceOneBodyOfAmp (V.f G) (V.norm G hG).1 ∈ N := by
  intro D hCert hc W hU V hV
  obtain ⟨T,hT,hLabel,hSmooth⟩ := flight_energy_read P hχ hz B hLift hRadius hd
    hδ htime hsize V.strict hCert hc W hU
  have hb := D.regular.2.2.2.2.2.2.1
  obtain ⟨B₀,hB₀,hSum⟩ := flight_incident_sum hb
  let Index := {n : ℕ // 0 < n}
  choose ι hι M hCard hKernel using fun n : Index => hSum n.val n.property
  let rows := {r : Index × stationFlatDomain D.B // r.1.val = 1 ∨ M r.1 r.2 = 0}
  have hf (F : stationFlatDomain D.B) : energyDomain true D.B F.val :=
    faceEnergyDomain_smooth hb (stationFlatDomain_mem_iff.mp F.property).1
  let weight (r : rows) := halfNorm r.val.2.val / (r.val.1.val:ℝ)^5
  have hw (r : rows) : 0 ≤ weight r :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  let cost (q : rows × StationCompactSource D) := weight q.1 +
    dist (facePosition hb (W.read_energy modes q.2)) (facePosition hb (hf q.1.val.2))
  let test (q : rows × StationCompactSource D) := T q.2
  have hLin (q : rows × StationCompactSource D) (a w : Label) (t : ℝ) :
      test q (coordinates 2 (energyData c (a + t • w))) =
        test q (coordinates 2 (energyData c a)) + t * test q (coordinates 2 (energyData c w)) := by
    simp only [test,hLabel,amplitude_add_label]
    rw [pair_add_left (amplitude_valid c.quantum a) (amplitude_valid c.quantum (t • w))
      (W.incident_valid q.2)]
    simp only [amplitude_smul_label,← Complex.coe_smul,pair_smul_left,
      Complex.conj_ofReal,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
  have hPoint (v : Amp) (hv : SmoothEnergy v) :
      ∃ L ≥ (0:ℝ), ∀ q, |test q (coordinates 2 v)| ≤ L * cost q := by
    obtain ⟨u,Z,L,hL,hZ,hF,hJ⟩ := hSmooth v hv
    refine ⟨max (B₀*L) ‖u‖,(norm_nonneg _).trans (le_max_right _ _),?_⟩
    rintro ⟨r,J⟩
    change |T J (coordinates 2 v)| ≤ _
    rw [hJ]
    refine moment_cost _ _ _ (hw r) ?_
    have h := hKernel r.val.1 r.val.2 r.property Z L hL hZ
    rw [hF (hf r.val.2)] at h
    exact h.trans_eq (by dsimp [weight]; ring)
  obtain ⟨j,L,hL,hBound⟩ := flight_energy_baire c test cost
    (fun q => add_nonneg (hw q.1) dist_nonneg) (fun q => hT q.2) hLin hPoint
  have hMom (n : Index) (F : stationFlatDomain D.B) (hF : n.val = 1 ∨ M n F = 0)
      (w : Label) : |(pairAmp (amplitude c.hbar w) (V.f F.val)).im| ≤
        L / (n.val:ℝ)^5 * halfNorm F.val * xNorm j (energyData c w) := by
    let r : rows := ⟨(n,F),hF⟩
    refine (flight_compact_bound W V hV (hf F) w (weight r) L (xNorm j (energyData c w)) ?_).trans_eq
      (by dsimp [weight,r]; ring)
    intro J
    rw [← hLabel]
    exact hBound (r,J) w
  obtain ⟨K,hK,N,hN,hNuclear,hImage⟩ := flight_incident_trace (j := j) V hL
    (fun n hn => ⟨ι ⟨n,hn⟩,hι _,M _,hCard _,hMom ⟨n,hn⟩⟩)
  exact ⟨K,hK,j+1,N,hN,hNuclear,hImage⟩

end QG.Scalar.Fields
