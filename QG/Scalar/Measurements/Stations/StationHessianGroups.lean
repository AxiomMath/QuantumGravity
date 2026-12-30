import QG.Scalar.Measurements.Survey.Rim.StationHessian
import QG.Scalar.Measurements.Stations.Pulses.StationCentralSpan
import QG.Scalar.Measurements.Stations.Writing.StationWriterGap

/-! Central quadratures and diagonal energy tests on the same physical
oscillator frame used by the pulse. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open private l2Limit_unique from QG.Scalar.Fields.Peierls.WaitMarkedTangent

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L : ℝ} {H : Harmonics} {P : Prior e χ b H} {ι : Type} [Fintype ι]

/-- Instantaneous energy representative after undoing the physical dilation. -/
def stationColumnEnergy (L : ℝ) (T : OscFrame w ι) (i : AxisIndex ι) :=
  toEnergy c (dilate L⁻¹ (axis T i))

omit [Fintype ι] in
private theorem stationColumn_valid (hL : 0 < L) (T : OscFrame w ι) (i : AxisIndex ι) :
    Amplitude (dilate L⁻¹ (axis T i)) := by
  apply dilate_valid (inv_pos.mpr hL)
  rcases i with ⟨i,_|_⟩
  · exact (T.skew.1 i).1
  · exact (T.skew.1 i).2

theorem stationGroup_derivative (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box) {t : ℝ}
    (ht : t ∈ Ioo 0 P.time) (hL : 0 < L) (T : OscFrame w ι) (I : Finset ι)
    (hs : ∀ j : AxisIndex ↥I, SmoothEnergy (stationColumnEnergy L T (j.1.val,j.2))) :
    let z := P.z θ.val
    let R := fun s => S [(z,s)]
    let G := returnedGroup w S z L t T I
    ∀ j, L2Limit (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹ • (G s j - G 0 j))
      (stationInverseVelocity F (energyData c z) R t (dilate L⁻¹ (axis T (j.1.val,j.2)))) := by
  intro z R G j
  simp only [G,returnedGroup,add_zero]
  exact stationPrior_derivative hF θ ht (stationColumn_valid hL T _) (hs j)

theorem stationGroupCentral_exists (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box) {t : ℝ}
    (ht : t ∈ Ioo 0 P.time) (hL : 0 < L) (lab : Apparatus x) (T : OscFrame w ι) (I : Finset ι)
    (hs : ∀ j : AxisIndex ↥I, SmoothEnergy (stationColumnEnergy L T (j.1.val,j.2))) :
    Nonempty (Central (w := w) lab (returnedGroup w S (P.z θ.val) L t T I)) :=
  stationReturnedGroupCentral_exists lab S _ hL _ T I _ (stationGroup_derivative hF θ ht hL T I hs)

/-- Every realization of the central quadratic gives the same tests
on these columns, including after changing the apparatus levels. -/
theorem stationGroup_energy_bounds (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ t ∈ Ioo 0 P.time, ∀ L > 0, ∀ {ι : Type} [Fintype ι] (lab : Apparatus x)
        (T : OscFrame w ι) (I : Finset ι),
      (∀ j : AxisIndex ↥I, SmoothEnergy (stationColumnEnergy L T (j.1.val,j.2))) →
      let G := returnedGroup w S (P.z θ.val) L t T I
      ∀ B : Central (w := w) lab G, ∀ j,
        let q := stationColumnEnergy L T (j.1.val,j.2)
        c.hbar⁻¹ * normAmp q ^ 2 ≤ 2 * (pairAmp (G 0 j) (stationVelocity B j)).im ∧
        normAmp (stationVelocity B j) ^ 2 ≤ M * (normAmp q * xNorm 1 q) := by
  obtain ⟨δ,hδ,M,hM,h⟩ := stationHessian_bounds hF
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P θ hz t ht L hL ι _ lab T I hs G B j q
  have he := l2Limit_unique (B.derivative j) (stationGroup_derivative hF θ ht hL T I hs j)
  change stationVelocity B j =ᵐ[volume] _ at he
  rw [normCongr he,realFrame_pair_congr EventuallyEq.rfl he]
  simp only [G,returnedGroup,add_zero]
  exact h θ hz t (Ioo_subset_Icc_self ht) _ (stationColumn_valid hL T _) (hs j)

open QG.ScalarModel.Shares QG.ScalarModel.Stations in
/-- The central data consumed by the calibrated writer are obtained
before charging the battery. The two remaining diagonal estimates
refer only to the energy moments of the installed columns. -/
theorem stationWriter_energy (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ t ∈ Ioo 0 P.time, ∀ L > 0, ∀ {N : ℕ} (k : Scale N) (lab : Apparatus x)
        (T : OscFrame w k.Ports) {R κ C : ℝ}, 0 ≤ R →
      1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
      1 ≤ C → stationGapCap R k.level ≤ C →
      (∀ i, let q := stationColumnEnergy L T i
        SmoothEnergy q ∧ c.hbar*κ*((N:ℝ)/b) ≤ normAmp q ^ 2 ∧
          M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      let G := fun j => returnedGroup w S (P.z θ.val) L t T (groupAt k j none)
      (∀ j, stationSynthesisBound (G j 0) R) →
      ∃ Q : ∀ j, Central (w := w) lab (G j), ∀ j,
        let scale := (N:ℝ)*k.m/(b*k.s)
        let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
        scale/C ≤ gap ∧ gap ≤ C*scale := by
  obtain ⟨δ,hδ,M,hM,h⟩ := stationGroup_energy_bounds (w := w) hF
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P θ hz t ht L hL N k lab T R κ C hR hlevel hC hCap hm G hs
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  let Q (j : Fin k.s) : Central (w := w) lab (G j) :=
    Classical.choice (stationGroupCentral_exists hF θ ht hL lab T (groupAt k j none)
      (fun _ => (hm _).1))
  refine ⟨Q,fun j => ?_⟩
  have hq := h θ hz t ht L hL lab T (groupAt k j none) (fun _ => (hm _).1) (Q j)
  refine stationWriter_gap (Q j) (stationReturnedGroup_shift S (P.z θ.val) hL t T _)
    hb hR (hs j) ?_ ?_ hlevel hC hCap
  · intro i
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      ((hq i).2.trans (hm _).2.2)
  · intro i
    refine le_trans ?_ (hq i).1
    rw [← div_eq_inv_mul, le_div_iff₀ c.quantum]
    exact le_trans (by ring_nf; exact le_rfl) (hm (i.1.val,i.2)).2.1

end QG.Scalar.Measurements.Stations
