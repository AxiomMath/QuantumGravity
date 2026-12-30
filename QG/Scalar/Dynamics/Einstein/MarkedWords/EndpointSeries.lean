import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointColumn
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.IncidentDyads

/-! `sp:II:letters`, summing the columns. The lower alternative is summed at ordinary order
23/15 before the inverse placement. All remaining columns miss the placement and use the
two nested caps. -/

noncomputable section
open Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private capped_marked_sum from QG.Scalar.Dynamics.Einstein.MarkedWords.BankSynthesis
open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {K p P : ℝ} {v : completedHilbert.E}

def IncidentSeries (R : ShiftRows c) (p K : ℝ) (v : completedHilbert.E) (P : ℝ) : Prop :=
  ∃ z, HasSum z v ∧ (∀ j, R.Under (K*r j) (z j)) ∧ DyadicBudget p z P

/-- Charge the dyadic sum once, at the ordinary price or at the input
price of the first increase. -/
def EndpointSeries (R : ShiftRows c) (p K : ℝ) (v : completedHilbert.E) (P : ℝ) : Prop :=
  ∃ z, HasSum z v ∧ (∀ j, R.EndpointColumn K j (z j)) ∧ DyadicBudget p z P

theorem IncidentSeries.endpoint (h : R.IncidentSeries p K v P) : R.EndpointSeries p K v P := by
  obtain ⟨z,hs,hz,hp⟩ := h
  exact ⟨z,hs,fun j => Or.inl (hz j),hp⟩

theorem IncidentSeries.ordinary (R : ShiftRows c) (hK : 1 ≤ K) (hp : 0 ≤ p)
    {y : completedHilbert.E} (hy : Graph ((base c).F.energy.power p) v y) :
    R.IncidentSeries p K v ((2:ℝ)^p * ‖y‖) := by
  obtain ⟨z,hs,hcap,hPrice⟩ := incident_dyads hp hy
  refine ⟨z,hs,fun j => ?_,hPrice⟩
  intro n
  have hRead := face_energy_read (c := c) (measurableSet_Iic (a := r j)) (z j) n
  have hj := hcap j
  unfold ShiftCap at hj
  rw [hj] at hRead
  filter_upwards [hRead] with k hk σ hσ
  left
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (r_one_le j)) hK)
  by_contra h
  exact hσ ((hk σ).trans (ite_eq_right h))

theorem Enclosed.mixed_series (hr : R.Enclosed) (hK : 1 ≤ K)
    {V : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (hV : PowerOrderOn (base c).F.energy V.symm univ (23/15) 1) :
    ∃ C ≥ (1:ℝ), ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P → R.EndpointSeries (23/15) K v P →
      ResponseCutMixedBound (base c) completedSectors ((base c).J (V.symm v)) (C * P) := by
  obtain ⟨D,hD,B,hB,split⟩ := hr.endpoint_split hK
  obtain ⟨M,hM,hCaps⟩ := ClippedCaps.removal (c := c) hB
  obtain ⟨A,hA,caps⟩ := response_group_caps (x := base c) completedSectors rfl hM
  obtain ⟨W,hW,inverse⟩ := hV
  have hD₀ := zero_le_one.trans hD
  let F := 2 * (1 + D)^(23/15 : ℝ)
  let G := 1 + W*F
  have hG : 1 ≤ G := le_add_of_nonneg_right (by dsimp only [F]; positivity)
  refine ⟨A*G,one_le_mul_of_one_le_of_one_le hA hG,?_⟩
  rintro v P hP ⟨z,hs,hz,hPrice⟩
  choose u y he hu hy hShell huN hyN using fun j => split j (z j) (hz j)
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE : E.nonnegative := (elementaryBoundary c).free.positive
  obtain ⟨w,hw,q,hq,hqN⟩ := capped_marked_sum (H := completedHilbert) E hE
    (by norm_num : (0:ℝ) ≤ 23/15) (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    hD₀ hP u (fun j => by rw [Real.rpow_one]; exact hu j) (hPrice.lower huN)
  have hSum : HasSum y (v-w) :=
    (hs.sub hw).congr_fun fun j => by rw [he j,add_sub_cancel_left]
  have hFixed : V.symm (v-w) = v-w :=
    (hSum.map V.symm V.symm.continuous).unique
      (hSum.congr_fun fun j => V.symm_apply_eq.mpr (hFix _ (hy j)).symm)
  have hError : V.symm v - ∑' j, y j = V.symm w := by
    rw [hSum.tsum_eq,← hFixed,← map_sub,sub_sub_cancel]
  have hGP : P ≤ G*P := le_mul_of_one_le_left hP hG
  rw [mul_assoc]
  apply caps (v := y) (hP.trans hGP) (fun j => (hCaps (r_one_le j) _ (hShell j)).1)
    (fun j => (hCaps (r_one_le j) _ (hShell j)).2)
    (fun I => (hPrice.lower hyN I).trans (pow_le_pow_left₀ hP hGP 2))
  erw [hError]
  obtain ⟨p,hp,hpN⟩ := inverse w (mem_univ _) q hq
  refine ⟨p,hp,hpN.trans ?_⟩
  calc
    _ ≤ W * (F*P) := mul_le_mul_of_nonneg_left hqN hW
    _ ≤ G * P := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP

end QG.Scalar.Dynamics.Radiation.ShiftRows
