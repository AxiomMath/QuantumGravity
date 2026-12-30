import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedPass
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClosingChain
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedConfined

/-! `sp:II:letters`. When a marked factor acts, its difference from the identity is an
admissible input for the next block. At the last generator use the mixed graph on the full
sum. -/

noncomputable section
open Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Witness
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
open private ResponseCutMixedBound.add ResponseCutMixedBound.mono
  from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {K p P Q : ℝ}
    {X : Unitary completedHilbert completedHilbert} {v w : completedHilbert.E}

theorem IncidentSeries.add (hv : R.IncidentSeries p K v P) (hw : R.IncidentSeries p K w Q)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) : R.IncidentSeries p K (v+w) (2*(P+Q)) := by
  obtain ⟨u,hu,hUnder,hPrice⟩ := hv
  obtain ⟨z,hz,hUnder',hPrice'⟩ := hw
  exact ⟨fun j => u j+z j,hu.add hz,fun j => seed_add_support (hUnder j) (hUnder' j),
    hPrice.add hPrice' hP hQ⟩

theorem Confined.correction (hX : R.Confined (unitaryOp X - 1)) (hK : 1 ≤ K) :
    ∃ D ≥ (1:ℝ), ∀ {p P : ℝ} {v : completedHilbert.E}, R.EndpointSeries p K v P →
      R.IncidentSeries p D (X v-v) (2*P) := by
  obtain ⟨D,hD,step⟩ := hX.endpoint hK
  refine ⟨D,hD,?_⟩
  rintro p P v ⟨z,hs,hz,hPrice⟩
  refine ⟨fun j => X (z j) - z j,(hs.map X X.continuous).sub hs,fun j => step j _ (hz j),?_⟩
  apply hPrice.scale (by norm_num : (0:ℝ) ≤ 2)
  intro j
  exact (norm_sub_le _ _).trans_eq (by rw [X.norm_map,two_mul])

theorem Confined.after_pass (hX : R.Confined (unitaryOp X - 1)) (hK : 1 ≤ K)
    (hp : 1 ≤ p) :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P →
      R.Passed p K v P → R.IncidentSeries p D (X v-v) (C*P) := by
  obtain ⟨D,hD,step⟩ := hX.correction hK
  have hp₀ := zero_le_one.trans hp
  have hPow : 0 ≤ (2:ℝ)^p := by positivity
  refine ⟨D,hD,2*(2*2^p+2),by linarith,?_⟩
  rintro v P hP ⟨u,z,rfl,⟨y,hy,hyN⟩,hz⟩
  change completedHilbert.E at y
  change ‖y‖ ≤ P at hyN
  have hU := (IncidentSeries.ordinary R hK hp₀ hy).endpoint
  have hQ := (step hU).add (step hz.endpoint) (by positivity) (by positivity)
  rw [map_add,add_sub_add_comm]
  obtain ⟨a,ha,hUnder,hPrice⟩ := hQ
  refine ⟨a,ha,hUnder,fun I => (hPrice I).trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  have hw := mul_le_mul_of_nonneg_left hyN hPow
  calc
    _ ≤ 2*(2*(2^p*P)+2*P) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw
        (by norm_num)) le_rfl) (by norm_num)
    _ = _ := by ring

theorem Enclosed.mixed_pass (hr : R.Enclosed) (hK : 1 ≤ K)
    {V : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (hV : PowerOrderOn (base c).F.energy V.symm univ (23/15) 1) :
    ∃ C ≥ (1:ℝ), ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P → R.Passed (23/15) K v P →
      ResponseCutMixedBound (base c) completedSectors ((base c).J (V.symm v)) (C * P) := by
  obtain ⟨M,hM,mixed⟩ := hr.mixed_series hK hFix hV
  have hM₀ := zero_le_one.trans hM
  refine ⟨M*((2:ℝ)^(23/15:ℝ)+1),one_le_mul_of_one_le_of_one_le hM
    (le_add_of_nonneg_left (by positivity)),?_⟩
  rintro v P hP ⟨u,z,rfl,⟨y,hy,hyN⟩,hz⟩
  change completedHilbert.E at y
  change ‖y‖ ≤ P at hyN
  have hu := (IncidentSeries.ordinary R hK (by norm_num) hy).endpoint
  rw [map_add]
  erw [map_add (base c).J]
  refine ResponseCutMixedBound.mono (ResponseCutMixedBound.add (mixed (by positivity) hu)
    (mixed hP hz.endpoint)) ?_
  rw [mul_assoc M, add_mul,one_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hyN (by positivity)) le_rfl) hM₀

end QG.Scalar.Dynamics.Radiation.ShiftRows
