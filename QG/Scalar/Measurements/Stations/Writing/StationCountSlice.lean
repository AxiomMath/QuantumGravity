import QG.Scalar.Measurements.Stations.Writing.StationCountRow
import QG.Scalar.Measurements.Stations.Writing.StationCountStone
import QG.Scalar.Measurements.Stations.Writing.StationCountVacuum

/-! The normalized annihilator on each slice of a reached vacuum column. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H K Y : Hilbert} {S : Sectors H} {J : Split H K Y}
    {A : Op Y} {C : ℝ}

namespace StationWeylCost

/-- This also controls each individual displacement change on the
ordinary reached path, even if it contains a bounded insertion. -/
theorem vacuum (h : StationWeylCost S J A C) {f : Amp} (hf : Amplitude f) (z : K.E) (t : ℝ) :
    let u := A (J.pair S.vac z)
    ‖stationWeyl S J (t • f) u - u‖ ≤ (C+‖A‖)*normAmp f*‖z‖*|t| := by
  intro u
  let v := J.pair S.vac z
  let W := stationWeyl S J (t • f)
  have hv : ‖v‖ = ‖z‖ := by simp only [v,pairNorm,S.vac_norm,one_mul]
  have h₁ := h.single (Fields.line_valid hf t) v
  rw [normAmp_real_smul t hf,hv] at h₁
  have h₂ : ‖A (W v) - u‖ ≤ ‖A‖ * (normAmp f * ‖z‖ * |t|) := by
    change ‖A (W v) - A v‖ ≤ _
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((stationCountVacuum S J hf z).1 t) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (W v)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The vacuum term vanishes on the two real lines jointly. The limit
therefore tests only the commutator, prior to summation over the screen. -/
theorem slice (h : StationWeylCost S J A C) {f : Amp} (hf : Amplitude f)
    (L₀ : QG.Scalar.Laboratory.OneDateLadder S f) (z w : K.E) :
    let v := J.pair S.vac z
    let P := (pairWith J w).adjoint
    let q := stationCountQuotient S J f
    ∃ a b, L₀.graph (P (A v)) a b ∧
      Tendsto (fun t => P (q (A v) t - A (q v t))) (𝓝[≠] 0) (𝓝 a) := by
  intro v P q
  have hp (g : Amp) : P (stationWeyl S J g (A v)) = S.displacement g (P (A v)) :=
    pairWith_left_adjoint J (unitaryOp (S.displacement g)) w (A v)
  have hLip {g : Amp} (hg : Amplitude g) :
      ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖S.displacement (t • g) (P (A v)) - P (A v)‖ ≤ M * |t| := by
    refine ⟨‖P‖*((C+‖A‖)*normAmp g*‖z‖),Eventually.of_forall fun t => ?_⟩
    rw [← hp,← map_sub,mul_assoc ‖P‖]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.vacuum hg z t) (norm_nonneg _))
  obtain ⟨a,b,hg,hLim⟩ := stationCountStone L₀ (P (A v)) (hLip hf)
    (hLip (amplitude_smul Complex.I hf))
  have hZero : Tendsto (fun t => P (A (q v t))) (𝓝[≠] 0) (𝓝 0) := by
    have hv : Tendsto (q v) (𝓝[≠] 0) (𝓝 0) := (stationCountVacuum S J hf z).2
    have hA := ((P.comp A).continuous.tendsto _).comp hv
    rw [map_zero] at hA
    exact hA
  refine ⟨a,b,hg,?_⟩
  have hq : Tendsto (fun t => P (q (A v) t)) (𝓝[≠] 0) (𝓝 a) := by
    refine hLim.congr fun t => ?_
    simp only [q,stationCountQuotient,P.map_smul_of_tower (t⁻¹ : ℝ),map_smul,
      map_add,map_sub,hp]
  simpa only [map_sub,sub_zero] using hq.sub hZero

end StationWeylCost

end QG.Scalar.Measurements.Stations
