import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Scalar.Scattering.Products.PoleVacuumSingle
import QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryWords

/-! Exact vacuum covariance and the incoming central mean on the writer split. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Dynamics.Einstein (ordinaryVacuum)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} (w : Field x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar)

private def stationVacuumVector (f : Amp) : x.H.E :=
  (-Complex.I) • (packets x).single (Real.sqrt 2 • f)

private theorem stationQuadrature_scaledValid {f : Amp} (hf : Amplitude f) :
    Amplitude (Real.sqrt 2 • f) :=
  amplitude_smul (Real.sqrt 2 : ℂ) hf

include hF in
private theorem stationVacuumVector_graph {f : Amp} (hf : Amplitude f) :
    Graph (w.freeΦ (Real.sqrt 2 • f)).operator x.o (stationVacuumVector f) := by
  have h := w.ordinary _ (stationQuadrature_scaledValid hf)
  rw [hF] at h
  obtain ⟨y,hy,he⟩ := ordinary_single_graph (packets x) S hF (stationQuadrature_scaledValid hf) h
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  rw [ho]
  have hEq : y = stationVacuumVector f := by
    rw [stationVacuumVector, ← he, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact hEq ▸ hy

include hF w in
private theorem stationVacuumVector_centered {f : Amp} (hf : Amplitude f) :
    ⟪x.o, stationVacuumVector f⟫_ℂ = 0 := by
  obtain ⟨y,hy,hy0⟩ := ordinaryVacuum w S hF (stationQuadrature_scaledValid hf)
  rw [QG.Spectral.graphUnique (stationVacuumVector_graph w S hF hf) hy]
  exact hy0

private theorem stationVacuumVector_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪stationVacuumVector (x := x) f, stationVacuumVector (x := x) g⟫_ℂ = 2 * pairAmp f g := by
  have hs : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  rw [stationVacuumVector, stationVacuumVector, inner_smul_left, inner_smul_right,
    single_inner (packets x) (stationQuadrature_scaledValid hf) (stationQuadrature_scaledValid hg)]
  change conj (-Complex.I) * (-Complex.I * pairAmp ((Real.sqrt 2 : ℂ) • f) ((Real.sqrt 2 : ℂ) • g)) = _
  rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc _ _ (pairAmp f g), hs,
    map_neg, Complex.conj_I, neg_neg, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

include hF in
/-- The scaled ordinary vacuum quadratures have vanishing first
moments and the exact complex one-particle covariance. -/
theorem stationVacuumQuadratures {α : Type} (f : α → Amp) (hf : ∀ i, Amplitude (f i)) :
    ∃ y : α → x.H.E,
      (∀ i, Graph (w.freeΦ (Real.sqrt 2 • f i)).operator x.o (y i)) ∧
      (∀ i, ⟪x.o, y i⟫_ℂ = 0) ∧
      ∀ i j, (⟪y i, y j⟫_ℂ).re = 2 * (pairAmp (f i) (f j)).re := by
  refine ⟨fun i => stationVacuumVector (f i), fun i => stationVacuumVector_graph w S hF (hf i),
    fun i => stationVacuumVector_centered w S hF (hf i), fun i j => ?_⟩
  rw [stationVacuumVector_pair (hf i) (hf j)]
  norm_num [Complex.mul_re]

include hF in
/-- The incoming central mean is uniform on every unit encoded input. -/
theorem stationVacuumMean {ι : Type} [Fintype ι] {lab : Apparatus x} {G : ℝ → AxisIndex ι → Amp}
    (Q : Central (w := w) lab G) {K : Hilbert} (encode : Iso K lab.equipment)
    (v : K.E) (hv : ‖v‖ = 1) :
    Q.mean (lab.split.pair x.o (encode v))
      (∑ i, ∑ j, Q.coefficient i j * (2 * (pairAmp (Q.ambient i) (Q.ambient j)).re)) := by
  have hAmp (i : AxisIndex (Fin Q.modes)) : Amplitude (Q.ambient i) := by
    rcases i with ⟨i,_|_⟩
    · exact (Q.symplectic.1 i).1
    · exact (Q.symplectic.1 i).2
  obtain ⟨y, hy, _, hp⟩ := stationVacuumQuadratures w S hF Q.ambient hAmp
  refine ⟨fun i => lab.split.pair (y i) (encode v),
    fun i => Q.onProduct i x.o (encode v) (y i) (hy i), ?_⟩
  have he : ⟪encode v, encode v⟫_ℂ = 1 := by
    rw [encode.inner_map_map, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow]
  simp only [lab.split.inner, he, mul_one, hp]

end QG.Scalar.Measurements.Stations
