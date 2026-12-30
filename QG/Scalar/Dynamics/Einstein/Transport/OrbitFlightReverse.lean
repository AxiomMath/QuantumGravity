import QG.Scalar.Fields.Reconstruction.SourceFlight
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightZero
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRestart

/-! Backward transfer of vanishing particle energy and a positive exit bound. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Vanishing particle energy transfers from the exit to the entrance
by applying the signed flight comparison at the opposite dates. -/
theorem orbit_flight_reverse {c : Constants} {x : Realized c} {S : Sectors x.H} {f : Factors x}
    {L t : ℕ → ℝ} {q p : ℕ → Amp} {W : ℕ → Tangent}
    (hF : x.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ 1 1)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hq : FittedCentre c L q) (hp : FittedCentre c L p)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (t n) (q n) (p n)) W)
    (hZero : Tendsto (fun n => normAmp (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (q n)) atTop (𝓝 0) := by
  have hReverse : (fun n => (particleFlight f S (L n) (t n) (q n) (p n)).symm) =
      fun n => particleFlight f S (L n) (-t n) (p n) (q n) := by
    funext n
    apply LinearIsometryEquiv.ext
    intro v
    simp only [particleFlight, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply, physicalWait_symm, mul_neg]
  have hCut := hFlight.symm hL
  rw [hReverse] at hCut
  exact orbit_flight_zero hF hOrder hL hl hp hq hCut hZero

/-- A positive restart limit forces a positive lower bound on the outgoing
particle energy amplitude along the tail. -/
theorem orbit_exit_floor {c : Constants} {X : Realized c} {e : Canonical.Background X}
    {U : Set History} {S : Sectors X.H} {f : Factors X} {A : Shear c}
    {L s : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p : ℕ → Amp} {u : Amp} {t : ℝ} {R W : ℕ → Tangent}
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (w : Windows) (hL : Tendsto L atTop atTop)
    (b : OrbitRestart e U L d h i a u t) (hu : 0 < xNorm 6 u)
    (start : OrbitStart f A S hl a q R) (hp : BroadEntry c L (fun _ => 1) p)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (s n)
      (toEnergy c (q n)) (toEnergy c (p n))) W) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ normAmp (toEnergy c (p n)) := by
  let P (n : ℕ) := normAmp (toEnergy c (p n))
  by_contra hFloor
  have hFrequent (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, P n < ε := by
    by_contra hNot
    have hEventually : ∀ᶠ n in atTop, ε ≤ P n := by
      simpa only [not_frequently, not_lt] using hNot
    exact hFloor ⟨ε, hε, hEventually⟩
  have hCluster : MapClusterPt 0 atTop P :=
    (nhds_basis_Ioo (0 : ℝ)).mapClusterPt_iff_frequently.mpr
      (fun ⟨l, r⟩ ⟨hl, hr⟩ =>
        (hFrequent r hr).mono fun n hn => ⟨hl.trans_le (Real.sqrt_nonneg _), hn⟩)
  obtain ⟨φ, hφ, hPZero⟩ := hCluster.tendsto_subseq
  have hTop := hφ.tendsto_atTop
  have hScale := hL.comp hTop
  have hStart := start.subseq hφ
  have hExit := hp.subseq hTop
  have hQFit := (orbit_entry_labels w hScale hStart.entry).1
  have hPFit := (orbit_entry_labels w hScale hExit).1
  have hCut := hFlight.subseq hφ (.of_forall fun n => (hl n).le)
  have hQZero := orbit_flight_reverse hF hOrder hScale (fun n => hl (φ n))
    hQFit hPFit hCut hPZero
  have hQTwo := orbit_entry_all_zero w hScale hStart.entry hQZero 2
  have hAZero := hStart.zero w hScale hQTwo 6
  have hANorm := orbit_norm_limit (fun n => b.fit.fitted.smooth (φ n) 6) (b.smooth 6)
    ((b.close 6).comp hTop)
  exact hu.ne' (tendsto_nhds_unique hANorm hAZero)

end QG.Scalar.Dynamics.Einstein
