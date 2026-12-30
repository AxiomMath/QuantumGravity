import QG.Scalar.Scattering.Radial.RadialMotionGeometry
import QG.Scalar.Scattering.Radial.RadialKernelReflection
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals

/-! Coarea and spin-bracket covariance for the active entries. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Boson Recognition QG.Scalar.Binding
open private reserveRotateFour reserve_total_rotate reserve_massShell_rotate reserve_spinMix_transport
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private conservation_preserving from QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
open private conservation_changeVariables coareaWeight from QG.Scalar.Scattering.PhaseSpace.Invariance

private def shellPair (S : RadialMotion) (r s : ℕ) : (Shell r × Shell s) ≃ₜ (Shell r × Shell s) :=
  (S.shell r).toHomeomorph.prodCongr (S.shell s).toHomeomorph

private theorem shellPair_preserving (S : RadialMotion) {r s : ℕ}
    {μ : Measure (Shell r × Shell s)} (hμ : Conservation μ) :
    MeasurePreserving (shellPair S r s) μ μ := by
  let R := S.rotation
  let e := shellPair S r s
  have heq (z : Shell r × Shell s) : e z = (R ∘ z.1, R ∘ z.2) := rfl
  have he : MeasurePreserving e volume volume :=
    (S.shell_preserving r).prod (S.shell_preserving s)
  have hm (z : Shell r × Shell s) :
      (massShell (e z).1 ∧ massShell (e z).2) ↔ massShell z.1 ∧ massShell z.2 := by
    simp only [heq, reserve_massShell_rotate]
  have hon {n : ℕ} (k : Shell n) : onShell (R ∘ k) = onShell k := by
    simp [onShell, legMeasure, R.norm_map]
  have hnorm (P Q : Four) : ‖reserveRotateFour R P - reserveRotateFour R Q‖ = ‖P - Q‖ := by
    change max ‖P.1 - Q.1‖ ‖R P.2 - R Q.2‖ = max ‖P.1 - Q.1‖ ‖P.2 - Q.2‖
    rw [← map_sub, R.norm_map]
  have hw (ε : ℝ) (z : Shell r × Shell s) : coareaWeight ε (e z) = coareaWeight ε z := by
    simp only [heq, coareaWeight, hon, deltaApprox, reserve_total_rotate, hnorm]
  exact conservation_preserving hμ hμ e hm
    (conservation_changeVariables hμ hμ e he (fun z => (hm z).mp) hw)

private theorem bracket_motion (S : RadialMotion) (c : Constants) {r s : ℕ}
    (K : KernelRS r s) (href : RadialReflections K) (hrot : RotationLaw K)
    {p : Shell r} {q : Shell s} (hp : massShell p) (hq : massShell q) (hc : total p = total q)
    (ho : Canonical.ActiveBands.OffPairPoles r s p q) {u : Sector r} {v : Sector s}
    (hu : SpinScreened p (u p)) (hv : SpinScreened q (v q)) :
    spinBracket (K (S.shell r p) (S.shell s q))
      (S.onSector c u (S.shell r p)) (S.onSector c v (S.shell s q)) =
      S.scalar (spinBracket (K p q) (u p) (v q)) := by
  cases S with
  | sign =>
    change spinBracket (K p q)
        (fun i => RowSign.weight i * u p i) (fun j => RowSign.weight j * v q j) =
      spinBracket (K p q) (u p) (v q)
    unfold spinBracket
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, radialWeight_conj]
    calc
      _ = conj (v q j) * ((RowSign.weight i * RowSign.weight j) * K p q i j) * u p i := by ring
      _ = _ := by rw [(href p q i j).1]
  | mate =>
    change spinBracket (K (-p) (-q)) (fun i => conj (u (-(-p)) i))
        (fun j => conj (v (-(-q)) j)) =
      conj (spinBracket (K p q) (u p) (v q))
    simp only [neg_neg, spinBracket, map_sum, map_mul, starRingEnd_self_apply, (href _ _ _ _).2]
  | spatial y =>
    change spinBracket (K p q) (fun i => character c.hbar (0,y) (total p) * u p i)
        (fun j => character c.hbar (0,y) (total q) * v q j) =
      spinBracket (K p q) (u p) (v q)
    rw [← hc]
    let χ := character c.hbar (0,y)
    have hχ : star χ * χ = 1 := by
      rw [← charNeg, ← charAdd, neg_add_cancel, charZero]
    have he : conj (χ (total p)) * χ (total p) = 1 := congrFun hχ (total p)
    unfold spinBracket
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change conj (χ (total p) * v q j) * K p q i j * (χ (total p) * u p i) = _
    rw [map_mul]
    calc
      _ = (conj (χ (total p)) * χ (total p)) * (conj (v q j) * K p q i j * u p i) := by ring
      _ = _ := by rw [he, one_mul]
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    have hshell {n : ℕ} (k : Shell n) :
        (RadialMotion.rotate A hA).shell n k = momentumMap A ∘ k := by
      funext i
      change R (k i) = (A.L (nullVec (k i))).2
      rw [vacancyLorentzRotation_apply A hA]
      rfl
    have hsector {n : ℕ} (f : Sector n) (k : Shell n) :
        (RadialMotion.rotate A hA).onSector c f ((RadialMotion.rotate A hA).shell n k) =
          BindingSourceRotation.spinMix R (f k) := by
      have h : vacancyShellIsometry R.symm n ((RadialMotion.rotate A hA).shell n k) = k :=
        funext fun i => R.symm_apply_apply (k i)
      change BindingSourceRotation.spinMix R (f (vacancyShellIsometry R.symm n
        ((RadialMotion.rotate A hA).shell n k))) = _
      rw [h]
    rw [hsector, hsector, reserve_spinMix_transport A hA hu, reserve_spinMix_transport A hA hv,
      hshell, hshell]
    exact (hrot A hA p q hp hq hc ho).bracket (u p) (v q)

end QG.Scalar.Scattering.RadialMotion
