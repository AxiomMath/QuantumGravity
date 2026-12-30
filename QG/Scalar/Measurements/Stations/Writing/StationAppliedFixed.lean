import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterCommand
import QG.Scalar.Measurements.Stations.Writing.StationAppliedGroupExchange
import QG.Scalar.Measurements.Stations.Writing.StationEvolutionIdle
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand
import QG.Scalar.Measurements.Stations.Writing.StationBankInvariantEvolution

/-! The actual writer deviation preserves the common equipment tests. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ComplexConjugate
open private stationLeft_mul stationPull_commute from
  QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationOrdinary_pull_adjoint from QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE

private theorem stationFixed_pull_commute {H : Hilbert} (U : Unitary H H) {A Q : Op H}
    (hA : Commute A Q) (hU : Commute (unitaryOp U) Q) : Commute (pullOp U A) Q := by
  have h := stationPull_commute U hA
  rwa [stationPullOp_of_commutes hU.symm] at h

theorem stationAppliedFixed {c : Constants} {x : Realized c} {w : Field x}
    {N : ℕ} (k : Scale N) (D : StationBatteryData (Fin k.s) Unit)
    {S : History → Tangent} (z : Label) {l : ℝ} (hL : 0 < l)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    let key := stationWriterFlagKey k
    let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
    ∀ {H Y : Hilbert} (J : Split lab.H H Y)
      {T : OscFrame w k.Ports} {p : Finset k.Ports}
      {i : Fin k.s} {cap : ℕ} (A : StationBatteryExchange x D key hL T p i cap)
      (σ : ℝ) (h : ℝ → ℝ) (Q : Op lab.equipment) (E : Op Y),
    let Q' := lab.split.right.pull Q
    let level := stationLevelIndicator (ι := k.Ports) x D key hL i (true,())
    Commute A.cut Q' → Commute level Q' →
    (∀ a t, Commute (unitaryOp (stationCopyBattery lab l a t)) Q') →
    (∀ X, Commute (J.left.pull X) E) →
    let V := stationDateReturn sh sectors basis hx lab S z hL (2*σ) T p
    let G := stationOrdinaryCommand lab l 0 (2*σ) h A.cut (fun t => (V t).identify) True
    let Q₀ := J.left.pull Q' * E
    let B := fun s => stationWaitedCut J (V (2*σ+s)) A.cut l 0 (2*σ+s)
    let P := J.left.pull level
    ∀ U₀ : ℝ → Unitary Y Y, StationSolution (fun s => J.left.pull (G s)) 0 U₀ →
    let U₁ := fun s => U₀ (2*σ+s)
    let W := fun v => ∫ s in -σ..σ, deriv h s • (U₁ s).symm (B s (U₁ s v))
    (∀ t, Commute (unitaryOp (U₀ t)) Q₀) ∧
    ∀ (Δ : ℝ) (v : Y.E), Q₀ v = v →
    let X₀ := W v - Δ • (U₀ (3*σ)).symm (P (U₀ (3*σ) v))
    Q₀ X₀ = X₀ := by
  intro key lab H Y J T p i cap A σ h Q E Q' level hCut hLevel hBattery hE V G Q₀ B P U₀
    hSolution U₁ W
  let waited (s : ℝ) := pullOp (stationCopyBattery lab l 0 s) (pullOp (V s).identify A.cut)
  let scalar (s : ℝ) : ℂ := -Complex.I * (h (s-2*σ):ℂ)
  have hGForm (s : ℝ) : G s = scalar s • ((1 : Op lab.H) + waited s) :=
    ite_eq_left (show True from trivial)
  have hWaited (s : ℝ) : Commute (waited s) Q' := by
    have hReturn := stationPull_commute (V s).identify hCut
    rw [show pullOp (V s).identify Q' = Q' from (V s).equipment Q] at hReturn
    exact stationFixed_pull_commute _ hReturn (hBattery 0 s)
  have hLift (X : Op lab.H) (hX : Commute X Q') : Commute (J.left.pull X) Q₀ := by
    have hQ : Commute (J.left.pull X) (J.left.pull Q') := by
      show J.left.pull X * J.left.pull Q' = J.left.pull Q' * J.left.pull X
      rw [stationLeft_mul, stationLeft_mul, hX.eq]
    exact hQ.mul_right (hE X)
  have hGComm (s : ℝ) : Commute (J.left.pull (G s)) Q₀ := by
    apply hLift
    rw [hGForm]
    exact ((Commute.one_left Q').add_left (hWaited s)).smul_left _
  have hB (s : ℝ) : Commute (B s) Q₀ := hLift _ (hWaited (2*σ+s))
  have hP : Commute P Q₀ := hLift _ hLevel
  have hSkew (s : ℝ) : (J.left.pull (G s)).adjoint = -J.left.pull (G s) := by
    have hScalar : conj (scalar s) = -scalar s := by
      simp only [scalar, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul]
    have hWaitedAdjoint : (waited s).adjoint = waited s := by
      dsimp only [waited]
      rw [stationOrdinary_pull_adjoint, stationOrdinary_pull_adjoint, A.cutSelf.adjoint_eq]
    have hSum : ((1 : Op lab.H) + waited s).adjoint = (1 : Op lab.H) + waited s := by
      rw [map_add, ContinuousLinearMap.adjoint_one, hWaitedAdjoint]
    have hGAdjoint : (G s).adjoint = -G s := by
      rw [hGForm, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
        ContinuousLinearMap.star_eq_adjoint, Complex.star_def, hScalar, hSum, neg_smul]
    rw [← pullAdjoint J.left.toOperation, hGAdjoint, map_neg]
  have hEvol (t : ℝ) : Commute (unitaryOp (U₀ t)) Q₀ := by
    apply ContinuousLinearMap.ext
    intro v
    change U₀ t (Q₀ v) = Q₀ (U₀ t v)
    have hDerivative (s : ℝ) : HasDerivAt (fun r => Q₀ (U₀ r v))
        (J.left.pull (G s) (Q₀ (U₀ s v))) s := by
      have hSwap : J.left.pull (G s) (Q₀ (U₀ s v)) = Q₀ (J.left.pull (G s) (U₀ s v)) :=
        DFunLike.congr_fun (hGComm s).eq _
      rw [hSwap]
      exact (Q₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hSolution.2 s v)
    exact congrFun (skewODE_unique hSkew (fun s => hSolution.2 s (Q₀ v)) hDerivative
      (by rw [hSolution.1, hSolution.1])) t
  refine ⟨hEvol, ?_⟩
  intro Δ v hv X₀
  have hConjugate (s : ℝ) (C : Op Y) (hC : Commute C Q₀) :
      Q₀ ((U₀ s).symm (C (U₀ s v))) = (U₀ s).symm (C (U₀ s v)) := by
    have h := stationFixed_pull_commute (U₀ s) hC (hEvol s)
    calc
      Q₀ ((U₀ s).symm (C (U₀ s v))) = pullOp (U₀ s) C (Q₀ v) :=
        DFunLike.congr_fun h.symm.eq v
      _ = _ := by rw [hv]; rfl
  let integrand (s : ℝ) := deriv h s • (U₁ s).symm (B s (U₁ s v))
  have hIntegrand (s : ℝ) : Q₀ (integrand s) = integrand s := by
    change Q₀ (deriv h s • (U₀ (2*σ+s)).symm (B s (U₀ (2*σ+s) v))) = _
    rw [Q₀.map_smul_of_tower, hConjugate (2*σ+s) (B s) (hB s)]
  have hW : Q₀ (W v) = W v := by
    change Q₀ (∫ s in -σ..σ, integrand s) = ∫ s in -σ..σ, integrand s
    by_cases hi : IntervalIntegrable integrand volume (-σ) σ
    · rw [← Q₀.intervalIntegral_comp_comm hi]
      exact intervalIntegral.integral_congr (fun s _ => hIntegrand s)
    · rw [intervalIntegral.integral_undef hi, map_zero]
  change Q₀ (W v - Δ • (U₀ (3*σ)).symm (P (U₀ (3*σ) v))) = _
  rw [map_sub, Q₀.map_smul_of_tower, hW, hConjugate (3*σ) P hP]

end QG.Scalar.Measurements.Stations
