import QG.Scalar.Measurements.Stations.Ward.StationWardPolar
import QG.Scalar.Measurements.Stations.Rays.StationScalarPairing
import QG.Scalar.Measurements.Stations.Cells.StationRadialAdvanced
import QG.Scalar.Measurements.Stations.Cells.StationColumnAdvanced
import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Optics.StationRankPatch
import QG.Scalar.Measurements.Stations.Optics.StationLowSmooth
import QG.Scalar.Measurements.Stations.Rays.StationPolarSmooth

/-! Forced advanced tests on the registered Ward cone. -/

noncomputable section

open Metric Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

structure StationWardAdvanced {u v : QuotientPoint → ℝ}
    (C : StationRankCone D B θ u v H) (h : ℝ)
    (f : ModeIndex → QuotientPoint → ℝ) where
  scalar : ModeIndex → QuotientPoint → ℝ
  polar : StationPolarIndex → QuotientPoint → Duo
  ordinary : ∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
    (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
      ContDiffAt ℝ 2 (scalar j) q ∧
      stationWaveResidual (stationScalarPotential C.P (D.bondi θ b) u v j) (scalar j) q =
        f j q) ∧
    (∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 (scalar j) (s,0) ∧ scalar j (s,0) = 0) ∧
    ∀ q : QuotientPoint, -b ≤ q.1 → h ≤ q.1+q.2 → 0 ≤ q.2 → scalar j q = 0
  coupled : ∀ m : StationPolarIndex,
    (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
      ContDiffAt ℝ 2 (polar m) q ∧
      stationPolarOperator (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (stationPolarPotential C.P (D.bondi θ b) m.eigen) (polar m) q =
          fun i => f (seedMasterHighPair m.1.property m.2 i) q) ∧
    (∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 (polar m) (s,0) ∧ polar m (s,0) = 0) ∧
    ∀ q : QuotientPoint, -b ≤ q.1 → h ≤ q.1+q.2 → 0 ≤ q.2 → polar m q = 0

theorem StationRankBox.wardAdvanced (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {h : ℝ} (hh : 0 < h) (hb : h < b) (f : ModeIndex → QuotientPoint → ℝ)
    (hf : ∀ j, ContDiff ℝ 2 (f j) ∧ HasCompactSupport (f j))
    (hn : ∀ j, ∀ q : QuotientPoint, q.2 < 0 → f j q = 0)
    (hs : ∀ j, ∀ q : QuotientPoint, h ≤ q.1+q.2 → f j q = 0) :
    Nonempty (StationWardAdvanced C h f) := by
  classical
  obtain ⟨Ω, ho, hΩ, hQ, hu, hv⟩ := R.patch (hh.trans hb) hθ
  have hStart (s : ℝ) (hs : 0 ≤ s) : -b ≤ s := by linarith
  have hRadius (q : QuotientPoint) (ht : 0 ≤ q.1) (hq : q.1+q.2 ≤ b) :
      q.2 ≤ h - (-b) := by linarith
  have hWindow : -b < h := by linarith
  let V := stationScalarPotential C.P (D.bondi θ b) (fun q => R.u (θ,q)) (fun q => R.v (θ,q))
  have scalar (j : ModeIndex) : ∃ Y : QuotientPoint → ℝ,
      (j.type = .odd ∨ j.degree < 2) →
        (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
          ContDiffAt ℝ 2 Y q ∧ stationWaveResidual (V j) Y q = f j q) ∧
        (∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) ∧
        ∀ q : QuotientPoint, -b ≤ q.1 → h ≤ q.1+q.2 → 0 ≤ q.2 → Y q = 0 := by
    by_cases hOrd : j.type = .odd ∨ j.degree < 2
    · have coeff : ∃ (n : ℕ) (O : Set QuotientPoint), IsOpen O ∧
          (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 ≤ q.2 → q ∈ O) ∧
          ∃ W : QuotientPoint → ℝ, ContDiffOn ℝ ∞ W O ∧
            ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
              V j q = (n:ℝ)*(n+1)/q.2^2 + W q := by
        unfold V stationScalarPotential
        split
        · refine ⟨j.degree, Ω, ho, hΩ, _,
            ((contDiffOn_const (c := QG.ScalarModel.Null.angular j)).mul hu).add hv, ?_⟩
          intro q _ _ hx
          simp only [stationWavePotential, QG.ScalarModel.Null.angular, id_eq]
          field_simp [hx.ne']
          ring
        · rename_i hj
          exact ⟨order true j,
            C.chart.lowSmooth hχ C.hz C.L C.inside ho hΩ hQ hu j (hOrd.resolve_left hj)⟩
      obtain ⟨n, O, hO, hCone, W, hW, hPotential⟩ := coeff
      obtain ⟨ψ, _, _, _, hOne, hExtend⟩ := stationWavePatch (l := 0) (b := b) hO hCone
      obtain ⟨hW', hcW'⟩ := hExtend W hW
      obtain ⟨Y, hWave, hAxis, hFuture⟩ :=
        stationRadialAdvanced n (l := -b) (b := h) (d := 0) hWindow
          (hf j).1 (hf j).2 (hW'.of_le (by simp)) hcW' (hn j) (hs j)
      refine ⟨Y, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro q ht hq hx
        obtain ⟨hReg, hEq⟩ := hWave q (hStart q.1 ht) (hRadius q ht hq) hx
        have hψ : ψ q = 1 := (hOne q ht hq hx.le).eq_of_nhds
        exact ⟨hReg, by
          simpa only [stationWaveResidual, hPotential q ht hq hx, hψ, one_mul] using hEq⟩
      · intro s hs
        simpa only [stationWaveTime_zero] using hAxis s (hStart s hs.1) 0 (by simp)
      · intro q ht hq hx
        simpa only [stationWaveTime_zero] using hFuture q ht hq hx 0 (by simp)
    · exact ⟨0, fun hj => (hOrd hj).elim⟩
  have polar (m : StationPolarIndex) : ∃ Z : QuotientPoint → Duo,
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
        ContDiffAt ℝ 2 Z q ∧
        stationPolarOperator (stationPolarConnection C.P (D.bondi θ b) m.eigen)
          (stationPolarPotential C.P (D.bondi θ b) m.eigen) Z q =
            fun i => f (seedMasterHighPair m.1.property m.2 i) q) ∧
      (∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 Z (s,0) ∧ Z (s,0) = 0) ∧
      ∀ q : QuotientPoint, -b ≤ q.1 → h ≤ q.1+q.2 → 0 ≤ q.2 → Z q = 0 := by
    let j := seedMasterHighPair m.1.property m.2
    obtain ⟨O, hO, hCone, A, Q, hA, hQ, hCoeffs⟩ :=
      C.chart.polarSmooth hχ C.hz ho hΩ hQ hu m.six
    obtain ⟨ψ, _, _, _, hOne, hExtend⟩ := stationWavePatch (l := 0) (b := b) hO hCone
    let A' (q : QuotientPoint) : Block2 := fun i k => ψ q * A q i k
    let Q' (q : QuotientPoint) : Block2 := fun i k => ψ q * Q q i k
    have hA' (i k : Fin 2) :
        ContDiff ℝ 2 (fun q => A' q i k) ∧ HasCompactSupport (fun q => A' q i k) := by
      obtain ⟨hd, hc⟩ := hExtend _ (hA i k)
      exact ⟨hd.of_le (by simp), hc⟩
    have hQ' (i k : Fin 2) :
        ContDiff ℝ 2 (fun q => Q' q i k) ∧ HasCompactSupport (fun q => Q' q i k) := by
      obtain ⟨hd, hc⟩ := hExtend _ (hQ i k)
      exact ⟨hd.of_le (by simp), hc⟩
    obtain ⟨Z, hWave, hAxis, hFuture⟩ :=
      stationColumnAdvanced m.1.val (l := -b) (b := h) hWindow
        (f := fun i => f (j i)) (A := A') (Q := Q')
        (fun i => hf (j i)) hA' hQ' (fun i => hn (j i)) (fun i => hs (j i))
    refine ⟨Z, ?_, fun s hs => hAxis s (hStart s hs.1), hFuture⟩
    intro q ht hq hx
    obtain ⟨hReg, hEq⟩ := hWave q (hStart q.1 ht) (hRadius q ht hq) hx
    obtain ⟨hConn, hPotential⟩ := hCoeffs q ht hq hx
    have hψ : ψ q = 1 := (hOne q ht hq hx.le).eq_of_nhds
    have hAeq : A' q = A q := by ext i k; simp only [A', hψ, one_mul]
    have hQeq : Q' q = Q q := by ext i k; simp only [Q', hψ, one_mul]
    refine ⟨hReg, ?_⟩
    simp only [stationPolarOperator, hConn, hPotential]
    simpa only [stationPolarOperator, hAeq, hQeq, StationPolarIndex.eigen] using funext hEq
  choose Y hY using scalar
  choose Z hZ using polar
  exact ⟨⟨Y, Z, hY, hZ⟩⟩

end QG.Scalar.Measurements.Stations
