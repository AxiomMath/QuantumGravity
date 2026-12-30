import QG.Scalar.Measurements.Stations.Cells.StationColumnAdvanced
import QG.Scalar.Measurements.Stations.Cells.StationColumnQuiet
import QG.Scalar.Measurements.Stations.Waves.StationWavePatch

/-! Solve the forced polar equation on the past half-cone with zero equatorial data. -/

noncomputable section

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => Fin 2 → ℝ

theorem stationColumnTerminal {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {A Q : P → N} (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q)
    {f : Fin 2 → P → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hs : ∀ i, ∀ p : P, 0 ≤ p.1 ∨ p.2 < 0 → f i p = 0) :
    ∃ Z : P → D,
      (∀ t ∈ Icc (-b) 0, ContDiffAt ℝ 1 Z (t,0) ∧ Z (t,0) = 0) ∧
      (∀ p : P, p.1 ≤ 0 → p.2-p.1 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 2 Z p ∧ ∀ i, stationPolarOperator A
          (fun q => ((n:ℝ)*(n+1)/q.2^2) • (1:N) + Q q) Z p i = f i p) ∧
      ∀ x ∈ Ioc 0 b, Z (0,x) = 0 ∧ fderiv ℝ Z (0,x) (1,0) = 0 := by
  let Ω : Set P := {p | p.1+p.2 < b+1}
  have hOpen : IsOpen Ω := isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  have hContain (p : P) (_ : -b ≤ p.1) (hp : p.1+p.2 ≤ b) (_ : 0 ≤ p.2) : p ∈ Ω := by
    change p.1+p.2 < b+1
    linarith only [hp]
  obtain ⟨χ, hχ, hχCompact, hχSupp, hχOne, _⟩ := stationWavePatch hOpen hContain
  let A' (p : P) : N := χ p • A p
  let Q' (p : P) : N := χ p • Q p
  let f' (i : Fin 2) (p : P) := χ p * f i p
  have hSmoothA : ContDiff ℝ ∞ A' := hχ.smul hA
  have hSmoothQ : ContDiff ℝ ∞ Q' := hχ.smul hQ
  let entry (i j : Fin 2) : N →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hCompactA (i j : Fin 2) :
      ContDiff ℝ 2 (fun p => A' p i j) ∧ HasCompactSupport (fun p => A' p i j) :=
    ⟨(entry i j).toContinuousLinearMap.contDiff.comp (hSmoothA.of_le (by simp)), hχCompact.mul_right⟩
  have hCompactQ (i j : Fin 2) :
      ContDiff ℝ 2 (fun p => Q' p i j) ∧ HasCompactSupport (fun p => Q' p i j) :=
    ⟨(entry i j).toContinuousLinearMap.contDiff.comp (hSmoothQ.of_le (by simp)), hχCompact.mul_right⟩
  have hCompactF (i : Fin 2) : ContDiff ℝ 2 (f' i) ∧ HasCompactSupport (f' i) :=
    ⟨(hχ.of_le (by simp)).mul (hf i), hχCompact.mul_right⟩
  have hNeg (i : Fin 2) (p : P) (hx : p.2 < 0) : f' i p = 0 := by
    simp only [f', hs i p (Or.inr hx), mul_zero]
  have hStop (i : Fin 2) (p : P) (hp : b+1 ≤ p.1+p.2) : f' i p = 0 := by
    have hχZero : χ p = 0 := by
      apply Function.notMem_support.mp
      intro hMem
      have hNear : p.1+p.2 < b+1 := hχSupp (subset_tsupport χ hMem)
      exact (not_lt_of_ge hp) hNear
    simp only [f', hχZero, zero_mul]
  have hEnd : 0 < b+1 := by linarith only [hb]
  have hTime : -b < b+1 := by linarith only [hb]
  obtain ⟨Z, hWave, hAxis, hCap⟩ :=
    stationColumnAdvanced n hTime hCompactF hCompactA hCompactQ hNeg hStop
  have hFree (p : P) (ht : 0 ≤ p.1) (hp : p.1+p.2 ≤ b+1) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 Z p ∧ stationPolarOperator A'
        (fun q => ((n:ℝ)*(n+1)/q.2^2) • (1:N) + Q' q) Z p = 0 := by
    obtain ⟨hReg, hEq⟩ := hWave p (by linarith only [ht, hb]) (by linarith only [hp, ht, hb]) hx
    refine ⟨hReg, funext fun i => ?_⟩
    simpa only [f', hs i p (Or.inl ht), mul_zero, Pi.zero_apply] using hEq i
  have hQuiet := stationColumnQuiet hEnd hn hSmoothA.continuous hSmoothQ.continuous
    (Y := Z) (fun t ht => hAxis t (by linarith only [ht.1, hb])) hFree
    (fun x hx => hCap (b+1-x,x) (by dsimp; linarith only [hx.2, hb])
      (by dsimp; linarith) hx.1.le)
  refine ⟨Z, fun t ht => hAxis t ht.1, ?_, fun x hx => hQuiet x ⟨hx.1, by linarith only [hx.2]⟩⟩
  intro p ht hp hx
  have ht' : -b ≤ p.1 := by linarith only [hp, hx]
  have hpb : p.1+p.2 ≤ b := by linarith only [hp, ht]
  have hp' : p.2 ≤ (b+1)-(-b) := by linarith only [hpb, ht', hb]
  obtain ⟨hReg, hEq⟩ := hWave p ht' hp' hx
  have hOne : χ p = 1 := (hχOne p ht' hpb hx.le).eq_of_nhds
  have hAeq : A' p = A p := by simp only [A', hOne, one_smul]
  have hQeq : Q' p = Q p := by simp only [Q', hOne, one_smul]
  refine ⟨hReg, fun i => ?_⟩
  simpa only [stationPolarOperator, hAeq, hQeq, f', hOne, one_mul] using hEq i

end QG.Scalar.Measurements.Stations
