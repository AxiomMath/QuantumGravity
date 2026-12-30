import QG.Scalar.Measurements.Stations.Cells.StationColumnCone
import QG.Scalar.Measurements.Stations.Cells.StationColumnInitial
import QG.Scalar.Measurements.Stations.Cells.StationColumnTerminal

/-! Realize smooth equatorial Cauchy data by a homogeneous polar wave on the past half-cone. -/

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private columnOperator_sub from QG.Scalar.Measurements.Stations.Cells.StationColumnCone

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => Fin 2 → ℝ

theorem stationColumnNegative {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {A Q : P → N} (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q)
    {f v : ℝ → D} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    {e : ℝ} (he : 0 < e) (hs : ∀ x < e, f x = 0 ∧ v x = 0) :
    ∃ Z : P → D,
      (∀ t ∈ Icc (-b) 0, ContDiffAt ℝ 1 Z (t,0) ∧ Z (t,0) = 0) ∧
      (∀ p : P, p.1 ≤ 0 → p.2-p.1 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 2 Z p ∧ stationPolarOperator A
          (fun q => ((n:ℝ)*(n+1)/q.2^2) • (1:N) + Q q) Z p = 0) ∧
      ∀ x ∈ Ioc 0 b, Z (0,x) = f x ∧ fderiv ℝ Z (0,x) (1,0) = v x := by
  let a (p : P) := (n:ℝ)*(n+1)/p.2^2
  let V (p : P) : N := a p • (1:N) + Q p
  let entry (i j : Fin 2) : N →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hAEntry (i j : Fin 2) : ContDiff ℝ ∞ (fun p => A p i j) :=
    (entry i j).toContinuousLinearMap.contDiff.comp hA
  have hVEntry (i j : Fin 2) (p : P) (hx : 0 < p.2) :
      ContDiffAt ℝ ∞ (fun z => V z i j) p := by
    have ha : ContDiffAt ℝ ∞ a p :=
      contDiffAt_const.div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hx.ne')
    have hQEntry : ContDiff ℝ ∞ (fun q => Q q i j) :=
      (entry i j).toContinuousLinearMap.contDiff.comp hQ
    change ContDiffAt ℝ ∞ (fun q => a q * (1:N) i j + Q q i j) p
    exact (ha.mul contDiffAt_const).add hQEntry.contDiffAt
  obtain ⟨W, g, hW, hg, hWAxis, hWData, hOff, hWOp⟩ :=
    stationColumnInitial he (fun i j _ _ => (hAEntry i j).contDiffAt) hVEntry hf hv hs
  obtain ⟨T, hTAxis, hTWave, hTData⟩ := stationColumnTerminal hb hn hA hQ hg hOff
  refine ⟨fun p => W p - T p, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hT, hZero⟩ := hTAxis t ht
    refine ⟨(hW.contDiffAt.of_le (by simp)).sub hT, ?_⟩
    change W (t,0) - T (t,0) = 0
    rw [hWAxis t, hZero, sub_zero]
  · intro p ht hp hx
    obtain ⟨hT, hTOp⟩ := hTWave p ht hp hx
    have hWp : ContDiffAt ℝ 2 W p := hW.contDiffAt.of_le (by simp)
    refine ⟨hWp.sub hT, ?_⟩
    change stationPolarOperator A V (fun q => W q - T q) p = 0
    rw [columnOperator_sub A V hWp hT]
    funext i
    change stationPolarOperator A V W p i - stationPolarOperator A V T p i = 0
    rw [hWOp i p ht, hTOp i, sub_self]
  · intro x hx
    obtain ⟨hWValue, hWTime⟩ := hWData x
    obtain ⟨hTValue, hTTime⟩ := hTData x hx
    have hT : ContDiffAt ℝ 2 T (0,x) :=
      (hTWave (0,x) le_rfl (by simpa only [sub_zero] using hx.2) hx.1).1
    constructor
    · change W (0,x) - T (0,x) = f x
      rw [hWValue, hTValue, sub_zero]
    · rw [fderiv_fun_sub (hW.differentiable (by simp) (0,x))
        (hT.differentiableAt (by decide)), sub_apply, hWTime, hTTime, sub_zero]

end QG.Scalar.Measurements.Stations
