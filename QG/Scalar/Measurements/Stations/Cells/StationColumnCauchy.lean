import QG.Scalar.Measurements.Stations.Cells.StationColumnNegative
import QG.Scalar.Measurements.Stations.Cells.StationColumnPatch
import QG.Scalar.Measurements.Stations.Cells.StationColumnReflect
import QG.Scalar.Measurements.Stations.Ward.StationWardPolar

/-! The forward polar Cauchy problem with prescribed canonical momentum. -/

noncomputable section

open Set Matrix QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private reflect_mulVec_contDiffAt from QG.Scalar.Measurements.Stations.Cells.StationColumnReflect

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => Fin 2 → ℝ

/-- A diagonal rotation restores the incoming derivative after time reversal.
Only the connection on the punctured physical triangle has to be skew. -/
theorem stationColumnCauchy {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set P} (ho : IsOpen Ω)
    (hΩ : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {A Q L V : P → N}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun p => Q p i j) Ω)
    (heq : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      L p = A p ∧ V p = ((n:ℝ)*(n+1)/p.2^2) • (1 : N) + Q p)
    (hSkew : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → (L p)ᵀ = -L p)
    {f π : ℝ → D} (hf : ContDiff ℝ ∞ f) (hπ : ContDiff ℝ ∞ π)
    (hs : ∃ e > (0:ℝ), ∀ x < e, f x = 0 ∧ π x = 0) :
    ∃ Y : P → D, StationPolarField b L V Y ∧
      ∀ x ∈ Ioc 0 b, Y (0,x) = f x ∧
        facePolarMomentum (L (0,x)) (Y (0,x)) (fderiv ℝ Y (0,x) (1,0)) = π x := by
  obtain ⟨e,he,hoff⟩ := hs
  obtain ⟨A',Q',hA',hQ',hSkew',hTrue⟩ := stationColumnPatch n ho hΩ hA hQ heq hSkew
  obtain ⟨O,B,R,hO,hB,hR,hOrth,hReflect⟩ := stationColumnReflect hA' hQ' hSkew'
  obtain ⟨g,v,hg,hv,hNear,hData⟩ :=
    stationColumnData hA' hO (fun p => (hOrth p).2) hf hπ hoff
  obtain ⟨Z,hAxis,hWave,hZero⟩ := stationColumnNegative hb hn hB hR hg hv he hNear
  let Y (p : P) := O p *ᵥ Z (-p.1,p.2)
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨hReg,hZ⟩ := hAxis (-t) ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
    have hRev : ContDiff ℝ 1 (fun p : P => (-p.1,p.2)) :=
      contDiff_fst.neg.prodMk contDiff_snd
    exact ⟨reflect_mulVec_contDiffAt (hO.contDiffAt.of_le (by simp))
      (hReg.comp (t,0) hRev.contDiffAt),by simp only [Y,hZ,mulVec_zero]⟩
  · intro p ht hp hx
    have h : p.2 - -p.1 ≤ b := by rwa [sub_neg_eq_add,add_comm]
    obtain ⟨hReg,hEq⟩ := hWave (-p.1,p.2) (neg_nonpos.mpr ht) h hx
    obtain ⟨hY,_,hOp⟩ := hReflect Z p hReg
    obtain ⟨hL,hV⟩ := hTrue p ht hp hx
    refine ⟨hY,?_⟩
    have hOp' := hOp ((n:ℝ)*(n+1))
    rw [hEq,mulVec_zero] at hOp'
    simpa only [Y,stationPolarOperator,hL,hV] using hOp'
  · intro x hx
    have hReg := (hWave (0,x) le_rfl (by simpa only [sub_zero] using hx.2) hx.1).1
    obtain ⟨hZ,hZt⟩ := hZero x hx
    obtain ⟨hf₀,hπ₀⟩ := hData x
    have hY : Y (0,x) = f x := by simpa only [Y,neg_zero,hZ] using hf₀
    have hYt : fderiv ℝ Y (0,x) (1,0) = π x + A' (0,x) *ᵥ f x := by
      have h := (hReflect Z (0,x) (by simpa only [neg_zero] using hReg)).2.1
      simpa only [Y,neg_zero,hZ,hZt,hπ₀] using h
    have hL := (hTrue (0,x) le_rfl (by simpa only [zero_add] using hx.2) hx.1).1
    exact ⟨hY,by rw [facePolarMomentum,hYt,hY,hL,add_sub_cancel_right]⟩

end QG.Scalar.Measurements.Stations
