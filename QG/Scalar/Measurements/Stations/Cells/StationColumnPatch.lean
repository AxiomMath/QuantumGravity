import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Smooth skew coefficients and equatorial data for the reflected polar equation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => Fin 2 → ℝ

/-- Extend the regular coefficients while preserving the physical skew connection. -/
theorem stationColumnPatch (n : ℕ) {b : ℝ}
    {Ω : Set P} (ho : IsOpen Ω)
    (hΩ : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {A Q L V : P → N}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun p => Q p i j) Ω)
    (heq : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      L p = A p ∧ V p = ((n:ℝ)*(n+1)/p.2^2) • (1 : N) + Q p)
    (hSkew : ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → (L p)ᵀ = -L p) :
    ∃ A' Q' : P → N, ContDiff ℝ ∞ A' ∧ ContDiff ℝ ∞ Q' ∧ (∀ p, (A' p)ᵀ = -A' p) ∧
      ∀ p : P, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        L p = A' p ∧ V p = ((n:ℝ)*(n+1)/p.2^2) • (1 : N) + Q' p := by
  obtain ⟨χ, _, _, _, hOne, hExtend⟩ := stationWavePatch ho hΩ
  let ofEntries : (Fin 2 → D) ≃L[ℝ] N := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hCut {M : P → N} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun p => M p i j) Ω) :
      ContDiff ℝ ∞ (fun p => χ p • M p) := by
    have hEntries : ContDiff ℝ ∞ (fun (p : P) (i j : Fin 2) => χ p * M p i j) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (hExtend (fun p => M p i j) (hM i j)).1
    exact ofEntries.contDiff.comp hEntries
  let A₀ (p : P) := χ p • A p
  let A' (p : P) := (1/2 : ℝ) • (A₀ p - (A₀ p)ᵀ)
  let Q' (p : P) := χ p • Q p
  let tr : N ≃L[ℝ] N := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hA₀ : ContDiff ℝ ∞ A₀ := hCut hA
  have hTr : ContDiff ℝ ∞ (fun p => (A₀ p)ᵀ) := tr.contDiff.comp hA₀
  have hA' : ContDiff ℝ ∞ A' := (contDiff_const (c := (1/2 : ℝ))).smul (hA₀.sub hTr)
  refine ⟨A', Q', hA', hCut hQ, ?_, ?_⟩
  · intro p
    dsimp only [A']
    rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  · intro p ht hb hr
    obtain ⟨hL, hV⟩ := heq p ht hb hr
    have hχp : χ p = 1 := (hOne p ht hb hr.le).eq_of_nhds
    have hA₀p : A₀ p = L p := by simp only [A₀, hχp, one_smul, hL]
    refine ⟨?_, ?_⟩
    · dsimp only [A']
      rw [hA₀p, hSkew p ht hb hr, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    · simpa only [Q', hχp, one_smul] using hV

/-- Turn canonical equatorial data into position and velocity for the reflected field. -/
theorem stationColumnData {A O : P → N} (hA : ContDiff ℝ ∞ A) (hO : ContDiff ℝ ∞ O)
    (ho : ∀ p, O p * (O p)ᵀ = 1)
    {f π : ℝ → D} (hf : ContDiff ℝ ∞ f) (hπ : ContDiff ℝ ∞ π)
    {e : ℝ} (hs : ∀ x < e, f x = 0 ∧ π x = 0) :
    ∃ g v : ℝ → D, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ v ∧
      (∀ x < e, g x = 0 ∧ v x = 0) ∧ ∀ x : ℝ,
        O (0,x) *ᵥ g x = f x ∧ fderiv ℝ O (0,x) (1,0) *ᵥ g x - O (0,x) *ᵥ v x =
          π x + A (0,x) *ᵥ f x := by
  let tr : N ≃L[ℝ] N := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  let entries : N ≃L[ℝ] (Fin 2 → D) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hMulVec {M : ℝ → N} {U : ℝ → D} (hM : ContDiff ℝ ∞ M) (hU : ContDiff ℝ ∞ U) :
      ContDiff ℝ ∞ (fun x => M x *ᵥ U x) := by
    have hEntries : ContDiff ℝ ∞ (fun (x : ℝ) (i j : Fin 2) => M x i j) :=
      entries.contDiff.comp hM
    apply contDiff_pi.mpr
    intro i
    simp only [Matrix.mulVec_apply_eq_sum]
    exact ContDiff.sum fun j _ => (contDiff_pi.mp (contDiff_pi.mp hEntries i) j).mul (contDiff_pi.mp hU j)
  let cut (x : ℝ) : P := (0,x)
  let inverse (x : ℝ) := (O (cut x))ᵀ
  let rate (x : ℝ) := fderiv ℝ O (cut x) (1,0)
  let g (x : ℝ) := inverse x *ᵥ f x
  let w (x : ℝ) := rate x *ᵥ g x - (π x + A (cut x) *ᵥ f x)
  let v (x : ℝ) := inverse x *ᵥ w x
  have hCut : ContDiff ℝ ∞ cut := contDiff_const.prodMk contDiff_id
  have hInverse : ContDiff ℝ ∞ inverse := tr.contDiff.comp (hO.comp hCut)
  have hRate : ContDiff ℝ ∞ rate :=
    ((hO.fderiv_right (m := ∞) (by simp)).comp hCut).clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ g := hMulVec hInverse hf
  have hw : ContDiff ℝ ∞ w := (hMulVec hRate hg).sub (hπ.add (hMulVec (hA.comp hCut) hf))
  refine ⟨g, v, hg, hMulVec hInverse hw, ?_, ?_⟩
  · intro x hx
    obtain ⟨hf₀, hπ₀⟩ := hs x hx
    have hg₀ : g x = 0 := by simp only [g, hf₀, mulVec_zero]
    exact ⟨hg₀, by simp only [v, w, hg₀, hf₀, hπ₀, mulVec_zero, add_zero, sub_zero]⟩
  · intro x
    have hUndo (y : D) : O (0,x) *ᵥ (inverse x *ᵥ y) = y := by
      simp only [inverse, cut, mulVec_mulVec, ho, one_mulVec]
    refine ⟨hUndo (f x), ?_⟩
    have hvx : O (0,x) *ᵥ v x = w x := hUndo (w x)
    change rate x *ᵥ g x - O (0,x) *ᵥ v x = _
    rw [hvx]
    exact sub_sub_cancel _ _

end QG.Scalar.Measurements.Stations
