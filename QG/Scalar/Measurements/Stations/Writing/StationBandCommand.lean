import QG.Scalar.Measurements.Stations.Writing.StationCopyWork
import QG.Scalar.Measurements.Stations.Writing.StationCopyControl

/-! Bounds for returned generators and comparison of their complete evolutions. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

/-- A command on a fixed band. Only the active dates involve a frame test. -/
structure StationBandCommand (x : Realized c) (R : Split x.H K Y)
    (V : Submodule ℂ RealFrameAmbient) (N : ℕ) (M η : ℝ)
    (G : ℝ → Op Y) (B D : ℝ) : Prop where
  skew : ∀ s, (G s).adjoint = -G s
  strong : ∀ v, Continuous (fun s => G s v)
  bound : ∀ s, ‖G s‖ ≤ B
  cost : ∀ s, StationWeylCost (originalSectors x) R (G s) D
  active : ∀ s, G s = 0 ∨ ∃ (ι : Type) (_ : Fintype ι) (f : AxisIndex ι → Amp),
    StationBandFrame V N M η f ∧ StationMatrixOn R f (G s)

/-- A single rapid tolerance precedes the entire choice of commands and
their assignments to bands. Different rows can use the same band. -/
theorem stationBandEvolution {M : ℝ} (hM : 0 < M)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {K Y : Hilbert}
      (R : Split x.H K Y) {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient}
      [∀ i, CompleteSpace (Z i)] (P : StationCopies x Z)
      {α : Type} [Fintype α] (row : α → ι) (G : α → ℝ → Op Y) (B D : α → ℝ),
      (∀ i, StationBandCommand x R (Z (row i)) N M (η N) (G i) (B i) (D i)) →
      ∀ a : ℝ, ∃ U V : ℝ → Unitary Y Y, (∀ v, U a v = v) ∧ (∀ v, V a v = v) ∧
      (∀ s v, HasDerivAt (fun t => U t v) ((∑ i, G i s) (U s v)) s) ∧
      (∀ s v, HasDerivAt (fun t => V t v)
        (stationCopyDrive R (P.own ∘ row) (fun i => G i s) (V s v)) s) ∧
      ∀ t ≥ a, let C := (t-a)*∑ i, D i
        let δ := (t-a)*(∑ i, 4*ε N*(2*B i+D i))*(1+C)
        StationWeylCost (originalSectors x) R (unitaryOp (U t)) C ∧
        StationColumnChange x R ((P.common.install R).left.pull (unitaryOp (U t)))
          (unitaryOp (V t)) δ ∧
        ∀ z : K.E, ‖V t (R.pair x.o z) -
          (P.common.install R).pair (U t (R.pair x.o z)) P.common.z‖ ≤ δ*‖z‖ := by
  obtain ⟨ε,hε,he,hN⟩ := stationCopyChanges hM hη hr
  refine ⟨ε,hε,he,?_⟩
  filter_upwards [hN] with N hMove
  intro c x K Y R ι Z _ P α _ row G B D hG a
  obtain ⟨hb,U,V,hu,hv,hU,hV⟩ := stationCopySolutions R (P.own ∘ row) G B
    (fun i => (hG i).skew) (fun i => (hG i).bound) (fun i => (hG i).strong) a
  refine ⟨U,V,hu,hv,hU,hV,?_⟩
  intro t ht C δ
  have hδ (s : ℝ) (i : α) : StationColumnChange x R
      ((P.common.install R).left.pull (G i s)) (((P.own (row i)).install R).left.pull (G i s))
      (4*ε N*(2*B i+D i)) := by
    have h₀ := hε N
    have hB := (hG i).bound s
    have hD := (hG i).cost s
    rcases (hG i).active s with hz | ⟨κ,_,f,hf,ha⟩
    · rw [hz,map_zero,map_zero]
      have h₁ := (norm_nonneg _).trans hB
      have h₂ := hD.1
      exact (StationColumnChange.of_eq _ _ _).mono (by positivity)
    · exact (hMove P (row i) hf ha hD).mono (by gcongr)
  obtain ⟨hC,hUV⟩ := stationCopyEvolve R P.common (P.own ∘ row) U V G hb hu hv hU hV
    D (fun i => 4*ε N*(2*B i+D i)) (fun s _ i => (hG i).cost s)
    (fun s _ => hδ s) t (show t ∈ Icc a t from ⟨ht,le_rfl⟩)
  exact ⟨hC,hUV,P.common.reached hUV⟩

end QG.Scalar.Measurements.Stations
