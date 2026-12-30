import QG.Scalar.Measurements.Stations.Writing.StationDataOnly

/-! Uniqueness of the unitary station paths and the fixed-record estimate on those paths. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Y : Hilbert}

/-- Unitary strong solutions with the same initial time and generator coincide. -/
theorem StationSolution.unique {G : ℝ → Op Y} {a : ℝ} {U V : ℝ → Unitary Y Y}
    (hU : StationSolution G a U) (hV : StationSolution G a V) : U = V := by
  have hSkew (s : ℝ) (u v : Y.E) : ⟪u, G s v⟫_ℂ + ⟪G s u, v⟫_ℂ = 0 := by
    obtain ⟨p,rfl⟩ := (U s).surjective u
    obtain ⟨q,rfl⟩ := (U s).surjective v
    have hConst : HasDerivAt (fun t => ⟪U t p, U t q⟫_ℂ) 0 s :=
      (hasDerivAt_const s ⟪p,q⟫_ℂ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (U t).inner_map_map p q)
    exact ((hU.2 s p).inner ℂ (hU.2 s q)).unique hConst
  have hPair (p q : Y.E) (t : ℝ) : ⟪U t p, V t q⟫_ℂ = ⟪p,q⟫_ℂ := by
    have hZero (s : ℝ) : HasDerivAt (fun t => ⟪U t p, V t q⟫_ℂ) 0 s := by
      simpa only [hSkew s (U s p) (V s q)] using (hU.2 s p).inner ℂ (hV.2 s q)
    have hConst := is_const_of_deriv_eq_zero (fun s => (hZero s).differentiableAt)
      (fun s => (hZero s).deriv) t a
    simpa only [hU.1 p,hV.1 q] using hConst
  funext t
  apply LinearIsometryEquiv.ext
  intro q
  apply ext_inner_left ℂ
  intro z
  obtain ⟨p,rfl⟩ := (U t).surjective z
  rw [(U t).inner_map_map p q, hPair p q t]

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {Q : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {K Y : Hilbert} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]

open Set

variable [Fintype α]

/-- The fixed-record bound holds for the actual writer and reader solutions. -/
theorem StationCopies.dataOnlyFor (P : StationCopies x Z) (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    {Y₁ Y₂ K₁ K₂ I₁ I₂ : Hilbert} (R₁ : Split x.H K₁ Y₁) (R₂ : Split x.H K₂ Y₂)
    (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y)
    (z₁ : I₁.E) (hz₁ : ‖z₁‖ = 1) (z₂ : I₂.E) (hz₂ : ‖z₂‖ = 1)
    (h₁ : ∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X))
    (h₂ : ∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X))
    (hs : ∀ A B, Commute (J₁.left.pull (R₁.right.pull A)) (J₂.left.pull (R₂.right.pull B)))
    (G : α → ℝ → Op Y₁) (F : ↥T.records → α → ℝ → Op Y₂)
    {b₀ M₀ δ₀ : ℝ} (hb : 0 ≤ b₀)
    (hw : StationBandProduct R P Sum.inl (fun s => ∑ i, J₁.left.pull (G i s))
      (fun i s => J₁.left.pull (G i s)) 0 b₀ M₀ δ₀)
    (hd : ∀ r, StationBandProduct R P Sum.inl (fun s => ∑ i, J₂.left.pull (F r i s))
      (fun i s => J₂.left.pull (F r i s)) T.finish Q.time M₀ δ₀)
    (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
      (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y) :
      StationSolution (fun s => ∑ i, J₁.left.pull (G i s)) 0 W →
      (∀ r, StationSolution (fun s => ∑ i, J₂.left.pull (F r i s)) T.finish (D r)) →
      (∀ i, StationSolution (fun s => J₁.left.pull (G i s)) 0 (W₁ i)) →
      (∀ r i, StationSolution (fun s => J₂.left.pull (F r i s)) T.finish (D₁ r i)) →
      ∀ (r : ↥T.records) (t : ℝ), t ∈ Icc T.finish Q.time →
      ∀ E : Op K, ‖E‖ ≤ 1 →
        ‖stationVacuum x R (sandwich (unitaryOp (D r t) * unitaryOp (W b₀)) (R.right.pull E)) -
          (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
            (sandwich (unitaryOp (D₁ r i t) * unitaryOp (W₁ i b₀)) (R.right.pull B))) E‖ ≤
          2*δ₀*(1+2*M₀) := by
  intro hW hD hW₁ hD₁
  obtain ⟨W',D',W₁',D₁',hW',hD',hW₁',hD₁',test⟩ :=
    P.dataOnly R T R₁ R₂ J₁ J₂ z₁ hz₁ z₂ hz₂ h₁ h₂ hs G F hb hw hd
  have hW_eq : W = W' := hW.unique hW'
  have hD_eq : D = D' := funext fun r => (hD r).unique (hD' r)
  have hW₁_eq : W₁ = W₁' := funext fun i => (hW₁ i).unique (hW₁' i)
  have hD₁_eq : D₁ = D₁' := funext fun r => funext fun i => (hD₁ r i).unique (hD₁' r i)
  rw [hW_eq, hD_eq, hW₁_eq, hD₁_eq]
  exact test

end QG.Scalar.Measurements.Stations
