import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftWindow

/-! Removing exactly the dyads killed by the chosen band-vacuum projection. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

variable {H : Hilbert} {c : Constants}
local instance sharpColourBandWindowRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- On the vacuum of the forbidden annuli, the literal colour
exponentials agree with the exponentials omitting the corresponding dyads. The two
strong limits both preserve that vacuum window. -/
theorem colour_band_vacuum_window {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (w : SplittingWindows N c)
    (S : Sectors H) (i : Fin 2) (removed : ℕ → Prop) {B : Set ℝ} (hB : MeasurableSet B)
    (U : ℕ → ℕ → Op H) (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) :
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ n := wickVertexDyadicStageLength (w.J n)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    let band := {k : Space3 | ‖k‖ ∈ B}
    let P := ((relativeEntry_countBandNumber band (hB.preimage continuous_norm.measurable)).spectral S).P (Iio 1)
    let ann n := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
    let G (j n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
      (U j n + (U j n).adjoint)
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G j n
    let Aₛ (M j : ℕ) := ∑ n ∈ (wickVertexDyadic_colourBlockPrefix w.d i M).filter
      (fun n => ¬ removed n), G j n
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → removed n → ann n ⊆ band) →
    (∀ n, Nat.sqrt (w.d+n) % 2 = i.val → ¬ removed n → Disjoint (ann n) band) →
    (∀ j n u v, ⟪u, U j n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ
      (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) u v) →
    (∀ M (t : ℝ) (u : H.E),
      Tendsto (fun j => exp (((t : ℂ)*Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    (∀ t u, P (V t u) = V t (P u)) ∧
    ∀ M (t : ℝ) (u : H.E), P u = u →
      Tendsto (fun j => exp (((t : ℂ)*Complex.I) • Aₛ M j) u) atTop (𝓝 (W M t u)) := by
  intro r ℓ D band P ann G A Aₛ hHard hSoft hU hW hV
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hAfter {n : ℕ} (hi : Nat.sqrt (w.d+n) % 2 = i.val)
      (hn : ¬ removed n) (j : ℕ) :
      (G j n).comp P = P.comp (G j n) :=
    wickVertexDyadic_projectedShell_spectator_event C c R ρ (hr n) (hℓ n)
      (w.I n) (w.meets n) S (w.cap n) (w.F n) (D j) (w.C₁/r n) (w.C₂/(r n)^2)
      (U j n) (hU j n) hB (hSoft n hi hn) measurableSet_Iio
  have hBefore {n : ℕ} (hi : Nat.sqrt (w.d+n) % 2 = i.val)
      (hn : removed n) (j : ℕ) :
      (G j n).comp P = 0 ∧ P.comp (G j n) = 0 :=
    wickVertexDyadic_projectedShell_largerVacuum C c R ρ (hr n) (hℓ n)
      (w.I n) (w.meets n) S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) (D j)
      (w.C₁/r n) (w.C₂/(r n)^2) (U j n) (hU j n)
      (hB.preimage continuous_norm.measurable) (hHard n hi hn)
  let L := ContinuousLinearMap.compL ℂ H.E H.E H.E P
  let J := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip P
  have hComm (M j : ℕ) : Commute P (A M j) := by
    change L (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G j n) =
      J (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G j n)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hi := (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2
    by_cases h : ¬ removed n
    · exact (hAfter hi h j).symm
    · exact (hBefore hi (not_not.mp h) j).2.trans (hBefore hi (not_not.mp h) j).1.symm
  have hAgree (M j : ℕ) : Aₛ M j * P = A M j * P := by
    change J (∑ n ∈ (wickVertexDyadic_colourBlockPrefix w.d i M).filter
      (fun n => ¬ removed n), G j n) =
      J (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, G j n)
    rw [map_sum, map_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hNot => ?_
    have hi := (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2
    have h : removed n := not_not.mp fun h =>
      hNot (Finset.mem_filter.mpr ⟨hn,h⟩)
    exact (hBefore hi h j).1
  have expComm (M j : ℕ) (t : ℝ) :
      P * exp (((t : ℂ)*Complex.I) • A M j) =
        exp (((t : ℂ)*Complex.I) • A M j) * P := by
    exact ((hComm M j).smul_right ((t : ℂ)*Complex.I)).exp_right.eq
  have hWComm (M : ℕ) (t : ℝ) (u : H.E) : P (W M t u) = W M t (P u) := by
    apply tendsto_nhds_unique ((P.continuous.tendsto _).comp (hW M t u))
    exact (hW M t (P u)).congr fun j => (DFunLike.congr_fun (expComm M j t) u).symm
  refine ⟨fun t u => ?_, fun M t u hu => ?_⟩
  · apply tendsto_nhds_unique ((P.continuous.tendsto _).comp ((hV u).tendsto_at t))
    exact ((hV (P u)).tendsto_at t).congr fun M => (hWComm M (-t/c.hbar) u).symm
  · refine (hW M t u).congr fun j => ?_
    have hBase : SemiconjBy P (A M j) (Aₛ M j) :=
      (hComm M j).eq.trans (hAgree M j).symm
    have h := hBase.smul_right ((t : ℂ)*Complex.I)
    have hExp := h.exp_right.eq
    have he := DFunLike.congr_fun hExp u
    change P (exp (((t : ℂ)*Complex.I) • A M j) u) =
      exp (((t : ℂ)*Complex.I) • Aₛ M j) (P u) at he
    rw [hu] at he
    have hFixed : P (exp (((t : ℂ)*Complex.I) • A M j) u) =
        exp (((t : ℂ)*Complex.I) • A M j) u := by
      have h := DFunLike.congr_fun (expComm M j t) u
      change P (exp (((t : ℂ)*Complex.I) • A M j) u) =
        exp (((t : ℂ)*Complex.I) • A M j) (P u) at h
      rwa [hu] at h
    exact hFixed.symm.trans he

end QG.Scalar.Dynamics.Radiation
