import QG.Scalar.Fields.Returns.Sharp.SharpReturnGraphTests

/-! Graph tests in the precise incoming and outgoing physical coordinates. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- At one fixed physical scale and strength, each duration interval can use
its own row family and output bra. An undilated overlap is transported to
the exact coordinates of the bounded-count and large-count tests. -/
theorem sharpPhysicalExit_dense_graphTests (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (large : Bool) (n N : ℕ)
    {s : Set ℝ} (hs : IsOpen s) {p p' r j : ℝ} (hslack : p' < 5*r/3)
    (hB : (sharpOutputEnergy x large).nonnegative)
    (hInterval : ∀ l u : ℝ, l < u → Icc l u ⊆ s →
      ∃ (v : ℕ → x.H.E) (f : ℕ → ℝ → x.H.E) (C D δ : ℝ), 0 ≤ D ∧ 0 < δ ∧
        (∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
          x.F.energy.graphBound p ((x.F.scaling (sharpScale n)).symm (v i)) (C*a^p')) ∧
        (∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l u, let a : ℝ := (i:ℝ)^4
          let bra := if large then f i t else (x.F.scaling (sharpScale n)).symm (f i t)
          (sharpOutputEnergy x large).graphBound (-j) bra (D*a^(-(5*r/3)))) ∧
        (∀ᶠ i : ℕ in atTop, ∃ t ∈ Icc l u, δ ≤
          ‖⟪f i t,exitRun w (closingPulse c t z hz) (sharpScale n) (sharpStrength large n) (v i)⟫_ℂ‖)) :
    Dense {t : s | ∃ v u, Graph (x.F.energy.power p) v u ∧
      ¬ (sharpOutputEnergy x large).graphBound j
        (sharpPhysicalExit w z hz large n t v) ((N : ℝ)*‖u‖)} := by
  apply sharpReturn_dense_graphTests_of_intervals x.F.energy (sharpOutputEnergy x large) hs
  intro l u hlu hsub
  obtain ⟨v,f,C,D,δ,hD,hδ,hIn,hOut,hPair⟩ := hInterval l u hlu hsub
  have ha : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact sharpReturn_graphTest_on_interval x.F.energy (sharpOutputEnergy x large) hB ha hslack
    (Nat.cast_nonneg N) hD hδ (sharpPhysicalExit w z hz large n)
    (fun i => (x.F.scaling (sharpScale n)).symm (v i))
    (fun i t => if large then f i t else (x.F.scaling (sharpScale n)).symm (f i t))
    hIn hOut (hPair.mono fun i ⟨t,ht,hpair⟩ =>
      ⟨t,ht,by simpa only [sharpPhysicalExit_pairing_eq] using hpair⟩)

end QG.Scalar.Fields
