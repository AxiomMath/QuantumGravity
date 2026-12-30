import QG.Scalar.Scattering.Products.PoleColourPrice
import QG.Scalar.Scattering.Products.PoleRegistration

/-! The two true splitting groups and their action on the single-particle
subspace, with the dyadic start chosen before the stage schedule. -/

noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Fields Boson Recognition

variable {N : ℕ} {c : Constants} {x : Realized c} {H : Hilbert}

theorem SingleColour.transport {p : Packets x} {V : Fin 2 → ℝ → Unitary x.H x.H}
    (h : ∀ i, SingleColour p (V i)) : SingleTransport p ((V 0 1).trans (V 1 1)) := by
  unfold SingleColour at h
  choose G hStone hs hb using h
  have ht : -(-1/c.hbar)*c.hbar = 1 := by
    rw [neg_div, neg_neg, div_mul_cancel₀ _ c.quantum.ne']
  have hB (a b : ℝ) (ha : 0 < a) (hab : a < b) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ L in atTop, ∀ g, Amplitude g → inBand (a/L) (b/L) g →
        ∀ i, ∃ w, Graph (G i).operator (p.single g) w ∧ ‖w‖ ≤ L^(-1+ε) * normAmp g := by
    filter_upwards [eventually_all.mpr (fun i => hb i a b ha hab ε hε)] with L hL g hg hband i
    exact hL i g hg hband
  simpa only [ht] using SingleTransport.of_stone p (U := fun i t => V i (-t*c.hbar))
    hStone (fun g hg i => hs i g hg) hB

/-- The shared physical data of the two square-block colours. -/
structure SplittingWindows (N : ℕ) (c : Constants) where
  d : ℕ
  J : ℕ → ℝ
  stage : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n))
  I : ℕ → Finset (WickVertexShellCell N)
  cap : ℕ → ℕ
  F : ℕ → ℕ → ℝ
  bounded : ∀ n a, |F n a| ≤ 1
  cutoff : ∀ n a, cap n < a → F n a = 0
  C₁ : ℝ
  C₂ : ℝ
  energy : 2*c.hbar ≤ C₁
  square : 2*c.hbar^2 ≤ C₂
  meets : ∀ n t, t ∈ I n → ∃ k ∈ t.region,
    k ∈ wickVertexPhysicalShell ((2 : ℝ)^(d+n)) (wickVertexDyadicStageLength (J n))
  covers : ∀ n, ∀ᵐ k ∂(volume : Measure Space3),
    k ∈ wickVertexPhysicalShell ((2 : ℝ)^(d+n)) (wickVertexDyadicStageLength (J n)) →
      ∃! t, t ∈ I n ∧ k ∈ t.region

namespace SplittingWindows

variable (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)

/-- Use the chronological physical product, retaining both strong limits. -/
def Rotation (w : SplittingWindows N c) (ρ : ℝ → ℝ) (S : Sectors H)
    (Z : Unitary H H) : Prop :=
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  ∃ (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
      (V : Fin 2 → ℝ → Unitary H H),
    (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) u v) ∧
    (∀ i M (t : ℝ) (u : H.E),
      let A (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
          (U i j n + (U i j n).adjoint)
      Tendsto (fun j => exp (((t : ℂ) * Complex.I) • A j) u) atTop (𝓝 (W i M t u))) ∧
    (∀ i (u : H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) u) (fun t => V i t u) atTop) ∧
    Z = (V 0 1).trans (V 1 1)

include hρ hρ₀ hρ₁

theorem exists_rotation (w : SplittingWindows N c) (hd : 25 ≤ w.d) (S : Sectors H) :
    ∃ Z, w.Rotation C R ρ S Z := by
  have h (i : Fin 2) := wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd w.J w.stage
    w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
  dsimp only at h
  choose U hU W V G hW _ _ _ _ hV _ _ using h
  exact ⟨_, U, W, V, hU, hW, hV, rfl⟩

/-- The floor depends only on the fixed splitting kernel. The estimate
holds for every rotation realized by the common limits. -/
theorem singleTransport (c : Constants) :
    ∃ d₀ : ℕ, 25 ≤ d₀ ∧ ∀ (w : SplittingWindows N c), d₀ ≤ w.d →
      ∀ {x : Realized c} (p : Packets x) (S : Sectors x.H), x.F = S.fock c.hbar →
        ∀ Z, w.Rotation C R ρ S Z → SingleTransport p Z := by
  obtain ⟨d₀, hd₀, h⟩ := poleColour_price C c R hρ hρ₀ hρ₁
  refine ⟨d₀, hd₀, ?_⟩
  rintro w hd x p S hFS Z ⟨U, W, V, hU, hW, hV, rfl⟩
  exact SingleColour.transport fun i => h p S hFS hd w.J w.stage w.I w.cap w.F w.bounded
    w.cutoff w.energy w.square i w.meets w.covers (U i) (hU i) (W i) (V i) (hW i) (hV i)

end SplittingWindows

end QG.Scalar.Scattering
