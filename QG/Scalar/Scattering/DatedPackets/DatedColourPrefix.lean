import QG.Scalar.Scattering.DatedPackets.DatedColourAdjacent
import QG.Scalar.Scattering.DatedPackets.DatedColourReach
import QG.Scalar.Scattering.DatedPackets.DatedColourGraph

/-! Keep the literal shell windows and pass to the physical colour
generator on every fixed occupation cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

variable {N : ℕ} {w : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {R : WickShellRamp} {ρ : ℝ → ℝ}

open private colour_length colour_single_sum from QG.Scalar.Scattering.Products.PoleColourPrice

namespace SplittingWindows

/-- Window at index one. Its input clip in the prefix graph is at index zero. -/
def DatedWindow (w : SplittingWindows N c) (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) {H : Hilbert} (S : Sectors H) (U : ℕ → Op H) : Prop :=
  ∀ n u v, ⟪u, U n v⟫_ℂ =
    wickVertexDyadic_windowForm C c R ρ ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n))
      (w.I n) S (w.cap n) (w.F n) ((2*w.C₁+1)*((1 : ℕ)+1 : ℝ)) u v

def datedShell (w : SplittingWindows N c) {H : Hilbert} (S : Sectors H)
    (U : ℕ → Op H) (n : ℕ) : Op H :=
  let r := (2 : ℝ)^(w.d+n)
  wickVertexDyadic_projectedShell S c.hbar (w.C₁/r) (w.C₂/r^2) (U n + (U n).adjoint)

variable {U : ℕ → Op x.H}

theorem DatedWindow.prefix (hU : w.DatedWindow C R ρ S U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) v, v ∈ orderedLow S m →
      (S.fock c.hbar).energy.P (Iic (c.hbar * (1/L))) v = v →
        ‖(∑ n ∈ I, w.datedShell S U n) v‖ ≤ L ^ (-1+ε) * ‖v‖ := by
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hℓ (n : ℕ) : 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1+r n) :=
    colour_length (w.stage n).1 (w.stage n).2
  have hD : 0 ≤ (2*w.C₁+1)*((1 : ℕ)+1 : ℝ) := mul_nonneg
    (by linarith [w.energy, c.quantum]) (by positivity)
  obtain ⟨K,hK,hPrice⟩ := datedColour_price C c R hρ hρ₀ hρ₁ m
  filter_upwards [poleDyad_annular hK zero_lt_one hε,
    eventually_gt_atTop (0 : ℝ)] with L hsum hL I v hv hE
  refine colour_single_sum v (w.datedShell S U) I (fun n => K*ℓ n^120/r n) ?_
    (fun n => L ≤ 24*1*r n*ℓ n) ?_ (hsum w.d ℓ hℓ)
  · intro n
    exact hPrice (hr n) (hℓ n).1 (w.I n) (w.meets n) (w.covers n) S hD
      (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) (U n) (hU n)
      (w.C₁/r n) (w.C₂/(r n)^2) v hv
  · intro n hn
    exact datedColour_floor C c R ρ (hr n) (hℓ n).1 (w.I n) (w.meets n) S (w.cap n)
      (w.F n) (w.bounded n) (w.cutoff n) _ _ _ (U n) (hU n) hL v hE
      (by simpa only [mul_one] using lt_of_not_ge hn)

/-- The actual block prefix, with its fixed input and output energy
clips, converges to the generator on every sufficiently low number window. -/
def DatedLimit (w : SplittingWindows N c) (x : Realized c) (S : Sectors x.H)
    (i : Fin 2) (U : ℕ → Op x.H) (G : Spectrum x.H) : Prop :=
  ∀ m : ℕ, ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m →
    boundedEnergy x (c.hbar * (1/L)) v →
    Tendsto (fun j => (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i j,
      w.datedShell S U n) v) atTop (𝓝 (datedColourApply G v))

set_option maxHeartbeats 850000 in
theorem DatedWindow.graph (hU : w.DatedWindow C R ρ S U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hF : x.F = S.fock c.hbar) (i : Fin 2)
    (hg : ∀ j v, wickVertexDyadic_colourTailVacuum S w.d w.J i.val j v = v →
      (S.fock c.hbar).energy.P (Iic ((2*w.C₁+1)*((0 : ℕ)+1 : ℝ))) v = v →
        Graph G.operator v ((∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i j,
          w.datedShell S U n) v)) :
    DatedColourStep x S G ∧ w.DatedLimit x S i U G := by
  let I := wickVertexDyadic_colourBlockPrefix w.d i
  let T := w.datedShell S U
  have hD : 0 ≤ (2*w.C₁+1)*((1 : ℕ)+1 : ℝ) :=
    mul_nonneg (by linarith [w.energy, c.quantum]) (by positivity)
  have hl (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
        Graph G.operator v (datedColourApply G v) ∧
        Tendsto (fun j => (∑ n ∈ I j, T n) v) atTop (𝓝 (datedColourApply G v)) ∧
        ‖datedColourApply G v‖ ≤ L ^ (-1+ε) * ‖v‖ := by
    filter_upwards [hU.prefix (x := x) hρ hρ₀ hρ₁ m hε, eventually_ge_atTop (1 : ℝ)]
      with L hprice hL v hv hE
    have hcap : c.hbar * (1/L) ≤ (2*w.C₁+1)*((0 : ℕ)+1 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le zero_lt_one hL) c.quantum.le
      simp only [Nat.cast_zero, zero_add, mul_one, div_one] at h ⊢
      linarith [w.energy, c.quantum]
    have hpos := zero_lt_one.trans_le hL
    rw [boundedEnergy, hF] at hE
    obtain ⟨y,hy,ht,hn⟩ := datedColour_graph S w.d w.J i c.hbar
      (fun j => ∑ n ∈ I j, T n) hcap (Real.rpow_nonneg hpos.le (-1+ε)) hg
      (fun j => hprice (I j)) v hv hE
    rw [datedColourApply_eq hy]
    exact ⟨hy,ht,hn⟩
  constructor
  · intro m ε hε
    filter_upwards [hl m ε hε, datedColour_reach C c R hρ hρ₀ hρ₁ w hε]
      with L hgraph hreach v hv hE
    obtain ⟨hgraph',hconv,hprice⟩ := hgraph v hv hE
    rw [boundedEnergy, hF] at hE
    obtain ⟨ha,hn,he⟩ := datedColour_pass S T I hconv hv
      (fun n => datedColour_adjacent C c R ρ _ _ (w.I n) S (w.cap n) (w.F n) _ _ _ (U n)
        (hU n) hv)
      (fun n => hreach n S hD (U n) (hU n) v hE)
    exact ⟨hgraph',hn, by rw [boundedEnergy, hF]; exact he, hprice, ha⟩
  · intro m
    filter_upwards [hl m 1 one_pos] with L h v hv hE
    exact (h v hv hE).2.1

end SplittingWindows
end QG.Scalar.Scattering
