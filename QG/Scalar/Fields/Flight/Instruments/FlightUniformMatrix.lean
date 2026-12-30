import QG.Scalar.Fields.Flight.Instruments.FlightMatrixLimit
import QG.Scalar.Fields.Flight.Instruments.FlightShiftCompact

/-! Uniform bounded-matrix transfer from the returned Weyl letters.
All estimates are on the ordinary input and ordinary image columns. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Witness Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- A comparison of each Weyl line, uniform over the settings at
scale L, controls *every* bounded local insertion on prescribed compact
columns. The settings may include a record, mask, stop or clock. -/
theorem flight_uniform_matrix {c : Constants} {x : Realized c}
    {K Y : Hilbert} (J : Split x.H K Y) {ι : Type} [Fintype ι]
    {α : ℝ → Type*} (g : ∀ l, α l → AxisIndex ι → Amp)
    (hg : ∀ l s, Shift (fun i => g l s (i,false)) (fun i => g l s (i,true)))
    {D : Set Amp} (hD : IsCompact (ampLp '' D))
    (hd : ∀ f ∈ D, Amplitude f) (hmem : ∀ l s j, g l s j ∈ D)
    (U : ∀ l, α l → Unitary Y Y)
    (he : ∀ l s X, Commute (unitaryOp (U l s)) (J.right.pull X))
    (hw : ∀ j (t : ℝ) v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ s : α l,
      let W := J.left.pull (unitaryOp (x.F.D (t • g l s j)))
      ‖pullOp (U l s) W v - W v‖ ≤ ε)
    {V W : Set Y.E} (hV : IsCompact V) (hW : IsCompact W) (B : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ s : α l, ∀ A : Op Y, StationMatrixOn J (g l s) A →
      ‖A‖ ≤ B → ∀ v ∈ V, A v ∈ W → ‖pullOp (U l s) A v - A v‖ ≤ ε := by
  classical
  intro ε hε
  by_contra hUniform
  have hBad (n : ℕ) : ∃ (l : ℝ) (_ : (n:ℝ) ≤ l) (s : α l) (A : Op Y),
      StationMatrixOn J (g l s) A ∧ ‖A‖ ≤ B ∧
      ∃ v ∈ V, A v ∈ W ∧ ε < ‖pullOp (U l s) A v - A v‖ := by
    obtain ⟨l,hl,h⟩ := frequently_atTop.mp (not_eventually.mp hUniform) (n:ℝ)
    push Not at h
    obtain ⟨s,A,ha,hb,v,hv,hi,hfail⟩ := h
    exact ⟨l,hl,s,A,ha,hb,v,hv,hi,hfail⟩
  choose l hl s A ha hb v hv hi hfail using hBad
  have hl' : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  let a (n : ℕ) := g (l n) (s n)
  let Z (n : ℕ) := U (l n) (s n)
  obtain ⟨f,hf,φ,hφ,hAxes⟩ := flight_shift_compact a
    (fun n => hg _ (s n)) hD hd (fun n j => hmem _ (s n) j)
  obtain ⟨⟨u,w⟩,_,ψ,hψ,hLim⟩ := (hV.prod hW).tendsto_subseq
    (x := fun n => (v (φ n), A (φ n) (v (φ n)))) (fun n => ⟨hv _,hi _⟩)
  let σ := φ ∘ ψ
  have hv' : Tendsto (v ∘ σ) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hLim
  have hi' : Tendsto (fun n => A (σ n) (v (σ n))) atTop (𝓝 w) :=
    (continuous_snd.tendsto _).comp hLim
  have hScale := hl'.comp (hφ.comp hψ).tendsto_atTop
  have hLine (j : AxisIndex ι) (t : ℝ) (y : Y.E) :
      let X := fun n => J.left.pull (unitaryOp (x.F.D (t • a (σ n) j)))
      Tendsto (fun n => ‖pullOp (Z (σ n)) (X n) y - X n y‖) atTop (𝓝 0) := by
    intro X
    apply Metric.tendsto_nhds.mpr
    intro d hd'
    filter_upwards [hScale.eventually (hw j t y _ (half_pos hd'))] with n hn
    rw [Real.dist_eq,sub_zero,abs_norm]
    exact (hn (s (σ n))).trans_lt (half_lt_self hd')
  have h := flight_matrix_limit J f (a ∘ σ) hf (fun n => hg _ (s (σ n)))
    (fun j => (hAxes j).comp hψ.tendsto_atTop) (Z ∘ σ)
    (fun n => he _ (s (σ n))) hLine (A := A ∘ σ) (fun n => ha _) (fun n => hb _)
    (v := v ∘ σ) hv' hi'
  obtain ⟨n,hn⟩ := (h.eventually_lt_const hε).exists
  exact (hfail (σ n)).not_ge hn.le

end QG.Scalar.Fields
