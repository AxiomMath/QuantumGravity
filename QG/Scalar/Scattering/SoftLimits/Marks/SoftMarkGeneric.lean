import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPort
import QG.Scalar.Scattering.Trees.Expansion.FastTreeChart
import QG.Scalar.Scattering.Radial.OccupationPacketNorm

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Fields

def softMarkTurn (b : Bool) (q : Shell 2) (p : Space3) : Space3 × Space3 :=
  let u := if b then q 0-p else p
  (u,q 0-u)

theorem softMark_generic (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (κ π : Equiv.Perm (Fin 3)) (b : Bool) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ y : Shell 2 × Space3 ∂volume,
      let w := fastTreeDaughters y.1 y.2 ∘ κ
      let v := w ∘ π
      total (c.hbar • firstTwo w) ∈ futureCone ∧
      (∀ i, fastTreeIncident v i ≠ 0) ∧
      ∃ α β : ℂ,
        Tendsto (fun z : ℕ × (Space3 × Space3) =>
          X.scaled c D (s (r z.1)) (a (s (r z.1))) z.2)
          (atTop ×ˢ 𝓝 (v 0,v 1)) (𝓝 α) ∧
        Tendsto (fun z : ℕ × (Space3 × Space3) =>
          Y.scaled c D (s (r z.1)) (a (s (r z.1))) z.2)
          (atTop ×ˢ 𝓝 (softMarkTurn b y.1 y.2)) (𝓝 β) := by
  obtain ⟨rX, hrX, hX⟩ := X.subseq c D ha s hs
  obtain ⟨rY, hrY, hY⟩ := Y.subseq c D ha (s ∘ rX) (hs.comp hrX)
  have hW : Measure.QuasiMeasurePreserving
      (fun y : Shell 2 × Space3 => fastTreeDaughters y.1 y.2 ∘ κ) volume volume := by
    have hChart := ((fastTreeChart_preserving 1).symm (fastTreeChart 1)).quasiMeasurePreserving
    simpa only [Function.comp_def, fastTreeChart_symm] using
      (Boson.shell_perm_preserving κ).quasiMeasurePreserving.comp hChart
  have hV : Measure.QuasiMeasurePreserving
      (fun y : Shell 2 × Space3 => (fastTreeDaughters y.1 y.2 ∘ κ) ∘ π) volume volume :=
    (Boson.shell_perm_preserving π).quasiMeasurePreserving.comp hW
  have hPair : Measure.QuasiMeasurePreserving
      (fun z : Space3 × Space3 => (![z.1,z.2] : Shell 2)) volume volume :=
    ((volume_preserving_piFinTwo (fun _ : Fin 2 => Space3)).symm
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Space3))).quasiMeasurePreserving
  have hFirst : Measure.QuasiMeasurePreserving (firstTwo : Shell 3 → Shell 2) volume volume :=
    hPair.comp (fastTreePair_quasi 1)
  have hTurn : Measure.QuasiMeasurePreserving
      (fun y : Shell 2 × Space3 => softMarkTurn b y.1 y.2) volume volume := by
    cases b
    · exact softMark_pair_pull true true
    · have hSwap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3)
          volume volume := Measure.measurePreserving_swap
      simpa only [Function.comp_def, Prod.swap, softMarkTurn, softMarkPair, ite_true,
        sub_sub_cancel] using hSwap.quasiMeasurePreserving.comp (softMark_pair_pull true true)
  have hTimelike : ∀ᵐ k : Shell 2 ∂volume, total (c.hbar • k) ∈ futureCone :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) c.quantum.ne').ae
      ((ae_shell_massShell c (n := 2) le_rfl).mono fun _ => future_total_of_massShell)
  refine ⟨rX ∘ rY, hrX.comp hrY, ?_⟩
  filter_upwards [(hFirst.comp hW).ae hTimelike,
    ((fastTreeIncident_quasi 1).comp hV).ae (ae_shell_leg_ne_zero 2),
    ((fastTreePair_quasi 1).comp hV).ae hX, hTurn.ae hY] with y ht hne hx hy
  obtain ⟨α, hα⟩ := hx
  obtain ⟨β, hβ⟩ := hy
  exact ⟨ht, hne, α, β, hα.comp (hrY.tendsto_atTop.prodMap tendsto_id), hβ⟩

end QG.Scalar.Scattering
