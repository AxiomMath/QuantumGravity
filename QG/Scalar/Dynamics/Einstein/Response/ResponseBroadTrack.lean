import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadRun
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadValues

/-! Signed waits at each prefix give the broad response on the
original ordered list. No rate of convergence is imposed on the
intermediate centres. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {L b : ℕ → ℝ} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

/-- One history with signed cut motions and the quadratic comparison
at its last mark. Each observation uses its own incident sequence. -/
def ResponseBroadTrack (w : Field x) (e : Canonical.Background x) (L b : ℕ → ℝ)
    (d : History) : Prop :=
  ∃ y : ℕ → ℕ → Amp, (∀ n, y 0 n = 0) ∧
    (∀ i ≤ d.length, ∀ᶠ n in atTop, Amplitude (toAmp c (y i n))) ∧
    (∀ᶠ n in atTop, X 0 (y d.length n)) ∧
    Tendsto (fun n => xNorm 0 (y d.length n - Canonical.follow e (scaled (b n) d)) / (b n)^2)
      atTop (𝓝 0) ∧
    ∀ i < d.length, ∃ V, BroadComparison x L
      (fun n =>
        let h := scaled (b n) d
        cutWait w (L n) (waitTime h i)
          (y i n + energyData c (h[i]?.getD (0,0)).1) (y (i+1) n)) V

theorem response_broad_datum_of_tracks (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : ComovingPrice x x.J.symm) (s : TestsAtMarks)
    (hb : SmallSignal L b)
    (h : ∀ d, ResponseBroadTrack w e L b d) : ResponseBroadDatum w e s L b := by
  apply response_broad_datum_of_runs w hx hF hJ hb
  choose y zero valid last close step using h
  refine ⟨fun n d => y d d.length n,?_⟩
  intro mark _ d
  exact ⟨(last d).and (valid d _ le_rfl),close d,
    response_broad_run w (b := b) hx hb.1 (d := d) (zero d) (valid d) (step d)⟩

end QG.Scalar.Fields
