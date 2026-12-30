import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMenu
import QG.Scalar.Measurements.Stations.AngularModes.StationCosineLayout
import QG.Scalar.Measurements.Stations.AngularModes.StationOddArray

/-! The physical slots, with the complete radial grid and original angular
columns retained for the launch and the higher graph estimates. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows QG.Canonical.StationPlacement

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {χ : Test} {b : ℝ}

/-- Both lists are measured on the same marked right inverse. The affine
locations are independent of the mark, and all rows have nominal dates. -/
structure StationPhysicalArray (P : Prior e χ b Barriers.modes)
    (f : P.box → Cell → Bool → ℝ → ℝ) (d w E : ℝ)
    {N : ℕ} {k : Scale N} (M : StationOddMenu k P.disks) where
  slots : Slots P k
  cell : Fin slots.layout.rows → Cell
  hit : Fin slots.layout.rows → ℝ
  rows : slots.layout.rows = stationCosinePeriod k + stationCosinePeriod k
  selected : ∀ j disk r i, slots.layout.mixing j disk r (slots.layout.select i) =
    stationCosineCoefficient (stationCosinePeriod k) (stationCosineFrequency i) r.val
  common : ∀ j disk j' disk', slots.layout.mixing j disk = slots.layout.mixing j' disk'
  inside : ∀ i, (cell i).range ⊆ P.layer.range
  midpoint : ∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center
  ordered : ∀ i j, i < j → (cell j).upper < (cell i).lower
  width : ∀ i, (cell i).upper - (cell i).lower = w*(b/N)
  center : ∀ i, (cell i).center = P.layer.center - (i.val:ℝ)*(d*(b/N))
  nominal : ∀ i, StationReservedCentre (P.D P.center) (cell i) (hit i) ∧
    slots.date i = date (P.D P.center) (hit i)
  raw : ∀ θ, slots.rowSample θ = M.row (A := slots.layout) (fun i => f θ (cell i))
  energy : ∀ θ : P.box,
    let J := P.right θ.val θ.property
    stationAxisEnergy N b E (fun i s => J.f (slots.rowSample θ i s)) ∧
    stationAxisEnergy N b E (fun i s => J.f (slots.sample θ i s))

variable {hχ : Completion χ} {τ C y : ℝ} {u : Param} {I : Band}
  {ι : Type} {n : ℕ} {H : StationCellPoint → Matrix ι (Fin n × Bool) ℝ}
  {U : Set StationCellPoint}

/-- Fix the radial mesh and angular windows, then choose the frequency
aperture. All constants for the two lists precede the scale, oscillator
level, labels and programmed background. -/
theorem SeedBox.station_arrays (B : SeedBox e hχ b τ u) (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice H U c.G b u y B.r)
    (F : StationCellBasis n) {ρ : ℝ} (hρ : 0 < ρ) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∃ d > (0:ℝ), ∃ w ∈ Ioo (0:ℝ) d, ∃ p : ℕ, ∃ Z : ∀ j, StationAngularCutoff (P.disks j) p,
      ∀ {l A v D : ℝ}, 0 < l → 0 < A → 0 < v → 0 < D →
      ∃ δ > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ W : ℕ → ℝ, (∀ r, 0 ≤ W r) ∧
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) ε ∧
        ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
          (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∃ M : StationAngularMenu Z l A v D K W (ε N) k,
            Nonempty (StationPhysicalArray P f d w E M.menu) := by
  intro P f
  obtain ⟨d,hd,w,hw,hGrid⟩ := stationAffineGrid_centered I B.spans.1 (by positivity : 0 ≤ 40*ρ)
  obtain ⟨p,⟨Z⟩⟩ := stationAngularCutoff P.disks
  refine ⟨d,hd,w,hw,p,Z,?_⟩
  intro l A v D hl hA hv hD
  obtain ⟨δ,hδ,K,hK,W,hW,ε,hε,hRapid,hMenu⟩ :=
    stationAngularMenu P.apart Z hl hA hv hD
  obtain ⟨E,hE,hArray⟩ := B.station_odd_array hτ hTime V hI T F hw.1 (hW 1)
  refine ⟨δ,hδ,E,hE,K,hK,W,hW,ε,hε,hRapid,?_⟩
  filter_upwards [hMenu] with N hm
  intro k hk hc
  obtain ⟨M⟩ := hm k hc
  obtain ⟨Q,hRows,hSelected,hCommon⟩ := stationCosine_layout_exists k
  have hSize : (Q.rows:ℝ) ≤ 40*ρ*N := by
    rw [hRows,stationCosinePeriod]
    push_cast
    linarith only [hk]
  obtain ⟨cell,hMid,hIn,hOrder,hWidth,hCenter,_⟩ := hGrid M.grid.scale hSize
  obtain ⟨hf,hit,t,ht,ho,hh,he⟩ := hArray M.grid.scale Q M.menu cell hIn hMid hOrder hWidth
    (fun a => by simpa only [pow_one,Nat.mul_one] using M.moments Q a 1)
  exact ⟨M,⟨⟨M.menu.slots (A := Q) _ hf t ht ho,cell,hit,hRows,hSelected,hCommon,
    hIn,hMid,hOrder,hWidth,hCenter,hh,fun _ => rfl,he⟩⟩⟩

end QG.Scalar.Measurements.Stations
