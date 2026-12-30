import QG.Scalar.Measurements.Stations.AngularModes.StationPhysicalDegree

/-! Choose the angular aperture after the five windows and before the
column density, oscillator level and carrier ratios. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationDegreeAperture {X D : ℝ} (hX : 1 ≤ X) (hD : 0 < D) :
    ∃ v ∈ Ioo (0:ℝ) D, 2*(v/2)^2 < v^2 ∧ X*(v+v)^2 < D^2 := by
  have hx := zero_lt_one.trans_le hX
  let v := D/(4*X)
  have hv : 0 < v := by dsimp [v]; positivity
  have hv' : 4*X*v = D := mul_div_cancel₀ _ (by positivity : 4*X ≠ 0)
  have hs : v < D := by nlinarith only [hv',hv,mul_le_mul_of_nonneg_right hX hv.le]
  refine ⟨v,⟨hv,hs⟩,by nlinarith only [sq_pos_of_pos hv],?_⟩
  calc
    _ = 4*X*v*v := by ring
    _ = D*v := by rw [hv']
    _ < D^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_left hs hD

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {ι : Type} {n : ℕ} {H : StationCellPoint → Matrix ι (Fin n × Bool) ℝ}
  {U : Set StationCellPoint}

/-- The upper edge D is arbitrary. A single lattice, mixing matrix and
physical array work for every rounded band covering [v N/2, D N]. -/
theorem SeedBox.station_localized (B : SeedBox e hχ b τ u) (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice H U c.G b u y B.r)
    (F : StationCellBasis n) {ρ : ℝ} (hρ : 0 < ρ) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∃ m > (0:ℝ), ∃ w ∈ Ioo (0:ℝ) m, ∃ p : ℕ, ∃ Z : ∀ j, StationAngularCutoff (P.disks j) p,
      ∀ D > (0:ℝ), ∃ v ∈ Ioo (0:ℝ) D,
      ∃ δ > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ W : ℕ → ℝ, (∀ r, 0 ≤ W r) ∧
        ∃ ε η : ℕ → ℝ, (∀ N, 0 < ε N ∧ 0 < η N) ∧
          rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
        ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
          (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∃ (M : StationAngularMenu Z v v v v K W (ε N) k)
            (R : StationPhysicalArray P f m w E M.menu),
            ∀ (S : Finset ℕ), (∀ j : ℕ, v/2*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ S) →
            ∀ θ : P.box, let J := P.right θ.val θ.property
              stationDegreeList J P.layer S (η N) (fun i s => J.f (R.slots.rowSample θ i s)) ∧
              stationDegreeList J P.layer S (η N) (fun i s => J.f (R.slots.sample θ i s)) := by
  intro P f
  obtain ⟨m,hm,w,hw,p,Z,hArray⟩ := B.station_arrays hτ hTime V hI T F hρ
  obtain ⟨X,hX,hDegree⟩ := B.station_degree hτ V hI T F hw.1 Z
  refine ⟨m,hm,w,hw,p,Z,?_⟩
  intro D hD
  obtain ⟨v,hv,hlo,hhi⟩ := stationDegreeAperture hX hD
  obtain ⟨δ,hδ,E,hE,K,hK,W,hW,ε,hε,hr,hA⟩ := hArray hv.1 hv.1 hv.1 hv.1
  obtain ⟨η,hη,hs,hDg⟩ := hDegree (add_pos hv.1 hv.1) hv.1 (half_pos hv.1) hD hlo hhi hδ.le hK.le
  refine ⟨v,hv,δ,hδ,E,hE,K,hK,W,hW,ε,η,fun n => ⟨hε n,hη n⟩,hr,hs,?_⟩
  filter_upwards [hA,hDg] with N hN ht
  intro k hk hc
  obtain ⟨M,⟨R⟩⟩ := hN k hk hc
  exact ⟨M,R,fun S hS => ht M le_rfl le_rfl le_rfl hc S hS R⟩

end QG.Scalar.Measurements.Stations
