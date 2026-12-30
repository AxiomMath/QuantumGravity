import QG.Scalar.Measurements.Stations.Variation.StationVaryFlat
import QG.Scalar.Measurements.Stations.Variation.StationVaryWave
import QG.Scalar.Measurements.Stations.Variation.StationVaryTrace
import QG.Scalar.Measurements.Stations.Waves.StationWaveEnergy

/-! The physical control and the standard radial energy on the same ball. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {p : Param} {I : Band}
  {n d : ℕ} {Z : StationCellCore} {U : Set StationCellPoint} {F₀ : StationCellBasis n}

/-- A single constant works for the Cauchy differences of any two classical
realizations. The angular weight is the one for the flat equatorial form. -/
theorem SeedBox.vary_difference (B : SeedBox e hχ b τ p) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix d Z.wave F₀) U c.G b p y B.r)
    (hZ : Z.Analytic U) {w H R : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (A : Fin (d+1) → ℕ → ℝ) {u v : Param × (ℝ × ℝ) → ℝ}
    (huv : ∀ θ ∈ closedBall p B.r, ∀ a : ℝ × ℝ, 0 ≤ a.1 → a.1+a.2 ≤ b → 0 ≤ a.2 →
      ContDiffAt ℝ 1 u (θ,a) ∧ ContDiffAt ℝ 1 v (θ,a)) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F₀ s (stationCellCoord b θ.val cell)
    ∃ L > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {k : Scale N} {m E : ℝ}
      (M : StationOddMenu k P.disks) (S : StationPhysicalArray P f m w E M)
      (z : S.slots.layout.Ports → Bool → ℝ),
      let mass := M.modeMass S.slots.layout z
      ∀ (t : ℝ), t ≤ 0 →
      ∀ (F : P.box → ℕ → Profile) (J : P.box → ModeIndex → ℝ × ℝ → ℝ),
      (∀ θ : P.box, let X := Z.conformal c.G b θ.val
        let u₀ := fun a => u (θ.val,a)
        let v₀ := fun a => v (θ.val,a)
        StationTraceJets I X Z (stationCellParam c.G b (θ.val,0,0)) d N H A mass
          (∑ i, ∑ s, z i s • S.slots.rowSample θ i s) (F θ) ∧
        R⁻¹ ≤ X I.A ∧ StationWaveControl b t R d u₀ v₀ ∧
        ∀ j, StationWaveField b t d (stationWavePotential id u₀ v₀ j) (J θ j)
          (fun i => F θ i j)) →
      ∀ (θ φ : P.box) (j : ModeIndex),
        let Y := J θ j - J φ j
        IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 j)
          (stationWaveTime Y 0) (0,x)) (Ioc 0 b) ∧
        0 ≤ stationWaveCut b 0 0 j Y 0 ∧
        stationWaveCut b 0 0 j Y 0 ≤
          L*(N:ℝ)^3*‖θ.val-φ.val‖^2*(1+(j.degree:ℝ)/N)^4*mass j := by
  intro P f
  have hb := hI.positive
  obtain ⟨K,_,hPot⟩ := stationVary_potential hb (isCompact_closedBall p B.r)
    (convex_closedBall p B.r) huv
  obtain ⟨A₀,h₀,hTrace⟩ := B.vary_traces hτ V hI T hZ hw hH A K
  obtain ⟨A₁,h₁,hDiff⟩ := stationVary_wave hR
  have hR₀ := zero_lt_one.trans_le hR
  refine ⟨R*(A₁*A₀),by positivity,?_⟩
  intro N hN k m E M S z mass t ht F J hJ θ φ j Y
  obtain ⟨hF,hX,hC,hY⟩ := hJ θ
  obtain ⟨hG,hX',hC',hZ'⟩ := hJ φ
  have hCharge := hTrace hN M S z θ φ hF hG j
  have hSmall := hDiff ht hb hC hC' j (J θ j) (J φ j) (F θ) (F φ) (hY j) (hZ' j)
    (hF.wave_data hX j 0 (Nat.zero_le _)) (hG.wave_data hX' j 0 (Nat.zero_le _))
    (hPot θ.val θ.property φ.val φ.property j)
  have hReg (x : ℝ) (hx : x ∈ Ioc 0 b) : ContDiffAt ℝ 1 (stationWaveTime Y 0) (0,x) := by
    have hIn : (0:ℝ)+x ≤ b := by simpa using hx.2
    rw [stationWaveTime_zero]
    exact (((hY j).regular (0,x) ht hIn hx.1).sub
      ((hZ' j).regular (0,x) ht hIn hx.1)).of_le (by exact_mod_cast (show 1 ≤ d+2 by omega))
  have hi := hSmall.1
  rw [← stationWaveTime_zero (J θ j - J φ j)] at hi
  obtain ⟨hi',hn,he⟩ := stationVary_flat hR ht hb hC j Y 0 hReg hi
  refine ⟨hi',hn,he.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hSmall.2.2.trans
    (mul_le_mul_of_nonneg_left hCharge h₁.le)) hR₀.le).trans_eq (by simp only [mul_assoc,mass])

end QG.Scalar.Measurements.Stations
