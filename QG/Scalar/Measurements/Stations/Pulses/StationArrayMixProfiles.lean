import QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
import QG.Scalar.Measurements.Stations.Readout.StationHeldMix

/-! The selected initial columns inherit the full row array's bounds. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical.Stations QG.Canonical.StationRows
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The all-coefficient station energy and graph bounds on any finite port type. -/
def stationBoundedAxesOn {ι : Type} [Fintype ι] (N : ℕ) (b C : ℝ)
    (f : ι → Bool → Amp) : Prop :=
  Shift (fun i => f i false) (fun i => f i true) ∧
    ∀ a : ι → Bool → ℝ,
      let r := ∑ i, ∑ j, (a i j)^2
      let u := ∑ i, ∑ j, a i j • f i j
      let y := weightedAmp u (fun v => Real.sqrt (b*‖v‖))
      Amplitude y ∧ (N:ℝ)*r/C ≤ normAmp y^2 ∧ normAmp y^2 ≤ C*N*r ∧
      ∀ j : ℕ, j ≤ 8 →
        let g := weightedAmp u fun v => (1+b*‖v‖)^j
        Amplitude g ∧ normAmp g ≤ C*(N:ℝ)^j*Real.sqrt r

theorem stationBoundedAxesOn.mix {N : ℕ} {k : Scale N} (A : Layout k) {b C : ℝ}
    {f : A.Ports → Bool → Amp} {g : k.Ports → Bool → Amp}
    (hf : stationBoundedAxesOn N b C f)
    (h : ∀ i s, g i s =ᵐ[volume] ∑ j, stationArrayMixMatrix A j i • f j s) :
    stationBoundedAxesOn N b C g := by
  refine ⟨stationArrayMix_shift A hf.1 h, fun a => ?_⟩
  dsimp only
  have hSynthesis := stationArrayMix_synthesis A h a
  have hWeight (ω : Space3 → ℝ) :
      weightedAmp (∑ i, ∑ s, a i s • g i s) ω =ᵐ[volume]
        weightedAmp (∑ j, ∑ s, stationArrayMixCoefficients A a j s • f j s) ω :=
    hSynthesis.mono (fun _ he => by simp only [weightedAmp, he])
  have hBounds := hf.2 (stationArrayMixCoefficients A a)
  dsimp only at hBounds
  rw [stationArrayMixCoefficients_sq A a] at hBounds
  obtain ⟨hy, hLow, hUpper, hGraph⟩ := hBounds
  have hY := hWeight (fun v => Real.sqrt (b*‖v‖))
  refine ⟨amplitude_of_ae_eq hy hY.symm, ?_, ?_, fun j hj => ?_⟩
  · rwa [normAmp_ae_eq hY]
  · rwa [normAmp_ae_eq hY]
  · have hG := hWeight (fun v => (1+b*‖v‖)^j)
    exact ⟨amplitude_of_ae_eq (hGraph j hj).1 hG.symm, (normAmp_ae_eq hG).trans_le (hGraph j hj).2⟩

variable {c : Constants} {x : Realized c} {N : ℕ} {k : Scale N}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H}

/-- The actual selected column is the same real mixing of the initial
row amplitudes, as an equality of Lebesgue classes. -/
theorem stationEquatorialSelected_ae (A : Slots P k) (θ : P.box) (i : k.Ports) (s : Bool) :
    (P.right θ.val θ.property).f (A.sample θ i s) =ᵐ[volume]
      A.layout.selected (fun j => (P.right θ.val θ.property).f (A.rowSample θ j s)) i := by
  let V := P.right θ.val θ.property
  let F (r : Fin A.layout.rows) := A.rowSample θ ((r,i.1.2),i.2) s
  let a (r : Fin A.layout.rows) := A.layout.mixing i.2.1 i.2.2 r (A.layout.select i.1.1)
  have hF (r : Fin A.layout.rows) := (A.rowShape θ ((r,i.1.2),i.2) s).1
  have hSample := (A.shape θ i s).1.1
  have hZero : completed (P.D θ.val).B (0 : Profile) := by
    simpa only [sub_self] using QG.Scalar.Laboratory.completed_sub_profiles hSample hSample
  have hVZero : V.f 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using V.realLinear 0 0 hZero hZero (-1)
  have hSum (J : Finset (Fin A.layout.rows)) :
      completed (P.D θ.val).B (∑ r ∈ J, a r • F r) ∧
      V.f (∑ r ∈ J, a r • F r) =ᵐ[volume] ∑ r ∈ J, a r • V.f (F r) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro hZero hVZero
    | @insert j J hj ih =>
        simp only [Finset.sum_insert hj]
        have hScaled := (station_patch_real_smul (hF j) (a j)).1
        have hNeg := QG.Scalar.Laboratory.completed_sub_profiles hZero ih.1
        have hTotal : completed (P.D θ.val).B (a j • F j + ∑ r ∈ J, a r • F r) := by
          simpa only [zero_sub, sub_neg_eq_add] using
            QG.Scalar.Laboratory.completed_sub_profiles hScaled hNeg
        exact ⟨hTotal, (V.realLinear (F j) _ (hF j).1 ih.1 (a j)).trans
          (EventuallyEq.rfl.add ih.2)⟩
  rw [A.mixed θ i s]
  exact (hSum Finset.univ).2

theorem stationArray_boundedAxes (A : Slots P k) (θ : P.box) {C : ℝ}
    (hRows : stationBoundedAxesOn N b C
      (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) :
    QG.ScalarModel.Stations.boundedAxes k b C
      (fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) := by
  change stationBoundedAxesOn N b C (fun i s => (P.right θ.val θ.property).f (A.sample θ i s))
  refine stationBoundedAxesOn.mix A.layout hRows (fun i s => ?_)
  rw [stationArrayMixMatrix_selected]
  exact stationEquatorialSelected_ae A θ i s

end QG.Scalar.Measurements.Stations
