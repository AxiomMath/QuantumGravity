import QG.Scalar.Measurements.Stations.Variation.StationVaryForm
import QG.Scalar.Measurements.Stations.Variation.StationVaryDifference
import QG.Scalar.Measurements.Stations.Variation.StationVaryReference
import QG.Scalar.Measurements.Stations.Variation.StationVaryEnergy
import QG.Scalar.Measurements.Stations.Waves.StationSwitched

/-! Program comparison for a physical list at all real synthesis coefficients. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {p : Param} {I : Band}
  {Z : StationCellCore} {U : Set StationCellPoint} {F₀ : StationCellBasis 55}

def StationVaryList (c : Constants) (b : ℝ) {D : Set Param}
    (W : D → Label → ModeIndex → ℝ × ℝ → ℝ) (N : ℕ) (L : ℝ)
    {ι : Type} [Fintype ι] (f : D → ι → Bool → Amp) : Prop :=
  ∀ z : ι → Bool → ℝ, ∃ J : D → ModeIndex → ℝ × ℝ → ℝ,
    StationVarySynthesis c b W N L (∑ i, ∑ s, (z i s)^2)
      (fun θ => ∑ i, ∑ s, z i s • f θ i s) J

theorem StationVaryList.selected {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N}
    (S : Slots P k) {W : P.box → Label → ModeIndex → ℝ × ℝ → ℝ} {L : ℝ}
    (h : StationVaryList c b W N L
      (fun θ i s => (P.right θ.val θ.property).f (S.rowSample θ i s))) :
    StationVaryList c b W N L (fun θ i s => (P.right θ.val θ.property).f (S.sample θ i s)) := by
  intro z
  let a := stationArrayMixCoefficients S.layout z
  obtain ⟨J,hJ⟩ := h (stationArrayMixCoefficients S.layout z)
  rw [stationArrayMixCoefficients_sq] at hJ
  have he (θ : P.box) :
      (∑ i, ∑ s, z i s • (P.right θ.val θ.property).f (S.sample θ i s)) =ᵐ[volume]
      ∑ i, ∑ s, a i s • (P.right θ.val θ.property).f (S.rowSample θ i s) := by
    refine stationArrayMix_synthesis S.layout (fun i s => ?_) z
    rw [stationArrayMixMatrix_selected]
    exact stationEquatorialSelected_ae S θ i s
  refine ⟨J,hJ.slice,fun θ => ?_,fun θ w => ?_,hJ.reference,hJ.difference⟩
  · exact amplitude_of_ae_eq (hJ.valid θ) (he θ).symm
  · rw [realFrame_pair_congr Filter.EventuallyEq.rfl (he θ)]
    exact hJ.read θ w

/-- Uniform bounds at a fixed aperture, before the scale, layout,
mark and coefficients. The auxiliary degree cutoff for the lower tail
can be taken as large as needed independently of installed bands. -/
theorem SeedBox.vary_rows (B : SeedBox e hχ b τ p) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F₀) U c.G b p y B.r)
    (hZ : Z.Analytic U) {w R : ℝ} (hw : 0 < w) (hR : 1 ≤ R)
    {u v : Param × (ℝ × ℝ) → ℝ}
    (huv : ∀ θ ∈ closedBall p B.r, ∀ a : ℝ × ℝ, 0 ≤ a.1 → a.1+a.2 ≤ b → 0 ≤ a.2 →
      ContDiffAt ℝ 1 u (θ,a) ∧ ContDiffAt ℝ 1 v (θ,a)) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F₀ s (stationCellCoord b θ.val cell)
    ∀ {l t r : ℝ} (W : P.box → Label → ModeIndex → ℝ × ℝ → ℝ),
      (∀ θ : P.box, let X := Z.conformal c.G b θ.val
        let u₀ := fun a => u (θ.val,a)
        let v₀ := fun a => v (θ.val,a)
        StationWaveChart Z (stationCellParam c.G b (θ.val,0,0)) I X b l t r R u₀ v₀ ∧
        StationWaveWard b t u₀ v₀ (W θ) ∧
        StationOddReading (V θ.val θ.property) I (stationWaveFace b X (W θ))) →
      ∀ {j : ℕ} (Z₀ : ∀ i, StationAngularCutoff (P.disks i) j) {a δ K : ℝ},
        0 < a → 0 ≤ δ → 0 ≤ K → ∀ A : ℕ → ℝ, ∃ L > (0:ℝ),
        ∀ {N : ℕ} {k : Scale N} {ε : ℝ} (M : StationAngularMenu Z₀ a a a a K A ε k),
          (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∀ {m E : ℝ} (S : StationPhysicalArray P f m w E M.menu),
            StationVaryList c b W N L
              (fun θ i s => (V θ.val θ.property).f (S.slots.rowSample θ i s)) := by
  intro P f l t r W hW j Z₀ a δ K ha hδ hK A
  obtain ⟨H,hH,G,_,hJets⟩ := B.station_jets hτ V hI T hZ hw
  obtain ⟨L₀,hL₀,hDiff⟩ := B.vary_difference hτ V hI T hZ hw hH.le hR G huv
  obtain ⟨X,hX,hRef⟩ := stationVary_reference Z₀
  obtain ⟨Y,_,hNew⟩ := stationVary_energy Z₀
  let D := Real.sqrt (max X Y * (a+a)^2 + 1)
  have hPos : 0 < max X Y := zero_lt_one.trans_le (hX.trans (le_max_left _ _))
  have hD : 0 < D := by unfold D; positivity
  have hHigh {U : ℝ} (hu : U ≤ max X Y) : U * (a+a)^2 < D^2 := by
    rw [show D^2 = max X Y * (a+a)^2 + 1 from Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_lt (lt_add_one _)
  have hlo : 2*(a/2)^2 < a^2 := by nlinarith only [sq_pos_of_pos ha]
  obtain ⟨C₁,h₁,hFirst⟩ := hRef (add_pos ha ha) ha (half_pos ha) hD hlo
    (hHigh (le_max_left _ _)) hδ hK G hH.le hR A
  obtain ⟨C₂,_,hSecond⟩ := hNew (add_pos ha ha) ha (half_pos ha) hD hlo
    (hHigh (le_max_right _ _)) hδ hK hL₀.le A
  let L := max (R*C₁) C₂
  have hR₀ := zero_lt_one.trans_le hR
  refine ⟨L,(mul_pos hR₀ h₁).trans_le (le_max_left _ _),?_⟩
  intro N k ε M hk m E S z
  have hN := M.grid.scale
  have hb := hI.positive
  have ht := (hW ⟨p,mem_closedBall_self B.positive.1.le⟩).1.times.2.1
  choose F hF using fun θ : P.box => (hJets hN M.menu S θ).1 z
  have hField (θ : P.box) : ∃ J : ModeIndex → ℝ × ℝ → ℝ,
      ∀ i, StationWaveField b t 9
        (stationWavePotential id (fun a => u (θ.val,a)) (fun a => v (θ.val,a)) i) (J i)
        (fun n => F θ n i) := by
    have hc := (hW θ).1
    obtain ⟨hlt,_,hr,hrb⟩ := hc.times
    obtain ⟨Ω,ho,hΩ,hu,hv⟩ := hc.patch
    obtain ⟨J,_,hJ⟩ := (hF θ).evolve (b := b) (d := 8) rfl hlt (ht.trans hb)
      ((inv_pos.mpr hR₀).trans_le hc.layer.1) hr hc.layer.2
      (by linarith only [hlt,ht,hrb]) ho hΩ hu hv hc.matchFace
    exact ⟨J,fun i => (hJ i).field⟩
  choose J hJ using hField
  have hQ : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨J,?_,fun θ => ((S.energy θ).1.2 z).1,?_,?_,?_⟩
  · intro θ
    refine stationVary_slice ht hb (hJ θ) ?_
    intro i j hj
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (hW θ).1.times.2.2.2.not_ge
      (((((hF θ).face i).regular j (by omega)).2 h).2.le.trans (hW θ).1.layer.2)
  · intro θ w
    obtain ⟨hc,hWard,hRead⟩ := hW θ
    obtain ⟨hX,hd⟩ := hZ.wave_coordinate T.inside hI θ.property
    obtain ⟨hY,he⟩ := stationAxes_sum (V θ.val θ.property) (S.slots.rowSample θ)
      (fun i s => (S.slots.rowShape θ i s).1.1) z
    rw [← realFrame_pair_congr Filter.EventuallyEq.rfl he]
    apply stationVary_read _ hRead hWard ht hX hd ((inv_pos.mpr hR₀).trans_le hc.layer.1)
      (hc.layer.2.trans hc.times.2.2.2.le) hY _ _ (fun i => ((hF θ).face i).trace)
      (fun i => (((hF θ).face i).regular 0 (Nat.zero_le _)).2) (hJ θ) w
    · intro i
      have h := T.radial_width F₀ hI θ.property (B.rim_lower (B.covers θ.property))
        S.cell S.inside S.midpoint S.width (stationCellOrder_disjoint S.ordered)
        (M.menu.radialCoeff S.slots.layout z i)
      rw [S.raw θ,M.menu.placed_components S.slots.layout z T F₀ θ.val S.cell i]
      exact ⟨h.1,h.2.1⟩
    · intro i hi
      simp only [Finset.sum_apply,Pi.smul_apply,(S.slots.rowShape θ _ _).2 i hi,
        smul_zero,Finset.sum_const_zero]
  · intro θ i hi q hq
    have hc := (hW θ).1
    have he := hFirst M P.apart le_rfl le_rfl le_rfl hk (hF θ) hc.layer.1 hc.control
      (J θ) (hJ θ) 0 ⟨ht.le,hb⟩ i hi q hq
    refine stationVary_form (hF θ) hR hc.layer.1 ht.le hb hc.control (J θ) (hJ θ) hi q he ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hQ
  · intro θ φ q hq
    have he := hDiff hN M.menu S z t ht.le F J
      (fun ψ => ⟨hF ψ,(hW ψ).1.layer.1,(hW ψ).1.control,hJ ψ⟩) θ φ
    have h := hSecond M P.apart le_rfl le_rfl le_rfl hk S.slots.layout z ‖θ.val-φ.val‖
      (fun i => stationWaveCut b 0 0 i (J θ i - J φ i) 0)
      (fun i => (he i).2.1) (fun i => (he i).2.2) q hq
    refine ⟨fun i => ⟨(he i).1,(he i).2.1⟩,h.1,h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _)) hQ

end QG.Scalar.Measurements.Stations
