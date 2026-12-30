import QG.Scalar.Fields.Returns.Laws.ConfigurationAnnularApprox
import QG.Scalar.Fields.Returns.Laws.MomentumLabelDensity
import QG.Scalar.Fields.Returns.Laws.ScalarForceDensity
import QG.Scalar.Fields.Returns.Laws.ScalarMomentumDensity
import QG.Scalar.Fields.Returns.Laws.ClosingSynthesisDensity

/-! Frequency-local closing pulses synthesize the complete second-order return. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem energyData_sum (c : Constants) (z w : Label) :
    energyData c (z+w) = energyData c z + energyData c w := by
  funext k
  simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]

private def scalarMomentumPhase (c : Constants) : Test →ₗ[ℝ] Phase where
  toFun f := coordinates 0 (energyData c (0,(0,f)))
  map_add' f g := by
    rw [show ((0,(0,f+g)) : Label) = (0,(0,f)) + (0,(0,g)) by simp,
      energyData_sum, coordinates_add (Canonical.CarrierLabels.smoothLabels c (0,(0,f)) 0)
        (Canonical.CarrierLabels.smoothLabels c (0,(0,g)) 0)]
  map_smul' a f := by
    rw [show ((0,(0,a • f)) : Label) = a • (0,(0,f)) by simp,
      energyData_smul, coordinates_smul a (Canonical.CarrierLabels.smoothLabels c (0,(0,f)) 0)]
    rfl

private theorem scalarMomentumPhase_le (c : Constants) (f : Test) :
    ‖scalarMomentumPhase c f‖ ≤ ‖scalarL2 f‖ := by
  let z : Label := (0,(0,f))
  have hz := Canonical.CarrierLabels.smoothLabels c z 0
  have h := coordinates_norm_le_xNorm hz
  rw [xNorm_zero_eq_normAmp] at h
  refine h.trans ?_
  have he : normAmp (energyData c z) ^ 2 = ‖scalarL2 f‖ ^ 2 / 2 := by
    rw [← freeEnergy_eq_normAmp_sq c z, freeEnergy_flat, ← real_inner_self_eq_norm_sq]
    have hz0 : flat (sliceLap z.1) z.1 = 0 := by simp [z, flat]
    rw [hz0, sub_zero]
    congr 1
    simpa [z, flat, scalarL2] using (QG.Approximation.inner_test f f).symm
  nlinarith [show 0 ≤ normAmp (energyData c z) from Real.sqrt_nonneg _, norm_nonneg (scalarL2 f)]

private def cubicTensor (c : Constants) (a : Slice) : spatialTT :=
  ⟨cubicP c (a,0), (cubic_tt c (a,0)).2⟩

private def cubicScalar (c : Constants) (a : Slice) : Test :=
  cubicPi c (a,0)

private theorem force_sum {c : Constants} {x : Realized c} (B : Canonical.Background x)
    (as : List Slice) :
    (as.map (fun a => initialClosingForce B (a,0))).sum =
      ttMomentumPhase c (as.map (cubicTensor c)).sum +
      scalarMomentumPhase c (as.map (cubicScalar c)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    rw [initialClosingForce_configuration_phase]
    change (ttMomentumPhase c (cubicTensor c a) + scalarMomentumPhase c (cubicScalar c a)) +
      (ttMomentumPhase c _ + scalarMomentumPhase c _) = _
    abel

private theorem scalarPosition_cubicScalar (c : Constants) (f : Test) :
    cubicScalar c (0,f) = 0 := by
  simp [cubicScalar, cubicPi, scalarDivergence, multiplyTest]

private theorem scalarPosition_cubicTensor {c : Constants} {x : Realized c}
    (f : Test) : (cubicTensor c (0,f) : TensorL2) = scalarForce c f :=
  cubic_scalar x.Q.cutoff.chart x.Q.cutoff.series f

private theorem momentumLabel_split (c : Constants) (q : Slice) :
    coordinates 0 (energyData c (0,q)) =
      ttMomentumPhase c (spatialTTTest q.1) + scalarMomentumPhase c q.2 := by
  rw [ttMomentumPhase_test]
  change _ = _ + coordinates 0 (energyData c (0,(0,q.2)))
  rw [← coordinates_add (Canonical.CarrierLabels.smoothLabels c (0,(q.1,0)) 0)
    (Canonical.CarrierLabels.smoothLabels c (0,(0,q.2)) 0), ← energyData_sum]
  congr 2
  rcases q with ⟨p,f⟩
  simp

private theorem forces_approx_momentumLabel {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (q : Slice) {ε : ℝ} (hε : 0 < ε) :
    ∃ as : List Slice, (q.2 = 0 → ∀ a ∈ as, a.1 = 0) ∧
      ‖(as.map (fun a => initialClosingForce B (a,0))).sum -
        coordinates 0 (energyData c (0,q))‖ < ε := by
  let A := ttMomentumPhase c
  let K := ‖A‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 < ε / (2*K) := by positivity
  have hs : ∃ as : List Slice, (q.2 = 0 → as = []) ∧
      ‖(as.map (fun a => scalarL2 (cubicScalar c a))).sum - scalarL2 q.2‖ < ε / 2 := by
    by_cases hq : q.2 = 0
    · exact ⟨[], fun _ => rfl, by simp [hq, hε]⟩
    · obtain ⟨as, hA⟩ := mixedMomentum_approx c x.Q.cutoff.original (scalarL2 q.2)
        (show 0 < ε / 2 by positivity)
      exact ⟨as, fun he => (hq he).elim, hA⟩
  obtain ⟨as, has, hSA⟩ := hs
  let v := spatialTTTest q.1 - (as.map (cubicTensor c)).sum
  obtain ⟨fs, hT⟩ := scalarForce_spatialTT_approx c v.property hδ
  let bs : List Slice := fs.map (fun f => (0,f))
  have hbT : (((bs.map (cubicTensor c)).sum : spatialTT) : TensorL2) = (fs.map (scalarForce c)).sum := by
    change spatialTT.subtype ((bs.map (cubicTensor c)).sum) = _
    rw [map_list_sum, List.map_map, List.map_map]
    have h : ((spatialTT.subtype ∘ cubicTensor c) ∘ fun f : Test => (0,f)) = scalarForce c := by
      funext f
      exact scalarPosition_cubicTensor (x := x) f
    rw [h]
  have hbS : (bs.map (cubicScalar c)).sum = 0 := by
    simp only [bs, List.map_map, Function.comp_def, scalarPosition_cubicScalar]
    suffices h : ∀ l : List Test, (l.map (fun _ => (0 : Test))).sum = 0 from h fs
    intro l
    induction l with
    | nil => rfl
    | cons f l ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hnT : ‖(bs.map (cubicTensor c)).sum - v‖ < ε / (2*K) := by
    change ‖(((bs.map (cubicTensor c)).sum : spatialTT) : TensorL2) - (v : TensorL2)‖ < _
    simpa only [hbT] using hT
  have hTA : ‖A ((bs.map (cubicTensor c)).sum - v)‖ < ε/2 := calc
    _ ≤ ‖A‖ * ‖(bs.map (cubicTensor c)).sum - v‖ := A.le_opNorm _
    _ ≤ K * ‖(bs.map (cubicTensor c)).sum - v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < K * (ε / (2*K)) := mul_lt_mul_of_pos_left hnT hK
    _ = ε/2 := by field_simp
  have hSP : ‖scalarMomentumPhase c ((as.map (cubicScalar c)).sum - q.2)‖ < ε/2 := by
    have h := scalarMomentumPhase_le c ((as.map (cubicScalar c)).sum - q.2)
    exact h.trans_lt (by simpa only [map_sub, map_list_sum, List.map_map, Function.comp_def] using hSA)
  refine ⟨as ++ bs, fun h a ha => ?_, ?_⟩
  · rw [has h, List.nil_append] at ha
    obtain ⟨b,_, rfl⟩ := List.mem_map.mp ha
    rfl
  · rw [force_sum, momentumLabel_split, List.map_append, List.map_append, List.sum_append,
      List.sum_append, hbS, add_zero]
    have he : ttMomentumPhase c ((as.map (cubicTensor c)).sum + (bs.map (cubicTensor c)).sum) +
        scalarMomentumPhase c (as.map (cubicScalar c)).sum -
        (ttMomentumPhase c (spatialTTTest q.1) + scalarMomentumPhase c q.2) =
      A ((bs.map (cubicTensor c)).sum - v) +
        scalarMomentumPhase c ((as.map (cubicScalar c)).sum - q.2) := by
      simp only [A, v, map_add, map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)

private theorem approximate_annular_list {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (as : List Slice) {ε : ℝ} (hε : 0 < ε) :
    ∃ zs : List Label, (∀ z ∈ zs, Annular (amplitude c.hbar z)) ∧
      ((∀ a ∈ as, a.1 = 0) → ∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) ∧
      ‖(zs.map (initialClosingForce B)).sum - (as.map (fun a => initialClosingForce B (a,0))).sum‖ < ε := by
  induction as generalizing ε with
  | nil => exact ⟨[], by simp, by simp, by simpa using hε⟩
  | cons a as ih =>
    have hε2 : 0 < ε/2 := by positivity
    obtain ⟨bs, hb, hbs, _, hlim⟩ := configurationKick_annular_approx B a
    obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.mp hlim).eventually_lt_const hε2).exists
    change dist (initialClosingForce B (bs n,0)) (initialClosingForce B (a,0)) < ε/2 at hn
    rw [dist_eq_norm] at hn
    obtain ⟨zs, hz, hzs, hza⟩ := ih hε2
    refine ⟨(bs n,0)::zs, ?_, ?_, ?_⟩
    · intro z hz'
      rcases List.mem_cons.mp hz' with rfl | hh
      · exact hb n
      · exact hz z hh
    · intro h z hz'
      rcases List.mem_cons.mp hz' with rfl | hh
      · exact hbs (h a (by simp)) n
      · exact hzs (fun b bmem => h b (by simp [bmem])) z hh
    · simp only [List.map_cons, List.sum_cons]
      rw [show initialClosingForce B (bs n, 0) + (zs.map (initialClosingForce B)).sum -
          (initialClosingForce B (a, 0) + (as.map (fun a => initialClosingForce B (a, 0))).sum) =
          (initialClosingForce B (bs n, 0) - initialClosingForce B (a, 0)) +
          ((zs.map (initialClosingForce B)).sum -
            (as.map (fun a => initialClosingForce B (a,0))).sum) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)

/-- The exact physical momentum force can be approximated by a finite sum of
instantaneous forces of annular configuration labels. Tensor opens require
only scalar impulses. -/
theorem initialClosingForce_approx_momentum {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (p : Amp) (hp : Amplitude p) (hm : realMate p = -p)
    (η : ℝ) (hη : 0 < η) :
    ∃ zs : List Label, (∀ z ∈ zs, Annular (amplitude c.hbar z)) ∧
      (TensorOnly p → ∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) ∧
      ‖(zs.map (initialClosingForce B)).sum - coordinates 0 p‖ < η := by
  have hδ : 0 < η/4 := by positivity
  obtain ⟨q, hq, hpq⟩ := momentumLabels_approx c hp hm hδ
  obtain ⟨as, ha, hqa⟩ := forces_approx_momentumLabel B q hδ
  obtain ⟨zs, hz, hs, hza⟩ := approximate_annular_list B as hδ
  refine ⟨zs, hz, fun ht => hs (ha (hq ht)), ?_⟩
  let r := (zs.map (initialClosingForce B)).sum
  let s := (as.map (fun a => initialClosingForce B (a,0))).sum
  let b := coordinates 0 (energyData c (0,q))
  have h : r - coordinates 0 p = (r-s + (s-b)) + (b-coordinates 0 p) := by abel
  change ‖r - coordinates 0 p‖ < η
  rw [h]
  have h₁ := norm_add_le (r-s) (s-b)
  change ‖r-s‖ < η/4 at hza
  change ‖s-b‖ < η/4 at hqa
  change ‖b-coordinates 0 p‖ < η/4 at hpq
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The canonical second-order returns of forward annular closing histories
are dense in ordinary physical energy L² at every positive duration. A
tensor target can be reached with scalar impulses alone. -/
theorem returnWave_density {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {T : ℝ} (hT : 0 < T) {y : Amp} (hy : Amplitude y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ Canonical.ReturnWave B d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d) :=
  returnWave_density_of_momentumForces B (initialClosingForce_approx_momentum B) hT hy hε

end QG.Scalar.Fields
