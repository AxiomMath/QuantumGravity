import QG.Scalar.Fields.Returns.Laws.ClosingForcePhase
import QG.Scalar.Geometry.Dirichlet.Fourier

/-! Density of real momentum labels in the completed canonical momentum phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def energyHilbertLabel (c : Constants) : Label →ₗ[ℝ] hilbertFreeSpace where
  toFun z := ⟨phaseEquiv.symm (coordinates 0 (energyData c z)), by
    change phaseEquiv (phaseEquiv.symm (coordinates 0 (energyData c z))) ∈ freeSpace
    exact (phaseEquiv.apply_symm_apply _).symm ▸ coordinates_mem_freeSpace_of_order
      (Canonical.CarrierLabels.smoothLabels c z 0)⟩
  map_add' z w := by
    apply Subtype.ext
    change phaseEquiv.symm (coordinates 0 (energyData c (z+w))) = _
    have he : energyData c (z + w) = energyData c z + energyData c w := by
      funext k
      simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]
    rw [he, coordinates_add (Canonical.CarrierLabels.smoothLabels c z 0)
      (Canonical.CarrierLabels.smoothLabels c w 0), map_add]
    rfl
  map_smul' a z := by
    apply Subtype.ext
    change phaseEquiv.symm (coordinates 0 (energyData c (a • z))) = _
    rw [energyData_smul, coordinates_smul a (Canonical.CarrierLabels.smoothLabels c z 0), map_smul]
    rfl

private theorem energyHilbertLabel_dense (c : Constants) : DenseRange (energyHilbertLabel c) := by
  change Dense (((energyHilbertLabel c).range : Submodule ℝ hilbertFreeSpace) : Set hilbertFreeSpace)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro p hp
  apply Subtype.ext
  have hf : phaseEquiv p.val ∈ freeSpace := p.property
  obtain ⟨y, hy, he⟩ := freeSpace_realize_order 0 hf
  have h (z : Label) : (pairAmp y (energyData c z)).re = 0 := by
    have hz := (Submodule.mem_orthogonal _ _).mp hp (energyHilbertLabel c z) ⟨z, rfl⟩
    change ⟪phaseEquiv.symm (coordinates 0 (energyData c z)), p.val⟫_ℝ = 0 at hz
    rw [← hilbertCoordinateZero_inner hy (Canonical.CarrierLabels.smoothLabels c z 0),
      he, phaseEquiv.symm_apply_apply, real_inner_comm]
    exact hz
  have hy0 := energyLabels_separate_X0 c (X_zero_iff.mp hy) h
  have hc := (Canonical.SmallBranch.coordinates_congr hy (x_zero _) hy0).trans (coordinates_zero _)
  change p.val = 0
  rw [← phaseEquiv.symm_apply_apply p.val, ← he, hc, map_zero]

private def momentumPart : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => (1/2 : ℝ) • fourierSlot (-1) i

private theorem momentumPart_coordinates {u : Amp} (hu : X 0 u) :
    momentumPart (coordinates 0 u) =
      coordinates 0 ((1/2 : ℝ) • (u - realMate u)) := by
  have hm := X_zero_iff.mpr (mate_valid (X_zero_iff.mp hu))
  have hg := x_smul (1/2 : ℝ) (x_sub hu hm)
  funext i
  apply Lp.ext
  have hleft : ⇑(momentumPart (coordinates 0 u) i) =ᵐ[volume]
      fun k => (1/2 : ℝ) • (u k i - realMate u k i) := by
    change ⇑((1/2 : ℝ) • fourierSlot (-1) i (coordinates 0 u)) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (fourierSlot (-1) i (coordinates 0 u)),
      fourierSlot_ae hu (-1) i] with k hs hk
    rw [hs]
    change (1/2 : ℝ) • fourierSlot (-1) i (coordinates 0 u) k = _
    rw [hk]
    simp [sub_eq_add_neg]
  rw [coordinates, dite_eq_left (hg.1 i)]
  filter_upwards [hleft, (hg.1 i).coeFn_toLp] with k hk hl
  rw [hk]
  exact (show xWeight 0 ((1/2 : ℝ) • (u - realMate u)) k i =
    (1/2 : ℝ) • (u k i - realMate u k i) by simp [xWeight, weightedAmp]).symm.trans hl.symm

private def tensorPart : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => if i = sc then 0 else ContinuousLinearMap.proj i

private def tensorAmp (u : Amp) : Amp := fun k i => if i = sc then 0 else u k i

private theorem tensorAmp_valid {u : Amp} (hu : Amplitude u) : Amplitude (tensorAmp u) := by
  refine ⟨fun i => ?_, hu.2.mono fun k hk => ?_⟩
  · by_cases hi : i = sc
    · simp [tensorAmp, hi]
    · simpa [tensorAmp, hi] using hu.1 i
  · unfold Screen at hk ⊢
    simpa [tensorAmp, tt, sc] using hk

private theorem tensorPart_coordinates {u : Amp} (hu : X 0 u) :
    tensorPart (coordinates 0 u) = coordinates 0 (tensorAmp u) := by
  have hh := X_zero_iff.mpr (tensorAmp_valid (X_zero_iff.mp hu))
  funext i
  change (if i = sc then 0 else ContinuousLinearMap.proj i : Phase →L[ℝ] FourierLp)
    (coordinates 0 u) = _
  by_cases hi : i = sc
  · rw [ite_eq_left hi, zero_apply, coordinates, dite_eq_left (hh.1 i)]
    symm
    apply Lp.ext
    filter_upwards [(hh.1 i).coeFn_toLp, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with k hk hzero
    rw [hk, hzero]
    simp [xWeight, weightedAmp, tensorAmp, hi]
  · rw [ite_eq_right hi, ContinuousLinearMap.proj_apply, coordinates, dite_eq_left (hu.1 i),
      coordinates, dite_eq_left (hh.1 i)]
    apply Lp.ext
    filter_upwards [(hu.1 i).coeFn_toLp, (hh.1 i).coeFn_toLp] with k hk hl
    rw [hk, hl]
    simp [xWeight, weightedAmp, tensorAmp, hi]

private theorem energyData_total_add (c : Constants) (z w : Label) :
    energyData c (z+w) = energyData c z + energyData c w := by
  funext k
  simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]

private theorem energyData_total_reverse (c : Constants) (z : Label) :
    realMate (energyData c z) = energyData c (reverseLabel z) := by
  funext k i
  simp only [energyData, toEnergy, weightedAmp, realMate, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, norm_neg]
  exact congrArg (fun v : Amp => (Real.sqrt (c.hbar * ‖k‖) : ℂ) * v k i)
    (amplitude_reverseLabel c.hbar z).symm

private theorem momentumPart_label (c : Constants) (z : Label) :
    momentumPart (coordinates 0 (energyData c z)) =
      coordinates 0 (energyData c (0,z.2)) := by
  rw [momentumPart_coordinates (Canonical.CarrierLabels.smoothLabels c z 0),
    energyData_total_reverse, sub_eq_add_neg, ← neg_one_smul ℝ (energyData c (reverseLabel z)),
    ← energyData_smul c (-1), ← energyData_total_add, ← energyData_smul]
  congr 2
  rcases z with ⟨q,p⟩
  change ((1/2 : ℝ) • ((q,p) + (-1 : ℝ) • (q,-p)) : Label) = (0,p)
  apply Prod.ext
  · change (1/2 : ℝ) • (q + (-1 : ℝ) • q) = 0
    module
  · change (1/2 : ℝ) • (p + (-1 : ℝ) • -p) = p
    module

private theorem tensorPart_momentum_label (c : Constants) (q : Slice) :
    tensorPart (coordinates 0 (energyData c (0,q))) =
      coordinates 0 (energyData c (0,(q.1,0))) := by
  rw [tensorPart_coordinates (Canonical.CarrierLabels.smoothLabels c (0,q) 0)]
  congr 1
  funext k i
  have hzero : transform 0 k = 0 := by simp [transform]
  rcases i with ⟨i,j⟩ | ⟨⟩ <;>
    simp [tensorAmp, sc, energyData, toEnergy, weightedAmp, amplitude, fourierSlice, hzero]

/-- Finite-energy real momenta are approximated by real momentum labels.
A tensor momentum can be approximated using tensor momentum labels only. -/
theorem momentumLabels_approx (c : Constants) {u : Amp} (hu : Amplitude u)
    (hm : realMate u = -u) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Slice, (TensorOnly u → q.2 = 0) ∧
      ‖coordinates 0 (energyData c (0,q)) - coordinates 0 u‖ < ε := by
  have hu0 := X_zero_iff.mpr hu
  have hP : momentumPart (coordinates 0 u) = coordinates 0 u := by
    rw [momentumPart_coordinates hu0, hm]
    congr 1
    module
  let p : hilbertFreeSpace := ⟨phaseEquiv.symm (coordinates 0 u), by
    change phaseEquiv (phaseEquiv.symm _) ∈ freeSpace
    rw [phaseEquiv.apply_symm_apply]
    exact coordinates_mem_freeSpace_of_order hu0⟩
  let T := if TensorOnly u then tensorPart ∘L momentumPart else momentumPart
  have hTu : T (coordinates 0 u) = coordinates 0 u := by
    by_cases ht : TensorOnly u
    · simp only [T, ite_eq_left ht, ContinuousLinearMap.comp_apply, hP, tensorPart_coordinates hu0]
      apply Canonical.SmallBranch.coordinates_congr
        (X_zero_iff.mpr (tensorAmp_valid hu)) hu0
      filter_upwards [ht] with k hk
      funext i
      by_cases hi : i = sc
      · simpa [tensorAmp, hi] using hk.symm
      · simp [tensorAmp, hi]
    · simpa [T, ht] using hP
  have he := energyHilbertLabel_dense c p
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp he
  choose z hz using hv
  have hcomp : Continuous (fun v : hilbertFreeSpace => T (phaseEquiv v.val)) :=
    T.continuous.comp (phaseEquiv.continuous.comp continuous_subtype_val)
  have hl := hcomp.continuousAt.tendsto.comp hlim
  have hp : T (phaseEquiv p.val) = coordinates 0 u := by
    dsimp only [p]
    rw [phaseEquiv.apply_symm_apply, hTu]
  rw [hp] at hl
  obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.mp hl).eventually_lt_const hε).exists
  change dist (T (phaseEquiv (v n).val)) (coordinates 0 u) < ε at hn
  rw [← hz n] at hn
  have hlabel : phaseEquiv (energyHilbertLabel c (z n)).val = coordinates 0 (energyData c (z n)) :=
    phaseEquiv.apply_symm_apply _
  rw [hlabel, dist_eq_norm] at hn
  by_cases ht : TensorOnly u
  · refine ⟨((z n).2.1,0), fun _ => rfl, ?_⟩
    simpa only [T, ite_eq_left ht, ContinuousLinearMap.comp_apply, momentumPart_label,
      tensorPart_momentum_label] using hn
  · exact ⟨(z n).2, fun h => (ht h).elim, by
      simpa only [T, ite_eq_right ht, momentumPart_label] using hn⟩

end QG.Scalar.Fields
