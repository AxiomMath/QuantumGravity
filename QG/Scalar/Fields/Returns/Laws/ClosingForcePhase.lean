import QG.Scalar.Fields.Returns.Laws.ScalarForceCoefficient
import QG.Scalar.Fields.Returns.Laws.EnergyLabelSeparation
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Oscillator.Schrodinger

/-! Identification of the cubic configuration force on the full momentum phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem splitEnergyData (c : Constants) (q p : Slice) :
    energyData c (q, p) = energyData c (q, 0) + energyData c (0, p) := by
  rw [show ((q,p) : Label) = (q,0) + (0,p) by simp]
  funext k
  simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]

private theorem energyData_reverse (c : Constants) (z : Label) :
    realMate (energyData c z) = energyData c (reverseLabel z) := by
  funext k i
  simp only [energyData, toEnergy, weightedAmp, realMate, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, norm_neg]
  exact congrArg (fun v : Amp => (Real.sqrt (c.hbar * ‖k‖) : ℂ) * v k i)
    (amplitude_reverseLabel c.hbar z).symm

private theorem configuration_mate (c : Constants) (q : Slice) :
    realMate (energyData c (q, 0)) = energyData c (q, 0) := by
  rw [energyData_reverse]
  simp [reverseLabel]

private theorem momentum_mate (c : Constants) (q : Slice) :
    realMate (energyData c (0, q)) = -energyData c (0, q) := by
  rw [energyData_reverse, show reverseLabel ((0,q) : Label) = -(0,q) by simp [reverseLabel],
    ← neg_one_smul ℝ ((0,q) : Label), energyData_smul, neg_one_smul]

private theorem re_pair_mate (u v : Amp) :
    (pairAmp (realMate u) (realMate v)).re = (pairAmp u v).re := by
  rw [mate_pair, Complex.conj_re]

private theorem re_pair_neg (u v : Amp) :
    (pairAmp u (-v)).re = -(pairAmp u v).re := by
  rw [← neg_one_smul ℂ v, pair_smul_right]
  simp

private theorem re_pair_neg_left (u v : Amp) :
    (pairAmp (-u) v).re = -(pairAmp u v).re := by
  rw [← neg_one_smul ℂ u, pair_smul_left]
  simp

private theorem mate_vectorField (u : Amp) :
    realMate (vectorField u) = -vectorField (realMate u) := by
  funext k i
  simp [realMate, vectorField, mul_assoc]

private theorem real_pair_orthogonal {u v : Amp} (hu : realMate u =ᵐ[volume] -u)
    (hv : realMate v = v) : (pairAmp u v).re = 0 := by
  have h := re_pair_mate u v
  rw [hv, realFrame_pair_congr hu EventuallyEq.rfl, re_pair_neg_left] at h
  linarith

private theorem configuration_as_vectorField_phase (c : Constants) (q : Slice) :
    energyData c (q, 0) = vectorField (energyData c (0, q)) := by
  funext k i
  have hz : fourierSlice 0 k i = 0 := by
    rw [fourierSlice_component, map_zero, map_zero]
    rfl
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, Complex.real_smul,
    vectorField, hz, mul_zero, zero_add, add_zero, div_eq_mul_inv]
  linear_combination ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * ‖k‖ * fourierSlice q k i *
    (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ)⁻¹) * Complex.I_sq

private theorem cubicQ_configuration (c : Constants) (a : Slice) :
    cubicQ c (a, 0) = 0 := by
  have h1 : productTensor a.1 0 = 0 := by
    funext i j
    ext x
    simp [productTensor, TT]
  have h2 : productTensor 0 a.1 = 0 := by
    funext i j
    ext x
    simp [productTensor, TT]
  change c.kappa • spatialTT.starProjection
    (tensorL2 (productTensor a.1 0 + productTensor 0 a.1)) = 0
  rw [h1, h2, add_zero, map_zero, map_zero, smul_zero]

/-- A pure configuration kick has an instantaneous physical momentum force,
with the exact pairing of both the tensor and scalar components. -/
theorem initialClosingForce_configuration_momentum {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (a : Slice) :
    ∃ u : Amp, X 0 u ∧ realMate u =ᵐ[volume] -u ∧
      initialClosingForce B (a, 0) = coordinates 0 u ∧
      ∀ q : Slice, 2 * (pairAmp u (energyData c (0, q))).re =
        ⟪cubicP c (a, 0), tensorL2 q.1.val⟫_ℝ +
        ⟪scalarL2 (cubicPi c (a, 0)), scalarL2 q.2⟫_ℝ := by
  obtain ⟨g, hg, hforce, hpair⟩ := initialClosingForce_of_cubic B (a, 0)
  have hg0 := (lower_X (by decide : 0 ≤ 2) hg).1
  have hA : Amplitude g := X_zero_iff.mp hg0
  have hm : realMate g =ᵐ[volume] g := by
    have hs : ∀ z : Label, (pairAmp (realMate g - g) (energyData c z)).re = 0 := by
      rintro ⟨q,p⟩
      have hq := re_pair_mate g (energyData c (q, 0))
      rw [configuration_mate] at hq
      have hp := re_pair_mate g (energyData c (0, p))
      rw [momentum_mate, re_pair_neg] at hp
      have hp' := hpair (0, p)
      simp [cubicPair, cubicQ_configuration, TT] at hp'
      have hqA := X_zero_iff.mp (Canonical.CarrierLabels.smoothLabels c (q, 0) 0)
      have hpA := X_zero_iff.mp (Canonical.CarrierLabels.smoothLabels c (0, p) 0)
      rw [splitEnergyData, pair_add_right hqA hpA (amplitude_sub (mate_valid hA) hA)]
      simp only [sub_eq_add_neg]
      rw [pair_add_left (mate_valid hA) (amplitude_neg hA) hqA,
        pair_add_left (mate_valid hA) (amplitude_neg hA) hpA]
      simp only [Complex.add_re, re_pair_neg_left]
      linarith
    have hz := energyLabels_separate_X0 c (amplitude_sub (mate_valid hA) hA) hs
    filter_upwards [hz] with k hk
    exact sub_eq_zero.mp hk
  let u := (2 : ℝ)⁻¹ • vectorField g
  have hu := x_smul ((2 : ℝ)⁻¹) (vectorField_X0 hg)
  refine ⟨u, hu, ?_, ?_, fun q => ?_⟩
  · have hm' := hm.mono (fun k hk => show vectorField (realMate g) k = vectorField g k by
      funext i
      simp [vectorField, show realMate g k i = g k i from congrFun hk i])
    rw [show u = ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) • vectorField g by
      funext k i
      simp [u, Complex.real_smul]]
    rw [mate_smul_apply, Complex.conj_ofReal, mate_vectorField]
    filter_upwards [hm'] with k hk
    simp [hk]
  · rw [hforce, coordinates_smul _ (vectorField_X0 hg)]
  · have hp := hpair (q, 0)
    rw [configuration_as_vectorField_phase, vectorField_pair_skew, ← pair_conj,
      Complex.conj_re] at hp
    simp [cubicPair, TT] at hp
    rw [show u = ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) • vectorField g by
      funext k i
      simp [u, Complex.real_smul], pair_smul_left, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith

private theorem momentumCoordinate_pair (c : Constants) (p q : Slice) :
    2 * ⟪phaseEquiv.symm (coordinates 0 (energyData c (0, p))),
      phaseEquiv.symm (coordinates 0 (energyData c (0, q)))⟫_ℝ = flat p q := by
  let x := phaseEquiv.symm (coordinates 0 (energyData c (0, p)))
  let y := phaseEquiv.symm (coordinates 0 (energyData c (0, q)))
  have hn (v : Slice) : ‖phaseEquiv.symm (coordinates 0 (energyData c (0, v)))‖ ^ 2 =
      flat v v / 2 := by
    have hv := Canonical.CarrierLabels.smoothLabels c (0, v) 0
    rw [← real_inner_self_eq_norm_sq, hilbertCoordinateZero_inner hv hv, pair_norm_sq (X_zero_iff.mp hv),
      ← Complex.ofReal_pow, Complex.ofReal_re, ← freeEnergy_eq_normAmp_sq, freeEnergy_flat]
    have hz : flat (sliceLap 0) 0 = 0 := by simp [flat]
    change (flat v v - flat (sliceLap 0) 0) / 2 = _
    rw [hz, sub_zero]
  have hadd : phaseEquiv.symm (coordinates 0 (energyData c (0, p + q))) = x + y := by
    have he : energyData c (0, p + q) = energyData c (0, p) + energyData c (0, q) := by
      rw [show ((0,p+q) : Label) = (0,p) + (0,q) by simp]
      funext k
      simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]
    rw [he, coordinates_add (Canonical.CarrierLabels.smoothLabels c (0,p) 0)
      (Canonical.CarrierLabels.smoothLabels c (0,q) 0), map_add]
  have hcomm (u v : Slice) : flat u v = flat v u := by
    simp only [flat, mul_comm]
  have hs := hn (p+q)
  rw [hadd, norm_add_sq_real, QG.Oscillator.flat_add_right, hcomm (p+q) p, hcomm (p+q) q,
    QG.Oscillator.flat_add_right, QG.Oscillator.flat_add_right, hcomm q p] at hs
  have hx : ‖x‖ ^ 2 = flat p p / 2 := hn p
  have hy : ‖y‖ ^ 2 = flat q q / 2 := hn q
  change 2 * ⟪x, y⟫_ℝ = _
  linarith only [hs, hx, hy]

private theorem momentumFlat_components (p q : Slice) :
    flat p q = ⟪tensorL2 p.1.val, tensorL2 q.1.val⟫_ℝ +
      ⟪scalarL2 p.2, scalarL2 q.2⟫_ℝ := by
  rw [tensorL2_inner, L2.inner_def, flat]
  have hs : Integrable (fun x => p.2 x * q.2 x) :=
    (p.2.memLp 2 volume).integrable_mul (q.2.memLp 2 volume)
  have ht : Integrable (fun x => ∑ i, ∑ j, p.1.val i j x * q.1.val i j x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((p.1.val i j).memLp 2 volume).integrable_mul ((q.1.val i j).memLp 2 volume)
  rw [integral_add hs ht, add_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [(p.2.memLp 2 volume).coeFn_toLp, (q.2.memLp 2 volume).coeFn_toLp] with k hp hq
  change p.2 k * q.2 k = ⟪(p.2.memLp 2 volume).toLp p.2 k, (q.2.memLp 2 volume).toLp q.2 k⟫_ℝ
  rw [hp, hq, real_inner_comm]
  rfl

private theorem ttMomentumPhase_pair_label (c : Constants) (v : spatialTT) (q : Label) :
    2 * ⟪phaseEquiv.symm (ttMomentumPhase c v),
      phaseEquiv.symm (coordinates 0 (energyData c q))⟫_ℝ =
    ⟪(v : TensorL2), tensorL2 q.2.1.val⟫_ℝ := by
  refine DenseRange.induction_on spatialTTTest_dense v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rcases q with ⟨a,b⟩
  rw [ttMomentumPhase_test, splitEnergyData c a b,
    coordinates_add (Canonical.CarrierLabels.smoothLabels c (a, 0) 0)
      (Canonical.CarrierLabels.smoothLabels c (0, b) 0), map_add, inner_add_right,
    hilbertCoordinateZero_inner (Canonical.CarrierLabels.smoothLabels c (0,(p,0)) 0)
      (Canonical.CarrierLabels.smoothLabels c (a,0) 0),
    real_pair_orthogonal (EventuallyEq.of_eq (momentum_mate c (p,0))) (configuration_mate c a),
    zero_add, momentumCoordinate_pair, momentumFlat_components]
  simp [spatialTTTest]

private theorem ttMomentumPhase_mem (c : Constants) (v : spatialTT) :
    ttMomentumPhase c v ∈ freeSpace := by
  refine DenseRange.induction_on spatialTTTest_dense v
    (freeSpace_closed.preimage (ttMomentumPhase c).continuous) ?_
  intro q
  rw [ttMomentumPhase_test]
  exact coordinates_mem_freeSpace_of_order (Canonical.CarrierLabels.smoothLabels c (0,(q,0)) 0)

private theorem physical_phase_eq_of_label_pair {c : Constants} {u v : Phase}
    (hu : u ∈ freeSpace) (hv : v ∈ freeSpace)
    (h : ∀ z : Label, ⟪phaseEquiv.symm u, phaseEquiv.symm (coordinates 0 (energyData c z))⟫_ℝ =
      ⟪phaseEquiv.symm v, phaseEquiv.symm (coordinates 0 (energyData c z))⟫_ℝ) : u = v := by
  obtain ⟨w, hw, hwc⟩ := freeSpace_realize_order 0 (freeSpace.sub_mem hu hv)
  have hs (z : Label) : (pairAmp w (energyData c z)).re = 0 := by
    rw [← hilbertCoordinateZero_inner hw (Canonical.CarrierLabels.smoothLabels c z 0), hwc,
      map_sub, inner_sub_left, h z, sub_self]
  have h0 := energyLabels_separate_X0 c (X_zero_iff.mp hw) hs
  exact sub_eq_zero.mp (hwc.symm.trans ((Canonical.SmallBranch.coordinates_congr hw (x_zero _) h0).trans (coordinates_zero _)))

/-- The order-zero phase of a configuration kick is the actual pair of its
TT and scalar momenta. The realization has no configuration component. -/
theorem initialClosingForce_configuration_phase {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (a : Slice) :
    initialClosingForce B (a,0) =
      ttMomentumPhase c ⟨cubicP c (a,0), (cubic_tt c (a,0)).2⟩ +
        coordinates 0 (energyData c (0,(0,cubicPi c (a,0)))) := by
  obtain ⟨u, hu, hmate, hforce, hp⟩ := initialClosingForce_configuration_momentum B a
  rw [hforce]
  refine physical_phase_eq_of_label_pair (c := c) (coordinates_mem_freeSpace_of_order hu)
    (freeSpace.add_mem (ttMomentumPhase_mem c _)
      (coordinates_mem_freeSpace_of_order (Canonical.CarrierLabels.smoothLabels c _ 0))) ?_
  rintro ⟨q,p⟩
  have hq := Canonical.CarrierLabels.smoothLabels c (q,0) 0
  have hmp := Canonical.CarrierLabels.smoothLabels c (0,p) 0
  have hs := Canonical.CarrierLabels.smoothLabels c (0,(0,cubicPi c (a,0))) 0
  have hT := ttMomentumPhase_pair_label c ⟨cubicP c (a,0), (cubic_tt c (a,0)).2⟩ (q,p)
  have hS := momentumCoordinate_pair c (0,cubicPi c (a,0)) p
  rw [momentumFlat_components] at hS
  simp only [ZeroMemClass.coe_zero, map_zero, inner_zero_left, zero_add] at hS
  rw [map_add, inner_add_left]
  rw [splitEnergyData c q p, coordinates_add hq hmp, map_add] at hT ⊢
  simp only [inner_add_right] at hT ⊢
  simp only [hilbertCoordinateZero_inner hu hq, hilbertCoordinateZero_inner hu hmp,
    hilbertCoordinateZero_inner hs hq,
    real_pair_orthogonal hmate (configuration_mate c q),
    real_pair_orthogonal (EventuallyEq.of_eq (momentum_mate c (0,cubicPi c (a,0)))) (configuration_mate c q),
    zero_add]
  change 2 * (_ + _) = ⟪cubicP c (a,0), tensorL2 p.1.val⟫_ℝ at hT
  linarith only [hT, hS, hp p]

end QG.Scalar.Fields
