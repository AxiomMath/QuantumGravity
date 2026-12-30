import QG.Geometry.Hamiltonian.QuadraticForce
import QG.Boson.AmpSpace
import QG.Canonical.CarrierLabels

/-! Parseval identifies the free energy of a label with its physical amplitude norm. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate LineDeriv SchwartzMap
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem fourierSlice_integrable (s t : Slice) (a : Component) :
    Integrable (fun k => conj (fourierSlice s k a) * fourierSlice t k a) volume := by
  simp_rw [fourierSlice_component]
  exact ((transformSchwartz (sliceComponent a s)).memLp 2 volume).star.integrable_mul
    ((transformSchwartz (sliceComponent a t)).memLp 2 volume)

private theorem fourierSlice_pair (s t : Slice) :
    pairAmp (fourierSlice s) (fourierSlice t) = (flat s t : ℂ) := by
  have hreal (a b : Test) : Integrable (fun x => a x * b x) volume :=
    (a.memLp 2 volume).integrable_mul (b.memLp 2 volume)
  unfold pairAmp
  rw [integral_finsetSum Finset.univ (fun a _ => fourierSlice_integrable s t a)]
  simp_rw [fourierSlice_component, transformSchwartz_parseval, ← Complex.ofReal_sum]
  congr 1
  unfold flat
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, sliceComponent,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  rw [integral_add (hreal s.2 t.2)]
  · simp_rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hreal (s.1.val i j) (t.1.val i j))),
      integral_finsetSum _ (fun j _ => hreal (s.1.val _ j) (t.1.val _ j)), add_comm]
  · exact integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hreal (s.1.val i j) (t.1.val i j)))

private theorem sliceD_spectrum (s : Slice) (i : Axis) (k : Space3) (a : Component) :
    fourierSlice (sliceD i s) k a = Complex.I * (k i : ℂ) * fourierSlice s k a := by
  rw [fourierSlice_component, fourierSlice_component]
  have h : sliceComponent a (sliceD i s) = ∂_{axis i} (sliceComponent a s) := by
    rcases a with ⟨j, l⟩ | ⟨⟩ <;> rfl
  rw [h, transformSchwartz_lineDeriv]

private theorem weightedSlice_amplitude (s : Slice) (w : Space3 → ℝ)
    (hm : ∀ a, MemLp (fun k => (w k : ℂ) * fourierSlice s k a) 2 volume) :
    Amplitude (weightedSlice w s) := by
  refine ⟨hm, Eventually.of_forall fun k => ?_⟩
  exact screen_smul (w k : ℂ) (fourierSlice_screen s k)

private theorem configuration_amplitude (s : Slice) : Amplitude (weightedSlice (fun k => ‖k‖) s) := by
  apply weightedSlice_amplitude
  intro a
  let f := transformSchwartz (sliceComponent a s)
  let w (k : Space3) : ℂ := ((‖k‖ ^ 2 : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by unfold w; fun_prop
  let g := SchwartzMap.smulLeftCLM ℂ w f
  refine ((f.memLp 2 volume).norm.add (g.memLp 2 volume).norm).mono' ?_ ?_
  · simp_rw [fourierSlice_component]
    exact Complex.continuous_ofReal.comp continuous_norm |>.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable
  · filter_upwards with k
    change ‖(‖k‖ : ℂ) * fourierSlice s k a‖ ≤ ‖f k‖ + ‖g k‖
    rw [fourierSlice_component, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
    rw [show g k = ((‖k‖ ^ 2 : ℝ) : ℂ) • f k from SchwartzMap.smulLeftCLM_apply_apply hw f k,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    change ‖k‖ * ‖f k‖ ≤ ‖f k‖ + ‖k‖ ^ 2 * ‖f k‖
    have hk : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg (‖k‖ - 1)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg (f k))

private theorem momentum_amplitude (s : Slice) : Amplitude (fourierSlice s) := by
  refine ⟨fun a => ?_, Eventually.of_forall (fourierSlice_screen s)⟩
  simp_rw [fourierSlice_component]
  exact (transformSchwartz (sliceComponent a s)).memLp 2 volume

private theorem configuration_pair (s : Slice) :
    pairAmp (weightedSlice (fun k => ‖k‖) s) (weightedSlice (fun k => ‖k‖) s) =
      (∑ i : Axis, (flat (sliceD i s) (sliceD i s) : ℂ)) := by
  simp_rw [← fourierSlice_pair]
  unfold pairAmp
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun a _ => fourierSlice_integrable (sliceD i s) (sliceD i s) a))]
  apply integral_congr_ae
  filter_upwards with k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [weightedSlice, sliceD_spectrum, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h (i : Axis) :
      -Complex.I * (k i : ℂ) * conj (fourierSlice s k a) *
        (Complex.I * (k i : ℂ) * fourierSlice s k a) =
        (k i : ℂ)^2 * (conj (fourierSlice s k a) * fourierSlice s k a) := by
    calc
      _ = -Complex.I^2 * ((k i : ℂ)^2 * (conj (fourierSlice s k a) * fourierSlice s k a)) := by ring
      _ = _ := by simp only [Complex.I_sq, neg_neg, one_mul]
  simp_rw [h, ← Finset.sum_mul]
  rw [show (∑ i : Axis, (k i : ℂ) ^ 2) = (‖k‖ : ℂ)^2 by
    exact_mod_cast (EuclideanSpace.real_norm_sq_eq k).symm]
  ring

private theorem configuration_mate (s : Slice) :
    realMate (weightedSlice (fun k => ‖k‖) s) = weightedSlice (fun k => ‖k‖) s := by
  funext k a
  have h := congrFun (congrFun (fourierSlice_mate s) k) a
  change conj (fourierSlice s (-k) a) = fourierSlice s k a at h
  simp only [realMate, weightedSlice, norm_neg, map_mul, Complex.conj_ofReal, h]

private theorem energyData_ae (c : Constants) (z : Label) :
    energyData c z =ᵐ[volume] (Real.sqrt 2 : ℂ)⁻¹ •
      (weightedSlice (fun k => ‖k‖) z.1 + Complex.I • fourierSlice z.2) := by
  have hae : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hae] with k hk
  funext a
  have hp : 0 < c.hbar * ‖k‖ := mul_pos c.quantum ((norm_pos_iff).mpr hk)
  have hr : (Real.sqrt (c.hbar * ‖k‖) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, smul_eq_mul, weightedSlice]
  rw [show 2 * c.hbar * ‖k‖ = 2 * (c.hbar * ‖k‖) from mul_assoc ..,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul]
  field_simp [hr, h2]

/-- The label quadratic energy is the squared norm of its physical energy amplitude. -/
theorem freeEnergy_eq_normAmp_sq (c : Constants) (z : Label) :
    freeEnergy z = normAmp (energyData c z) ^ 2 := by
  let q := weightedSlice (fun k => ‖k‖) z.1
  let p := fourierSlice z.2
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hq : Amplitude q := configuration_amplitude z.1
  have hp : Amplitude p := momentum_amplitude z.2
  have hqr : RealSection q := ⟨hq, EventuallyEq.of_eq (configuration_mate z.1)⟩
  have hpr : RealSection p := ⟨hp, EventuallyEq.of_eq (fourierSlice_mate z.2)⟩
  have hqp : (pairAmp q p).im = 0 := by
    exact (congrArg Complex.im (realSection_pair_real hqr hpr)).symm
  have hpq : (pairAmp p q).im = 0 := by
    exact (congrArg Complex.im (realSection_pair_real hpr hqr)).symm
  have hy : Amplitude (energyData c z) := by
    have h := Canonical.CarrierLabels.smoothLabels c z 0
    change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • energyData c z k) at h
    simpa only [pow_zero, one_smul] using h
  have hnorm : normAmp (energyData c z) ^ 2 = (pairAmp (energyData c z) (energyData c z)).re := by
    rw [pair_norm_sq hy, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hs : conj s * s = (1 / 2 : ℝ) := by
    rw [show s = ((Real.sqrt 2)⁻¹ : ℝ) from Complex.ofReal_inv _ |>.symm,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv_rev, ← _root_.sq, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hnorm, realFrame_pair_congr (energyData_ae c z) (energyData_ae c z)]
  change freeEnergy z = (pairAmp (s • (q + Complex.I • p)) (s • (q + Complex.I • p))).re
  rw [pair_smul_left, pair_smul_right, ← mul_assoc, hs,
    pair_add_left hq (amplitude_smul _ hp) (amplitude_add hq (amplitude_smul _ hp)),
    pair_add_right hq (amplitude_smul _ hp) hq, pair_smul_left,
    pair_add_right hq (amplitude_smul _ hp) hp, pair_smul_right, pair_smul_right,
    freeEnergy_flat, flat_lap]
  change _ = ((↑(1 / 2 : ℝ) : ℂ) * (pairAmp q q + Complex.I * pairAmp q p +
    conj Complex.I * (pairAmp p q + Complex.I * pairAmp p p))).re
  rw [show pairAmp q q = _ from configuration_pair z.1, show pairAmp p p = _ from fourierSlice_pair z.2 z.2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.re_sum, hqp, hpq]
  ring

end QG.Scalar.Geometry.Dirichlet
