import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDifferentialTT
import QG.Boson.Labels
import QG.Boson.Annulus
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Real Cauchy data for the original scalar and TT filling quadratures. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels
open scoped ComplexConjugate ContDiff SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingCauchyInverse

open PressureFillingDifferentialTT
open PressureFillingWeylPhaseVolume
open QG.Scalar.Laboratory (pairSupport)
open private sliceLabel commutingShift_sliceLabel amplitude_sliceLabel readWeight
  from QG.Boson.Annulus

private theorem weightedProfile {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a)
    (hz : ∀ k, ‖k‖ < a → f k = 0) (hm : ∀ k, conj (f (-k)) = f k)
    (b w : ℝ) :
    ∃ q : Test, ∀ k, transformSchwartz q k = (b * ‖k‖ ^ w : ℝ) * f k := by
  let g (k : Space3) : ℂ := (b * ‖k‖ ^ w : ℝ) * f k
  have hcg : HasCompactSupport g := hc.mul_left
  have hsg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hb : {p : Space3 | ‖p‖ < a} ∈ 𝓝 k :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [hk] using ha)
      filter_upwards [hb] with p hp
      simp [g, hz p hp]
    · have hW : ContDiffAt ℝ ∞ (fun p : Space3 => ‖p‖ ^ w) k :=
        (contDiffAt_norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k
        (contDiffAt_const.mul hW)).mul hf.contDiffAt
  let G := hcg.toSchwartzMap hsg
  obtain ⟨q, hq⟩ := transformSchwartz_preimage G (fun k => by
    change conj (g (-k)) = g k
    simp [g, hm])
  exact ⟨q, fun k => DFunLike.congr_fun hq k⟩

/-- A real tensor slot is reconstructed locally from inverse fourth-order
potentials. The scalar slot uses the same test normalization. -/
def sliceOfPotentials (q : Test) (P : TensorTest) : Slice := (reconstruct P, q)

/-- Putting a common support restriction on the potentials suffices for the
literal scalar-plus-TT test to lie in that same closed region. -/
theorem sliceOfPotentials_support {O : Set Space3} (hO : IsClosed O)
    {q : Test} {P : TensorTest} (hq : tsupport (q : Space3 → ℝ) ⊆ O)
    (hP : ∀ i j, tsupport (P i j : Space3 → ℝ) ⊆ O) :
    SliceSupport (sliceOfPotentials q P) O :=
  ⟨hq, fun i j => reconstruct_support hO hP i j⟩

private theorem tensorSum_eq_screen {k : Space3} (hk : k ≠ 0)
    {f : Fibre} (hf : Screen k f) (i j : Axis) :
    (∑ a : Axis, ∑ b : Axis, scalarTTProjection k (.inl (i, j)) (.inl (a, b)) *
      f (.inl (a, b))) = f (.inl (i,j)) := by
  have h := congrFun (scalarTTProjection_fixes_screen hk hf) (.inl (i,j))
  change (∑ a : Component, scalarTTProjection k (.inl (i,j)) a * f a) = _ at h
  simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, scalarTTProjection,
    QG.Boson.TensorTests.screenCoordinate] using h

/-- Inverse radial multiplication on a smooth, screened, real-mate invariant
profile with a positive frequency margin. The tensor potentials carry the
additional inverse fourth power before differential reconstruction. -/
theorem exists_inverse_slice (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i)) {a : ℝ} (ha : 0 < a)
    (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hm : realMate f = f) (hs : ∀ k, k ≠ 0 → Screen k (f k))
    (b w : ℝ) :
    ∃ q : Test, ∃ P : TensorTest,
      (∀ k, transformSchwartz q k = (b * ‖k‖ ^ w : ℝ) * f k sc) ∧
      (∀ i j k, transformSchwartz (P i j) k =
        (b * ‖k‖ ^ (w - 4) : ℝ) * f k (.inl (i,j))) ∧
      (∀ k, k ≠ 0 → ∀ i, fourierSlice (sliceOfPotentials q P) k i =
        (b * ‖k‖ ^ w : ℝ) * f k i) := by
  have hPre (i : Component) (r : ℝ) := weightedProfile (hf i) (hc i) ha
    (fun k hk => congrFun (hz k hk) i) (fun k => congrFun (congrFun hm k) i) b r
  obtain ⟨q, hq⟩ := hPre sc w
  choose P hP using fun i j : Axis => hPre (.inl (i,j)) (w - 4)
  refine ⟨q, P, hq, hP, ?_⟩
  intro k hk i
  rw [fourierSlice_component]
  rcases i with ⟨i,j⟩ | ⟨⟩
  · change transformSchwartz ((reconstruct P).val i j) k = _
    have hp (a b' : Axis) : transformSchwartz (P a b') k =
        (‖k‖ ^ (w - 4) : ℝ) * ((b : ℂ) * f k (.inl (a,b'))) := by
      rw [hP, Complex.ofReal_mul]
      ring
    rw [reconstruct_weightedFourier P hk w _ hp]
    have ht := tensorSum_eq_screen hk (hs k hk) i j
    change (_ * ∑ a, ∑ b', _ * ((b : ℂ) * f k (.inl (a,b')))) = _
    simp_rw [show ∀ z t : ℂ, z * ((b : ℂ) * t) = b * (z * t) from fun _ _ => by ring,
      ← Finset.mul_sum, ht, Complex.ofReal_mul]
    ring
  · exact hq k

private def cauchyPart (momentum : Bool) (f : Amp) : Amp :=
  fun k i => if momentum then -(Complex.I / 2) * (f k i - realMate f k i)
    else (f k i + realMate f k i) / 2

private theorem part_mate (momentum : Bool) (f : Amp) :
    realMate (cauchyPart momentum f) = cauchyPart momentum f := by
  funext k i
  cases momentum <;>
    simp only [cauchyPart, realMate, Bool.false_eq_true, ite_false, ite_true, neg_neg, map_div₀,
      map_ofNat, map_neg, map_mul, map_add, map_sub, Complex.conj_I, Complex.conj_conj] <;> ring

private theorem part_screen (momentum : Bool) {f : Amp}
    (hs : ∀ k, k ≠ 0 → Screen k (f k)) {k : Space3} (hk : k ≠ 0) :
    Screen k (cauchyPart momentum f k) := by
  have hNeg : Screen k (f (-k)) := by
    obtain ⟨hSymm, hTrace, hTrans⟩ := hs (-k) (neg_ne_zero.mpr hk)
    exact ⟨hSymm, hTrace, fun j => by
      simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
        neg_eq_zero] using hTrans j⟩
  have hMate : Screen k (realMate f k) := by
    refine ⟨fun i j => congrArg conj (hNeg.1 i j), ?_, fun j => ?_⟩
    · simpa only [realMate, map_sum, map_zero] using congrArg conj hNeg.2.1
    · simpa only [realMate, map_sum, map_mul, Complex.conj_ofReal, map_zero] using
        congrArg conj (hNeg.2.2 j)
  cases momentum
  · have hEq : cauchyPart false f k = (2 : ℂ)⁻¹ • (f k + realMate f k) := by
      funext i
      simp [cauchyPart, div_eq_mul_inv, mul_comm]
    rw [hEq]
    exact screen_smul _ (screen_add (hs k hk) hMate)
  · have hEq : cauchyPart true f k = (-(Complex.I / 2)) • (f k + (-1 : ℂ) • realMate f k) := by
      funext i
      simp [cauchyPart, sub_eq_add_neg]
    rw [hEq]
    exact screen_smul _ (screen_add (hs k hk) (screen_smul _ hMate))

private theorem parts_inverse (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hs : ∀ k, k ≠ 0 → Screen k (f k)) (momentum : Bool) (b w : ℝ) :
    ∃ q : Test, ∃ P : TensorTest,
      (∀ k, transformSchwartz q k = (b * ‖k‖ ^ w : ℝ) * cauchyPart momentum f k sc) ∧
      (∀ i j k, transformSchwartz (P i j) k =
        (b * ‖k‖ ^ (w - 4) : ℝ) * cauchyPart momentum f k (.inl (i,j))) ∧
      (∀ k, k ≠ 0 → ∀ i, fourierSlice (sliceOfPotentials q P) k i =
        (b * ‖k‖ ^ w : ℝ) * cauchyPart momentum f k i) := by
  have hm (i : Component) : ContDiff ℝ ∞ (fun k => realMate f k i) :=
    Complex.conjCLE.contDiff.comp ((hf i).comp contDiff_id.neg)
  have hmc (i : Component) : HasCompactSupport (fun k => realMate f k i) := by
    have h := (hc i).comp_homeomorph (Homeomorph.neg Space3)
    exact h.of_isClosed_subset (isClosed_tsupport _) (closure_mono (fun k hk => by
      exact fun h0 => hk (show conj (f (-k) i) = 0 by
        change f (-k) i = 0 at h0
        rw [h0, map_zero])))
  apply exists_inverse_slice (cauchyPart momentum f) _ _ ha _ (part_mate momentum f)
    (fun _ hk => part_screen momentum hs hk) b w
  · intro i
    cases momentum
    · exact ((hf i).add (hm i)).div_const _
    · exact contDiff_const.mul ((hf i).sub (hm i))
  · intro i
    cases momentum
    · have he : (fun k => cauchyPart false f k i) =
          ((fun k => f k i) + fun k => realMate f k i) * (fun _ => (2 : ℂ)⁻¹) := by
        funext k
        simp [cauchyPart, div_eq_mul_inv]
      rw [he]
      exact ((hc i).add (hmc i)).mul_right
    · exact ((hc i).sub (hmc i)).mul_left
  · intro k hk
    have hn := hz (-k) (by simpa only [norm_neg] using hk)
    funext i
    simp [cauchyPart, realMate, hz k hk, hn]

/-- Both physical Cauchy weights are inverted on the same smooth screened
mode. The corresponding datum for the other quadrature is obtained by
applying this statement to the same mode times the imaginary unit. -/
theorem exists_cauchy_label {h : ℝ} (hh : 0 < h) (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hs : ∀ k, k ≠ 0 → Screen k (f k)) :
    ∃ q p : Test, ∃ Q P : TensorTest,
      amplitude h (sliceOfPotentials q Q, sliceOfPotentials p P) = f := by
  let b := Real.sqrt (2 * h)
  obtain ⟨q, Q, _, _, hq⟩ := parts_inverse f hf hc ha hz hs false b (-1 / 2)
  obtain ⟨p, P, _, _, hp⟩ := parts_inverse f hf hc ha hz hs true b (1 / 2)
  refine ⟨q, p, Q, P, ?_⟩
  funext k i
  by_cases hk : k = 0
  · subst k
    simp [amplitude, hz 0 (by simpa using ha)]
  have hK := norm_pos_iff.2 hk
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hW : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hK).ne'
  rw [amplitude_eq_weighted hh]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, weightedSlice,
    hq k hk, hp k hk, fieldScale, ← show b = Real.sqrt (2 * h) from rfl, momentumWeight, positionWeight,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le, ← Real.sqrt_eq_rpow, Complex.ofReal_mul,
    Complex.ofReal_inv, cauchyPart, ite_false, ite_true, Bool.false_eq_true]
  rw [show (Real.sqrt (2 * h) : ℂ) = b from rfl]
  field_simp [hb, hW]
  linear_combination (realMate f k i - f k i) * Complex.I_sq

/-- The same screened mode and its imaginary multiple both have real
Cauchy preimages with scalar and differential TT potentials. -/
theorem exists_cauchy_pair {h : ℝ} (hh : 0 < h) (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hs : ∀ k, k ≠ 0 → Screen k (f k)) :
    ∃ q₀ p₀ q₁ p₁ : Test, ∃ Q₀ P₀ Q₁ P₁ : TensorTest,
      amplitude h (sliceOfPotentials q₀ Q₀, sliceOfPotentials p₀ P₀) = f ∧
      amplitude h (sliceOfPotentials q₁ Q₁, sliceOfPotentials p₁ P₁) = Complex.I • f := by
  obtain ⟨q₀, p₀, Q₀, P₀, h₀⟩ := exists_cauchy_label hh f hf hc ha hz hs
  obtain ⟨q₁, p₁, Q₁, P₁, h₁⟩ := exists_cauchy_label hh (Complex.I • f)
    (fun i => contDiff_const.mul (hf i))
    (fun i => (hc i).mul_left (f := fun _ => Complex.I)) ha
    (fun k hk => by change Complex.I • f k = 0; rw [hz k hk, smul_zero])
    (fun k hk => screen_smul _ (hs k hk))
  exact ⟨q₀, p₀, q₁, p₁, Q₀, P₀, Q₁, P₁, h₀, h₁⟩

/-- Truncation acts on the scalar test and each tensor potential before
the local fourth-order reconstruction. -/
def cutSlice (χ q : Test) (P : TensorTest) : Slice :=
  sliceOfPotentials (SchwartzMap.smulLeftCLM ℝ (⇑χ) q)
    (fun i j => SchwartzMap.smulLeftCLM ℝ (⇑χ) (P i j))

/-- Each cut slice has the support of the same real cutoff, including the
reconstructed transverse-traceless components. -/
theorem cutSlice_support (χ q : Test) (P : TensorTest) :
    SliceSupport (cutSlice χ q P) (tsupport (χ : Space3 → ℝ)) := by
  have hCut (v : Test) :
      tsupport (⇑(SchwartzMap.smulLeftCLM ℝ (⇑χ) v)) ⊆ tsupport (χ : Space3 → ℝ) := by
    apply closure_mono
    intro k hk
    exact fun hv => hk (by rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, hv, zero_smul])
  exact sliceOfPotentials_support (isClosed_tsupport _) (hCut q) (fun i j => hCut (P i j))

set_option maxHeartbeats 800000 in
/-- The compact amplitude error is exactly the ordinary amplitude of the
two omitted potential tails under the same scalar and TT reconstruction. -/
theorem cut_amplitude_error (h : ℝ) (χ q p : Test) (Q P : TensorTest) :
    amplitude h (sliceOfPotentials q Q, sliceOfPotentials p P) -
      amplitude h (cutSlice χ q Q, cutSlice χ p P) =
    amplitude h
      (sliceOfPotentials (q - SchwartzMap.smulLeftCLM ℝ (⇑χ) q)
        (fun i j => Q i j - SchwartzMap.smulLeftCLM ℝ (⇑χ) (Q i j)),
       sliceOfPotentials (p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p)
        (fun i j => P i j - SchwartzMap.smulLeftCLM ℝ (⇑χ) (P i j))) := by
  have hBlock (a b : Axis) (v w : Test) :
      transverseBlock a b (v - w) = transverseBlock a b v - transverseBlock a b w := by
    apply Subtype.ext
    funext i j
    simp only [transverseBlock_apply, transverseTest, map_sub, Submodule.coe_sub,
      Pi.sub_apply, smul_sub, smul_add]
    abel
  have hRec (Q P : TensorTest) :
      reconstruct Q - reconstruct P = reconstruct (fun i j => Q i j - P i j) := by
    simp only [reconstruct, hBlock, Finset.sum_sub_distrib]
  have hSub (q : Test) (Q : TensorTest) :
      sliceOfPotentials q Q - cutSlice χ q Q =
        sliceOfPotentials (q - SchwartzMap.smulLeftCLM ℝ (⇑χ) q)
          (fun i j => Q i j - SchwartzMap.smulLeftCLM ℝ (⇑χ) (Q i j)) := by
    unfold cutSlice sliceOfPotentials
    rw [Prod.mk_sub_mk]
    exact congrArg (fun t : TT => (t, q - SchwartzMap.smulLeftCLM ℝ (⇑χ) q))
      (hRec Q (fun i j => SchwartzMap.smulLeftCLM ℝ (⇑χ) (Q i j)))
  have hAmp (z w : Label) : amplitude h (z - w) = amplitude h z - amplitude h w := by
    rw [sub_eq_add_neg, amplitude_add_label, ← neg_one_smul ℝ w, amplitude_smul_label,
      neg_one_smul, sub_eq_add_neg]
  rw [← hAmp, Prod.mk_sub_mk, hSub q Q, hSub p P]

/-- A real screened annular direction for a Wick factor has a literal
zero-shift Cauchy label. The tensor position and scalar momentum
entries use the same physical convention as the field shear. -/
theorem exists_commuting_cauchy_label {h : ℝ} (hh : 0 < h) (f : Amp)
    (hf : ∀ i, ContDiff ℝ ∞ (fun k => f k i))
    (hc : ∀ i, HasCompactSupport (fun k => f k i))
    {a : ℝ} (ha : 0 < a) (hz : ∀ k, ‖k‖ < a → f k = 0)
    (hm : realMate f = f) (hs : ∀ k, k ≠ 0 → Screen k (f k)) :
    ∃ q : Test, ∃ P : TensorTest,
      commutingShift (sliceLabel (sliceOfPotentials q P)) = 0 ∧
      amplitude h (sliceLabel (sliceOfPotentials q P)) = undoScalar f := by
  let b := Real.sqrt (2 * h)
  obtain ⟨q, Q, hq, _, _⟩ := exists_inverse_slice f hf hc ha hz hm hs (-b) (1 / 2)
  obtain ⟨p, P, _, _, hP⟩ := exists_inverse_slice f hf hc ha hz hm hs b (-1 / 2)
  refine ⟨q, P, commutingShift_sliceLabel _, ?_⟩
  funext k i
  by_cases hk : k = 0
  · subst k
    have hZero : f 0 = 0 := hz 0 (by simpa using ha)
    cases i <;> simp [amplitude_sliceLabel, readWeight, undoScalar, hZero]
  have hK := norm_pos_iff.2 hk
  have hS : Real.sqrt (2 * h * ‖k‖) = b * Real.sqrt ‖k‖ :=
    Real.sqrt_mul (by positivity) _
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hW : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hK).ne'
  rw [amplitude_sliceLabel]
  rcases i with ⟨i,j⟩ | u
  · have ht := hP k hk (.inl (i,j))
    change fourierSlice (sliceOfPotentials q P) k (.inl (i,j)) = _ at ht
    rw [ht]
    simp only [undoScalar, show (Sum.inl (i,j) : Component) ≠ sc by simp [sc], ite_false, readWeight,
      hS, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le,
      ← Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_inv]
    have hSq : (‖k‖ : ℂ) = (Real.sqrt ‖k‖ : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hK.le).symm
    rw [hSq]
    field_simp [hb, hW]
  · cases u
    change readWeight h sc k * fourierSlice (sliceOfPotentials q P) k sc = _
    rw [fourierSlice_component]
    change (Complex.I / (Real.sqrt (2 * h * ‖k‖) : ℂ)) * transformSchwartz q k = _
    rw [hq]
    change _ = -Complex.I * f k sc
    simp only [hS, ← Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_neg]
    field_simp [hb, hW]

/-- Cutting the real commuting potentials keeps both parts of the physical
label compact and preserves its identically zero white shift. -/
theorem cut_wick_factor (χ q : Test) (P : TensorTest) :
    let z := sliceLabel (cutSlice χ q P)
    commutingShift z = 0 ∧ pairSupport (tsupport (χ : Space3 → ℝ)) z := by
  intro z
  have h := cutSlice_support χ q P
  refine ⟨commutingShift_sliceLabel _, ⟨?_, ?_⟩⟩
  · refine ⟨?_, h.2⟩
    change tsupport (fun _ : Space3 => (0 : ℝ)) ⊆ _
    simp
  · refine ⟨h.1, fun i j => ?_⟩
    change tsupport (fun _ : Space3 => (0 : ℝ)) ⊆ _
    simp

end QG.Scalar.Binding.PressureFillingCauchyInverse
