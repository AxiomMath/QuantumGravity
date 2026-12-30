import QG.Scalar.BlackHoles.Binding.Receipts.AxialAnnularHarmonic

/-! A single compact radial profile produces all five ordinary launch modes
and is exactly orthogonal to the prescribed finite incoming plane. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BH.AxialInput (Standard)
open scoped Classical ComplexConjugate ContDiff Topology

namespace QG.Scalar.Binding.AxialStandardFrame

open AxialAnnularHarmonic
open private wave_apply from QG.Scalar.BlackHoles.Binding.Receipts.AxialAnnularHarmonic
open private intervalBump bump_tsupport from QG.Scalar.BlackHoles.Binding.Vacancies.Reserve

private def edge (n : ℕ) : ℝ := 5/4 + n/102

private theorem edge_mono : StrictMono edge := by
  intro i j h
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold edge
  linarith

private def bump (j : Fin 51) : ContDiffBump ((edge j.val + edge (j.val+1))/2) :=
  intervalBump (edge_mono (Nat.lt_succ_self j.val))

private def testProfile (j : Fin 51) (r : ℝ) : ℂ := bump j r

private theorem testProfile_smooth (j : Fin 51) : ContDiff ℝ ∞ (testProfile j) :=
  Complex.ofRealCLM.contDiff.comp (bump j).contDiff

private theorem testProfile_interval (j : Fin 51) :
    tsupport (testProfile j) ⊆ Ioo (edge j.val) (edge (j.val+1)) := by
  apply (closure_mono ?_).trans (bump_tsupport (edge_mono (Nat.lt_succ_self j.val)))
  intro r hr
  contrapose! hr
  have he : bump j r = 0 := Function.notMem_support.mp hr
  simp [testProfile, he]

private theorem testProfile_compact (j : Fin 51) :
    tsupport (testProfile j) ⊆ Icc (5/4 : ℝ) (7/4) := by
  intro r hr
  have h := testProfile_interval j hr
  have hjN : j.val ≤ 50 := by have h := j.isLt; omega
  have hj : (j.val : ℝ) ≤ 50 := by exact_mod_cast hjN
  obtain ⟨h₁,h₂⟩ := h
  unfold edge at h₁ h₂
  push_cast at h₁ h₂
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

private theorem compact_annulus : Icc (5/4 : ℝ) (7/4) ⊆ Ioo 1 2 := by
  intro r hr
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private def profile (z : Fin 51 → ℂ) (r : ℝ) : ℂ := ∑ j, z j * testProfile j r

private theorem profile_smooth (z : Fin 51 → ℂ) : ContDiff ℝ ∞ (profile z) :=
  ContDiff.sum fun j _ => contDiff_const.mul (testProfile_smooth j)

private theorem profile_support (z : Fin 51 → ℂ) : tsupport (profile z) ⊆ Ioo 1 2 := by
  apply (closure_minimal ?_ isClosed_Icc).trans compact_annulus
  intro r hr
  by_contra h
  apply hr
  exact Finset.sum_eq_zero fun j _ => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => h (testProfile_compact j h')), mul_zero]

private theorem profile_nonzero {z : Fin 51 → ℂ} (hz : z ≠ 0) : profile z ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let r := (edge j.val + edge (j.val+1))/2
  have hjr : r ∈ Ioo (edge j.val) (edge (j.val+1)) := by
    have h := edge_mono (Nat.lt_succ_self j.val)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr : testProfile j r = 1 := by
    have h := (bump j).one_of_mem_closedBall (Metric.mem_closedBall_self (bump j).rIn_pos.le)
    change ((bump j r : ℝ) : ℂ) = 1
    exact_mod_cast h
  intro he
  have h := congrFun he r
  change (∑ d, z d * testProfile d r) = 0 at h
  rw [Finset.sum_eq_single j, hr, mul_one] at h
  · exact hj h
  · intro d _ hd
    have hn : r ∉ tsupport (testProfile d) := by
      intro hm
      have hm' := testProfile_interval d hm
      rcases lt_or_gt_of_ne (show d.val ≠ j.val from fun h => hd (Fin.ext h)) with hlt | hgt
      · exact ((hm'.2.trans_le (edge_mono.monotone (Nat.succ_le_of_lt hlt))).trans hjr.1).false
      · exact ((hjr.2.trans_le (edge_mono.monotone (Nat.succ_le_of_lt hgt))).trans hm'.1).false
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  · exact fun hj => False.elim (hj (Finset.mem_univ _))

private theorem mass_pos {g : ℝ → ℂ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo (1 : ℝ) 2)
    (hne : g ≠ 0) : 0 < radialMass g := by
  let u (r : ℝ) := r^2 * ‖g r‖^2
  have hu : Continuous u := (continuous_id.pow 2).mul (hg.norm.pow 2)
  have hzero (r : ℝ) (hr : r ∉ tsupport g) : u r = 0 := by
    simp [u, image_eq_zero_of_notMem_tsupport hr]
  have hcompact : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (K := Icc (1 : ℝ) 2) isCompact_Icc (fun r hr => by
      have hh : r ∈ tsupport g := by by_contra! h; exact hr (hzero r h)
      exact Ioo_subset_Icc_self (hs hh))
  have he : radialMass g = ∫ r, u r := by
    rw [radialMass, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      change (Ioi (0 : ℝ)).indicator u r = u r
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · exact indicator_of_mem hr _
      · rw [indicator_of_notMem hr, hzero r (fun h => hr (zero_lt_one.trans (hs h).1))]
  obtain ⟨r,hr⟩ : ∃ r, g r ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hR : 0 < r := zero_lt_one.trans (hs (subset_tsupport _ hr)).1
  rw [he]
  exact integral_pos_of_integrable_nonneg_nonzero hu (hu.integrable_of_hasCompactSupport hcompact)
    (fun r => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_ne_zero (pow_ne_zero _ hR.ne') (pow_ne_zero _ (norm_ne_zero_iff.mpr hr)))

private abbrev Tests := Fin 5 × Fin 5 × Bool

private def constraints (H : Harmonics) (A : Frame5) : (Fin 51 → ℂ) →ₗ[ℂ] (Tests → ℂ) where
  toFun z k := ∑ j, z j * pairAmp (A k.2.1 k.2.2) (wave H (testProfile j) k.1)
  map_add' z w := by
    ext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a z := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private theorem exists_kernel (H : Harmonics) (A : Frame5) :
    ∃ z, z ≠ 0 ∧ constraints H A z = 0 := by
  by_contra! h
  have hinj : Function.Injective (constraints H A) := by
    intro z w he
    apply sub_eq_zero.mp
    by_contra hn
    exact h (z-w) hn (by rw [map_sub, he, sub_self])
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  norm_num [Module.finrank_fintype_fun_eq_card, Tests] at hdim

private theorem wave_profile_sum (H : Harmonics) (z : Fin 51 → ℂ) (j : Fin 5) :
    wave H (profile z) j = ∑ d, z d • wave H (testProfile d) j := by
  funext k s
  simp only [Finset.sum_apply, wave_apply, profile, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem pair_sum {ι : Type*} (s : Finset ι) {u : Amp} (hu : Amplitude u)
    (v : ι → Amp) (hv : ∀ j, Amplitude (v j)) :
    Amplitude (∑ j ∈ s, v j) ∧ pairAmp u (∑ j ∈ s, v j) = ∑ j ∈ s, pairAmp u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_amplitude, pairAmp]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, pair_add_right (hv j) ih.1 hu, ih.2]
    exact ⟨amplitude_add (hv j) ih.1,rfl⟩

private theorem wave_kernel (H : Harmonics) {A : Frame5} (hA : ∀ m p, Amplitude (A m p))
    {z : Fin 51 → ℂ} (hz : constraints H A z = 0) (j m : Fin 5) (p : Bool) :
    pairAmp (A m p) (wave H (profile z) j) = 0 := by
  rw [wave_profile_sum, (pair_sum Finset.univ (hA m p) _ (fun d => amplitude_smul (z d)
    (admissible H (testProfile_smooth d).continuous ((testProfile_compact d).trans compact_annulus) j))).2]
  simp only [pair_smul_right]
  exact congrFun hz (j,m,p)

private theorem wave_smul (H : Harmonics) (a : ℂ) (f : ℝ → ℂ) (j : Fin 5) :
    wave H (a • f) j = a • wave H f j := by
  funext k s
  simp only [Pi.smul_apply, wave_apply, smul_eq_mul, mul_assoc]

private theorem mass_smul (a : ℂ) (f : ℝ → ℂ) : radialMass (a • f) = ‖a‖^2 * radialMass f := by
  unfold radialMass
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

/-- For any five incoming pairs, one common smooth radial function supported
strictly inside `(1,2)` gives a complex standard frame orthogonal to every
incoming amplitude in the full Fourier pairing. -/
theorem exists_standard (H : Harmonics) (A : Frame5) (hA : ∀ j p, Amplitude (A j p)) :
    ∃ S : Frame5, canonical S ∧ Standard H S ∧
      (∀ j, S j true = Complex.I • S j false) ∧ (∀ j p m q, pairAmp (S j p) (A m q) = 0) := by
  obtain ⟨z,hz,hkernel⟩ := exists_kernel H A
  let f := profile z
  have hf := profile_smooth z
  have hs := profile_support z
  have hm : 0 < radialMass f := mass_pos hf.continuous hs (profile_nonzero hz)
  let C : ℝ := (Real.sqrt (2 * radialMass f))⁻¹
  let e : ℝ → ℂ := (C : ℂ) • f
  have he : ContDiff ℝ ∞ e := contDiff_const.mul hf
  have hes : tsupport e ⊆ Ioo (1 : ℝ) 2 := by
    exact (tsupport_smul_subset_right (fun _ : ℝ => (C : ℂ)) f).trans hs
  have hmass : radialMass e = 1 / 2 := by
    rw [mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [C]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hm.ne']
  let Q := wave H e
  let S : Frame5 := fun j p => if p then Complex.I • Q j else Q j
  have hS (j : Fin 5) : S j true = Complex.I • S j false := rfl
  have hQ (j : Fin 5) : Amplitude (Q j) := admissible H he.continuous hes j
  have hG (j m : Fin 5) : pairAmp (Q j) (Q m) = if j = m then (1/2 : ℂ) else 0 := by
    rw [gram H he.continuous hes, hmass]
    simp
  refine ⟨S,⟨fun j => ⟨hQ j,amplitude_smul _ (hQ j)⟩,?_⟩,
    ⟨e,he,hes,fun _ => EventuallyEq.rfl⟩,hS,?_⟩
  · intro j m
    change (pairAmp (Q j) (Q m)).im = 0 ∧
      (pairAmp (Complex.I • Q j) (Complex.I • Q m)).im = 0 ∧
      2 * (pairAmp (Q j) (Complex.I • Q m)).im = _
    simp only [pair_smul_left, pair_smul_right, hG]
    by_cases h : j = m <;> simp [h, Complex.mul_im, Complex.mul_re]
  · intro j p m q
    have hzero : pairAmp (A m q) (Q j) = 0 := by
      change pairAmp (A m q) (wave H ((C : ℂ) • f) j) = 0
      rw [wave_smul, pair_smul_right, wave_kernel H hA hkernel, mul_zero]
    have hzero' : pairAmp (Q j) (A m q) = 0 := by
      rw [← pair_conj (A m q) (Q j), hzero, map_zero]
    cases p
    · exact hzero'
    · change pairAmp (Complex.I • Q j) (A m q) = 0
      rw [pair_smul_left, hzero', mul_zero]

end QG.Scalar.Binding.AxialStandardFrame
