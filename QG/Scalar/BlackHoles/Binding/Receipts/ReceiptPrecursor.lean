import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptApparatus
import QG.Scalar.Measurements.NullFaces.Operators.FaceExactUnusedSwap
import QG.Boson.Free
import QG.Scalar.Geometry.Normalization.PriorGaussianOccupationLaws

/-! The ordinary two-particle precursor on an independent field mode. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate ENNReal Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Records (transportSplit swapLegs)

namespace QG.Scalar.Binding.ReceiptPrecursor

open ReceiptOrdinaryExchange (memoryCoherent memoryCoherent_vacuum memoryCoherent_coefficient)
open private memoryCoherent_inner memoryCoherent_total replace replace_eq replace_valid packetSum
  packetSum_valid pair_packetSum_right
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange
open private mapped_total from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange
open private faceSelected_reconstruct faceSwap_pairTotal faceCoherent_total from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)

private abbrev Mode := ReceiptApparatus.Memory 1
private abbrev modeBasis := ReceiptApparatus.basis 1
private abbrev Labels := Fin 1 → ℕ
private def two : Labels := fun _ => 2
private def exchange : Equiv.Perm Labels := Equiv.swap 0 two

private theorem two_ne_zero : two ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [two] at this

private theorem exchange_involutive : Function.Involutive exchange := by
  intro j
  exact DFunLike.congr_fun (Equiv.swap_swap 0 two) j

private theorem swap_exists : ∃ U : Unitary Mode Mode,
    ∀ j, U (modeBasis j) = modeBasis (exchange j) := by
  have htotal : Total (fun j => modeBasis (exchange j)) := by
    rw [totalSpan, show Set.range (fun j => modeBasis (exchange j)) = Set.range modeBasis by
      exact exchange.surjective.range_comp modeBasis]
    exact (totalSpan _).mp (basisTotal modeBasis)
  apply totalEquiv (basisTotal modeBasis) htotal
  ext j k
  simp only [Matrix.gram_apply, orthonormal_iff_ite.mp modeBasis.orthonormal, exchange.injective.eq_iff]

/-- The mode involution interchanges occupations zero and two. -/
def modeSwap : Unitary Mode Mode := swap_exists.choose

private theorem modeSwap_basis (j : Labels) : modeSwap (modeBasis j) = modeBasis (exchange j) :=
  swap_exists.choose_spec j

theorem modeSwap_vacuum : modeSwap (modeBasis 0) = modeBasis two := by
  rw [modeSwap_basis, exchange, Equiv.swap_apply_left]

theorem modeSwap_two : modeSwap (modeBasis two) = modeBasis 0 := by
  rw [modeSwap_basis, exchange, Equiv.swap_apply_right]

theorem modeSwap_involutive : Function.Involutive modeSwap := by
  have h : (unitaryOp modeSwap).comp (unitaryOp modeSwap) = (1 : Op Mode) := by
    apply onTotal (basisTotal modeBasis)
    intro j
    change modeSwap (modeSwap (modeBasis j)) = modeBasis j
    rw [modeSwap_basis, modeSwap_basis, exchange_involutive]
  intro v
  exact DFunLike.congr_fun h v

theorem modeSwap_fixes_orthogonal (v : Mode.E)
    (h₀ : ⟪modeBasis 0, v⟫_ℂ = 0) (h₂ : ⟪modeBasis two, v⟫_ℂ = 0) : modeSwap v = v := by
  apply eqByTotal (basisTotal modeBasis)
  intro j
  have he : ⟪modeBasis j, modeSwap v⟫_ℂ = ⟪modeBasis (exchange j), v⟫_ℂ := by
    rw [← modeSwap.inner_map_map (modeBasis (exchange j)) v, modeSwap_basis, exchange_involutive]
  rw [he]
  by_cases hj : j = 0
  · subst j
    rw [exchange, Equiv.swap_apply_left, h₂, h₀]
  by_cases hk : j = two
  · subst j
    rw [exchange, Equiv.swap_apply_right, h₀, h₂]
  rw [exchange, Equiv.swap_apply_of_ne_of_ne hj hk]

/-- The selected oscillator's number has the usual integer eigenvalues. -/
def modeNumber : Spectrum Mode := basisSpectrum modeBasis (fun j => (j 0 : ℝ))

private theorem modeNumber_basis (E : Set ℝ) (hE : MeasurableSet E) (j : Labels) :
    modeNumber.P E (modeBasis j) = (if (j 0 : ℝ) ∈ E then modeBasis j else 0) :=
  basisDiagonal modeBasis (fun j => (j 0 : ℝ)) E hE j

theorem modeSwap_number (E : Set ℝ) (hE : MeasurableSet E) :
    modeNumber.P E (modeBasis 0) = (if (0 : ℝ) ∈ E then modeBasis 0 else 0) ∧
    modeNumber.P E (modeSwap (modeBasis 0)) = (if (2 : ℝ) ∈ E then modeBasis two else 0) := by
  rw [modeSwap_vacuum]
  simp only [modeNumber_basis E hE, Pi.zero_apply, two, Nat.cast_zero, Nat.cast_ofNat, true_and]
  rfl

/-- The selected oscillator's even occupation projection commutes with the swap. -/
theorem modeSwap_parity : Commute (unitaryOp modeSwap)
    (modeNumber.P ((fun n : ℕ => (n : ℝ)) '' {n | Even n})) := by
  let E : Set ℝ := (fun n : ℕ => (n : ℝ)) '' {n | Even n}
  have hE : MeasurableSet E := ((Set.to_countable _).image _).measurableSet
  have hMem (j : Labels) : (((exchange j) 0 : ℝ) ∈ E) ↔ ((j 0 : ℝ) ∈ E) := by
    have h₀ : (0 : ℝ) ∈ E := ⟨0, by decide, by norm_num⟩
    have h₂ : (2 : ℝ) ∈ E := ⟨2, by decide, by norm_num⟩
    by_cases hj : j = 0
    · subst j
      simpa only [exchange, Equiv.swap_apply_left, Pi.zero_apply, two, Nat.cast_zero, Nat.cast_ofNat]
        using iff_of_true h₂ h₀
    by_cases hk : j = two
    · subst j
      simpa only [exchange, Equiv.swap_apply_right, Pi.zero_apply, two, Nat.cast_zero, Nat.cast_ofNat]
        using iff_of_true h₀ h₂
    rw [exchange, Equiv.swap_apply_of_ne_of_ne hj hk]
  apply onTotal (basisTotal modeBasis)
  intro j
  change modeSwap (modeNumber.P E (modeBasis j)) = modeNumber.P E (modeSwap (modeBasis j))
  rw [modeSwap_basis, modeNumber_basis E hE, modeNumber_basis E hE, hMem]
  split_ifs
  · exact modeSwap_basis j
  · exact map_zero (unitaryOp modeSwap)

section Split

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (a : Amp)

private abbrev axis := fun _ : Fin 1 => a
private abbrev selected := (Finset.univ : Finset (Fin 1))
private abbrev Selected := faceSelectedFock F (axis a) selected
private abbrev Remainder := faceRemainderFock F (axis a) selected
private abbrev SelectedIndex := (↑selected : Type)

open Classical in
private theorem axis_ortho (hn : pairAmp a a = 1) :
    let _ : DecidableEq (Fin 1) := Classical.decEq _
    ∀ i j, pairAmp (axis a i) (axis a j) = if i = j then 1 else 0 := by
  dsimp only
  intro i j
  rw [ite_eq_left (Subsingleton.elim i j)]
  exact hn

private theorem modeWave_eq (z : ℂ) : faceModeWave (axis a) selected (fun _ => z) = z • a := by
  classical
  unfold faceModeWave
  rw [Finset.sum_eq_single (⟨0, Finset.mem_univ _⟩ : SelectedIndex)]
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · simp

variable (ha : Amplitude a) (hn : pairAmp a a = 1)

include ha hn in
private theorem modeChart_exists : ∃ U : Unitary (Selected F a) Mode, ∀ z : SelectedIndex → ℂ,
    U (faceSelectedExp F (axis a) selected z) =
      memoryCoherent modeBasis (fun j => z ⟨j, Finset.mem_univ _⟩) := by
  let w (z : SelectedIndex → ℂ) := memoryCoherent modeBasis (fun j => z ⟨j, Finset.mem_univ _⟩)
  have hw : Total w := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (memoryCoherent_total modeBasis)).mono
    apply Submodule.span_mono
    rintro _ ⟨z, rfl⟩
    exact ⟨fun j => z j, rfl⟩
  apply totalEquiv (faceSelectedExp_total F (axis a) selected) hw
  ext z y
  rw [Matrix.gram_apply, Matrix.gram_apply,
    faceSelectedExp_inner F (fun _ => ha) (axis_ortho a hn)]
  rw [memoryCoherent_inner]
  congr 1

/-- The occupation chart of the selected one-particle axis. -/
def modeChart : Unitary (Selected F a) Mode := (modeChart_exists F a ha hn).choose

include ha hn in
theorem modeChart_exp (z : SelectedIndex → ℂ) :
    modeChart F a ha hn (faceSelectedExp F (axis a) selected z) =
      memoryCoherent modeBasis (fun j => z ⟨j, Finset.mem_univ _⟩) :=
  (modeChart_exists F a ha hn).choose_spec z

private abbrev modeSplit := faceSelectedSplit (s := selected) F (u := axis a)
  (fun _ => ha) (axis_ortho a hn)

private abbrev modeAction := (modeChart F a ha hn).trans (modeSwap.trans (modeChart F a ha hn).symm)

/-- The precursor acts on the normalized selected oscillator and leaves
the full complementary Fock factor alone. -/
def precursor : Unitary H H := splitUnitary (modeSplit F a ha hn) (modeAction F a ha hn)
  (LinearIsometryEquiv.refl ℂ _)

theorem precursor_involutive : Function.Involutive (precursor F a ha hn) := by
  let P := precursor F a ha hn
  have h : P.trans P = LinearIsometryEquiv.refl ℂ _ := by
    apply unitaryOnTotal (pairTotal (modeSplit F a ha hn))
    rintro ⟨v, w⟩
    simp only [P, precursor, LinearIsometryEquiv.trans_apply, splitUnitary_pair,
      modeAction, LinearIsometryEquiv.apply_symm_apply]
    change (modeSplit F a ha hn).pair
      ((modeChart F a ha hn).symm (modeSwap (modeSwap (modeChart F a ha hn v)))) w = _
    rw [modeSwap_involutive, LinearIsometryEquiv.symm_apply_apply]
    rfl
  intro v
  exact DFunLike.congr_fun h v

private theorem spectrum_pair {g : Amp} (hg : Amplitude g) (hga : pairAmp a g = 0) (z : ℂ) :
    F.expVec (z • a + g) = (modeSplit F a ha hn).pair
      (faceSelectedExp F (axis a) selected (fun _ => z))
      (faceRemainderExp F (axis a) selected ⟨g, hg⟩) := by
  have hgo : faceFamilyAmplitude (axis a) selected g = 0 :=
    faceFamilyAmplitude_zero_of_orthogonal (fun _ _ => hga)
  have hrs := faceSelected_reconstruct selected (u := axis a) (fun _ => ha) (axis_ortho a hn)
    (fun _ => z) hg
  dsimp only at hrs
  rw [modeWave_eq, hgo, sub_zero] at hrs
  have h := faceSelectedSplit_coherent (s := selected) F (u := axis a) (fun _ => ha)
    (axis_ortho a hn) ⟨z • a + g, amplitude_add (amplitude_smul z ha) hg⟩
  change F.expVec (z • a + g) = (modeSplit F a ha hn).pair
    (faceSelectedExp F (axis a) selected (fun i => pairAmp (axis a i) (z • a + g)))
    (faceRemainderExp F (axis a) selected ⟨z • a + g, _⟩) at h
  rw [show (fun i : SelectedIndex => pairAmp (axis a i) (z • a + g)) = fun _ => z from
    funext hrs.1] at h
  rw [h]
  congr 1
  exact Subtype.ext (congrArg F.expVec (hrs.2.trans (by rw [hgo, sub_zero])))

private theorem precursor_vacuum_pair :
    precursor F a ha hn F.o = (modeSplit F a ha hn).pair ((modeChart F a ha hn).symm (modeBasis two))
      (faceRemainderExp F (axis a) selected ⟨0, zero_amplitude⟩) := by
  have hv := spectrum_pair F a ha hn zero_amplitude (g := 0) (by simp [pairAmp]) 0
  rw [zero_smul, add_zero] at hv
  change F.o = _ at hv
  nth_rw 1 [hv]
  rw [precursor, splitUnitary_pair]
  change (modeSplit F a ha hn).pair
    ((modeChart F a ha hn).symm (modeSwap
      (modeChart F a ha hn (faceSelectedExp F (axis a) selected (fun _ => 0))))) _ = _
  rw [modeChart_exp, show (fun _ : Fin 1 => (0 : ℂ)) = 0 from rfl,
    memoryCoherent_vacuum, modeSwap_vacuum]
  rfl

include ha in
private theorem number_two_wave (n : ℕ) :
    F.wave n (F.number.P {2} (F.expVec a)) =ᵐ[volume]
      (if n = 2 then exponentialSector a n else 0) := by
  filter_upwards [F.count {2} (measurableSet_singleton _) n (F.expVec a), F.exponential a ha n]
    with k hk hex
  rw [hk, hex, Set.mem_singleton_iff, show ((n : ℝ) = 2) = (n = 2) from propext (by exact_mod_cast Iff.rfl)]
  split_ifs <;> rfl

/-- On the full vacuum, the precursor gives the normalized two-particle
column of the selected amplitude, in the canonical number resolution. -/
theorem precursor_vacuum_eq : precursor F a ha hn F.o =
    (Real.sqrt 2 : ℂ) • F.number.P {2} (F.expVec a) := by
  apply eqByTotal (faceFock_coherent_total F)
  rintro ⟨f, hf⟩
  have hr := amplitude_sub hf (faceFamilyAmplitude_valid (fun _ => ha) selected f)
  have hnorm : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [precursor_vacuum_pair, inner_smul_right]
  have hright : ⟪F.expVec f, F.number.P {2} (F.expVec a)⟫_ℂ = pairAmp f a ^ 2 / 2 := by
    rw [← (F.inner _ _).tsum_eq, tsum_eq_single 2]
    · have h := number_two_wave F a ha 2
      rw [ite_eq_left rfl] at h
      rw [sectorInner_congr (F.exponential f hf 2) h, exponential_inner]
      norm_num
    · intro n hn'
      have h := number_two_wave F a ha n
      rw [ite_eq_right hn'] at h
      rw [sectorInner_congr EventuallyEq.rfl h]
      simp [sectorInner]
  rw [hright]
  nth_rw 1 [faceSelectedSplit_coherent (s := selected) F (u := axis a)
    (fun _ => ha) (axis_ortho a hn) ⟨f, hf⟩]
  rw [(modeSplit F a ha hn).inner]
  have hrest : ⟪faceRemainderExp F (axis a) selected ⟨f, hf⟩,
      faceRemainderExp F (axis a) selected ⟨0, zero_amplitude⟩⟫_ℂ = 1 := by
    change ⟪F.expVec (f - faceFamilyAmplitude (axis a) selected f),
      F.expVec (0 - faceFamilyAmplitude (axis a) selected 0)⟫_ℂ = 1
    rw [faceFamilyAmplitude_zero, sub_zero, faceFock_exp_pair F hr zero_amplitude]
    simp [pairAmp]
  rw [hrest, mul_one, ← (modeChart F a ha hn).inner_map_map, modeChart_exp,
    LinearIsometryEquiv.apply_symm_apply, ← inner_conj_symm, memoryCoherent_coefficient,
    Fin.prod_univ_one]
  change conj (pairAmp a f ^ 2 / (Real.sqrt (Nat.factorial 2) : ℂ)) = _
  rw [map_div₀, map_pow, pair_conj, Complex.conj_ofReal]
  norm_num [Nat.factorial]
  rw [← hs]
  field_simp

/-- The precursor vacuum output has exactly two particles with the
normalized product wave, and no component on the other shells. -/
theorem precursor_vacuum_wave (n : ℕ) : F.wave n (precursor F a ha hn F.o) =ᵐ[volume]
    (if n = 2 then productSector (fun _ : Fin n => a) else 0) := by
  rw [precursor_vacuum_eq]
  filter_upwards [(faceFockSectors F).wave_smul n (Real.sqrt 2 : ℂ) (F.number.P {2} (F.expVec a)),
    number_two_wave F a ha n] with k hscale hw
  change F.wave n ((Real.sqrt 2 : ℂ) • F.number.P {2} (F.expVec a)) k =
    ((Real.sqrt 2 : ℂ) • F.wave n (F.number.P {2} (F.expVec a))) k at hscale
  rw [hscale, Pi.smul_apply, hw]
  split_ifs with h
  · subst n
    funext i
    simp only [exponentialSector, productSector, Pi.smul_apply, smul_eq_mul]
    norm_num [Nat.factorial]
    field_simp
  · exact smul_zero _

theorem precursor_vacuum_number :
    F.number.P {2} (precursor F a ha hn F.o) = precursor F a ha hn F.o := by
  rw [precursor_vacuum_eq, map_smul]
  congr 1
  have h := F.number.inter {2} {2} (measurableSet_singleton _) (measurableSet_singleton _)
  rw [Set.inter_self] at h
  exact (DFunLike.congr_fun h (F.expVec a)).symm

private def momentumDensity (k : Space3) : ℝ≥0∞ := ENNReal.ofReal (∑ i, ‖a k i‖ ^ 2)

/-- The one-particle momentum probability law of the normalized axis. -/
def axisMomentum : Measure Space3 := volume.withDensity (momentumDensity a)

include ha in
private theorem momentumDensity_measurable : AEMeasurable (momentumDensity a) volume := by
  unfold momentumDensity
  simpa only [Finset.sum_apply] using
    (Finset.aemeasurable_sum Finset.univ fun j _ => (ha.1 j).aemeasurable.norm.pow_const 2).ennreal_ofReal

include ha hn in
theorem axisMomentum_univ : axisMomentum a Set.univ = 1 := by
  have h := congrArg Complex.re hn
  rw [pairAmp, ← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable ha ha),
    RCLike.re_eq_complex_re, Complex.one_re] at h
  have hnorm : (∫ k, ∑ i, ‖a k i‖ ^ 2) = 1 := by
    convert h using 1
    apply integral_congr_ae
    exact ae_of_all _ (fun k => by simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re])
  unfold axisMomentum momentumDensity
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => sqInt (ha.1 i))
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), hnorm, ENNReal.ofReal_one]

/-- Every nonnegative measurable test of the vacuum output's free energy
is evaluated on the two-particle product wave. -/
theorem energy_lintegral_two_shell {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ e, g e ∂F.energy.law (precursor F a ha hn F.o)) =
       ∫⁻ k : Shell 2, momentumDensity a (k 0) * momentumDensity a (k 1) *
         g ((freeTotal hbar k).1) := by
  let v := precursor F a ha hn F.o
  let q (j : WaveIndex) (k : Shell j.1) := (freeTotal hbar k).1
  have hq (j : WaveIndex) : Measurable (q j) :=
    measurable_fst.comp ((ShellObservable.charge hbar).measurable j.1)
  change (∫⁻ e, g e ∂F.energy.law v) = _
  rw [QG.Scalar.Geometry.PriorGaussian.fock_energy_shellMoment F v hg]
  let term (j : WaveIndex) := ∫⁻ k,
    ENNReal.ofReal (‖(if j.1 = 2 then productSector (fun _ : Fin j.1 => a) else 0) k j.2‖ ^ 2) *
      g (q j k) ∂waveMeasure j
  have hTerm (j : WaveIndex) :
      (∫⁻ k, g (q j k) ∂weight (waveMeasure j) (fun k => F.wave j.1 v k j.2)) = term j := by
    change (∫⁻ k, (g ∘ q j) k ∂(volume : Measure (Shell j.1)).withDensity
      (fun k => ENNReal.ofReal (‖F.wave j.1 v k j.2‖ ^ 2))) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (((F.valid j.1 v).1 j.2).aemeasurable.norm.pow_const 2).ennreal_ofReal (hg.comp (hq j)).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [precursor_vacuum_wave F a ha hn j.1] with k hw
    change F.wave j.1 v k = _ at hw
    rw [Pi.mul_apply, hw]
    rfl
  change (∑' j : WaveIndex, ∫⁻ k, g (q j k) ∂weight (waveMeasure j) (fun k => F.wave j.1 v k j.2)) = _
  simp only [hTerm]
  rw [ENNReal.tsum_sigma', tsum_eq_single 2]
  · let d (i : Spins 2) (k : Shell 2) :=
      ENNReal.ofReal (‖productSector (fun _ : Fin 2 => a) k i‖ ^ 2) * g (q ⟨2, i⟩ k)
    have hd (i : Spins 2) : AEMeasurable (d i) volume := by
      have hi := (product_mem (f := fun _ : Fin 2 => a) (fun _ => ha) i).aemeasurable
      exact (hi.norm.pow_const 2).ennreal_ofReal.mul (hg.comp (hq ⟨2, i⟩)).aemeasurable
    rw [tsum_fintype]
    change (∑ i, ∫⁻ k, d i k) = _
    rw [← lintegral_finsetSum' (f := d) Finset.univ (fun i _ => hd i)]
    apply lintegral_congr
    intro k
    simp only [d, q, productSector, Fin.prod_univ_two, norm_mul, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ← Finset.sum_mul]
    apply congrArg (fun p : ℝ≥0∞ => p * g (freeTotal hbar k).1)
    unfold momentumDensity
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_mul_sum]
    let spinWeight (i j : Component) :=
      ENNReal.ofReal (‖a (k 0) i‖ ^ 2) * ENNReal.ofReal (‖a (k 1) j‖ ^ 2)
    calc
      _ = ∑ p : Component × Component, spinWeight p.1 p.2 :=
        Fintype.sum_equiv (finTwoArrowEquiv Component) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_prod_type (fun p => spinWeight p.1 p.2)
  · intro n hne
    simp [term, hne]

/-- A one-particle support band doubles in the actual free-energy law of
the vacuum output. The endpoints are already in free-energy units. -/
theorem precursor_vacuum_energy_support {lo hi : ℝ}
    (hband : ∀ k i, a k i ≠ 0 → hbar * ‖k‖ ∈ Set.Icc lo hi) :
    F.energy.law (precursor F a ha hn F.o) (Set.Icc (2 * lo) (2 * hi))ᶜ = 0 := by
  let band := Set.Icc (2 * lo) (2 * hi)
  have hB : MeasurableSet band := measurableSet_Icc
  let g : ℝ → ℝ≥0∞ := bandᶜ.indicator 1
  have hg : Measurable g := measurable_const.indicator hB.compl
  change F.energy.law (precursor F a ha hn F.o) bandᶜ = 0
  rw [← lintegral_indicator_one hB.compl, energy_lintegral_two_shell F a ha hn hg]
  have hzero (k : Space3) (hk : hbar * ‖k‖ ∉ Set.Icc lo hi) : momentumDensity a k = 0 := by
    have hz (i : Component) : a k i = 0 := by
      by_contra h
      exact hk (hband k i h)
    simp [momentumDensity, hz]
  rw [← lintegral_zero (μ := (volume : Measure (Shell 2)))]
  apply lintegral_congr
  intro k
  by_cases h₀ : hbar * ‖k 0‖ ∈ Set.Icc lo hi
  · by_cases h₁ : hbar * ‖k 1‖ ∈ Set.Icc lo hi
    · have hk : (freeTotal hbar k).1 ∈ band := by
        rw [freeTotal_time, Fin.sum_univ_two]
        exact ⟨by linarith [h₀.1, h₁.1], by linarith [h₀.2, h₁.2]⟩
      simp [g, hk]
    · simp [hzero _ h₁]
  · simp [hzero _ h₀]

/-- The free energy of the output on the vacuum factor is twice the
one-particle mean energy of the normalized incoming axis. -/
theorem precursor_vacuum_energy (hh : 0 ≤ hbar) :
    (∫⁻ e, ENNReal.ofReal e ∂F.energy.law (precursor F a ha hn F.o)) =
      2 * ∫⁻ k, ENNReal.ofReal (hbar * ‖k‖) ∂axisMomentum a := by
  have hm := momentumDensity_measurable a ha
  let μ := axisMomentum a
  have hu : μ Set.univ = 1 := axisMomentum_univ a ha hn
  let _ : IsProbabilityMeasure μ := ⟨hu⟩
  let E (k : Space3) := ENNReal.ofReal (hbar * ‖k‖)
  have hE : Measurable E := by unfold E; fun_prop
  have hProd : μ.prod μ = ((volume : Measure Space3).prod volume).withDensity
      (fun p => momentumDensity a p.1 * momentumDensity a p.2) := prod_withDensity₀ hm hm
  rw [energy_lintegral_two_shell F a ha hn ENNReal.measurable_ofReal]
  calc
    _ = ∫⁻ p : Space3 × Space3, momentumDensity a p.1 * momentumDensity a p.2 * (E p.1 + E p.2)
        ∂(volume : Measure Space3).prod volume := by
      let φ (p : Space3 × Space3) := momentumDensity a p.1 * momentumDensity a p.2 * (E p.1 + E p.2)
      refine (lintegral_congr (g := fun k => φ (MeasurableEquiv.finTwoArrow k)) ?_).trans
        ((volume_preserving_finTwoArrow Space3).lintegral_map_equiv φ _).symm
      intro k
      rw [freeTotal_time, Fin.sum_univ_two, ENNReal.ofReal_add
        (mul_nonneg hh (norm_nonneg _)) (mul_nonneg hh (norm_nonneg _))]
      rfl
    _ = ∫⁻ p, E p.1 + E p.2 ∂μ.prod μ := by
      rw [hProd, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      have h₀ : (∫⁻ p, E p.1 ∂μ.prod μ) = ∫⁻ k, E k ∂μ := by
        simpa using lintegral_prod_mul hE.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
          (μ := μ) (ν := μ)
      have h₁ : (∫⁻ p, E p.2 ∂μ.prod μ) = ∫⁻ k, E k ∂μ := by
        simpa using lintegral_prod_mul (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hE.aemeasurable
          (μ := μ) (ν := μ)
      have hfst : Measurable (fun p : Space3 × Space3 => E p.1) := hE.comp measurable_fst
      rw [lintegral_add_left hfst, h₀, h₁, two_mul]

end Split

section Exchange

variable {c : Constants} (x : Realized c) (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)
  {K L : Hilbert} {n : ℕ} (J : Split x.H K L) (b : HilbertBasis (Fin n → ℕ) ℂ K.E)
  (u : Fin n → Amp) (hu : ∀ i, Amplitude (u i)) (hap : ∀ i, pairAmp a (u i) = 0)

/-- The same precursor in the physical field coordinates of the receipt. -/
def fieldPrecursor : Unitary x.H x.H := (x.J.symm.trans (precursor x.F a ha hn)).trans x.J

theorem fieldPrecursor_involutive : Function.Involutive (fieldPrecursor x a ha hn) := by
  intro v
  simp only [fieldPrecursor, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [precursor_involutive x.F a ha hn, LinearIsometryEquiv.apply_symm_apply]

variable (W : Unitary L L)
  (hW : ∀ f, Amplitude f → ∀ z,
    let h := fun i => pairAmp (u i) f
    let restore := f + ∑ i, (z i - h i) • u i
    W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
      J.pair (x.J (x.F.expVec restore)) (memoryCoherent b h))

include hu hap hW in
/-- An ordinary receipt exchange commutes with the precursor on every
joint vector when its packet amplitudes are orthogonal to the selected axis. -/
theorem precursor_commutes_exchange : Commute (unitaryOp W)
    (J.left.pull (unitaryOp (fieldPrecursor x a ha hn))) := by
  let S := modeSplit x.F a ha hn
  let U := modeAction x.F a ha hn
  let e (z : SelectedIndex → ℂ) := faceSelectedExp x.F (axis a) selected z
  let r (g : {f : Amp // Amplitude f}) := faceRemainderExp x.F (axis a) selected g
  let m := memoryCoherent b
  let hTotal := faceSwap_pairTotal J
    (mapped_total x.J (faceSwap_pairTotal S (faceSelectedExp_total x.F (axis a) selected)
      (faceCoherent_total _))) (memoryCoherent_total b)
  have hW' (f : Amp) (hf : Amplitude f) (z : Fin n → ℂ) :
      W (J.pair (x.J (x.F.expVec f)) (m z)) =
        J.pair (x.J (x.F.expVec (replace u f z))) (m (fun i => pairAmp (u i) f)) := by
    rw [replace_eq]
    exact hW f hf z
  let rest (fl : {f : Amp // Amplitude f}) : {f : Amp // Amplitude f} :=
    ⟨(fl : Amp) - faceFamilyAmplitude (axis a) selected fl,
      amplitude_sub fl.2 (faceFamilyAmplitude_valid (fun _ => ha) selected fl)⟩
  let replaced (fl : {f : Amp // Amplitude f}) (z : Fin n → ℂ) : {f : Amp // Amplitude f} :=
    ⟨replace u (rest fl) z, replace_valid u hu (rest fl).2 z⟩
  have hAxis (fl : {f : Amp // Amplitude f}) (z : Fin n → ℂ) :
      ∀ v, W (J.pair (x.J (S.pair v (r fl))) (m z)) =
        J.pair (x.J (S.pair v (r (replaced fl z)))) (m (fun i => pairAmp (u i) (rest fl))) := by
    let g : Amp := rest fl
    let g' : Amp := replaced fl z
    have hg : Amplitude g := (rest fl).2
    have hg' : Amplitude g' := (replaced fl z).2
    have hga : pairAmp a g = 0 :=
      faceFamilyAmplitude_remainder_orthogonal (fun _ => ha) (axis_ortho a hn) fl.2 0 (Finset.mem_univ _)
    have hg'a : pairAmp a g' = 0 := by
      change pairAmp a (replace u g z) = 0
      rw [replace_eq]
      change pairAmp a (g + packetSum u (fun i => z i - pairAmp (u i) g)) = 0
      rw [pair_add_right hg (packetSum_valid u hu _) ha,
        pair_packetSum_right u hu ha, hga]
      simp [hap]
    let L₁ := (unitaryOp W).comp ((pairWith J (m z)).comp
      (x.J.toLinearIsometry.toContinuousLinearMap.comp (pairWith S (r fl))))
    let L₂ := (pairWith J (m (fun i => pairAmp (u i) g))).comp
      (x.J.toLinearIsometry.toContinuousLinearMap.comp (pairWith S (r ⟨g', hg'⟩)))
    have hE : L₁ = L₂ := by
      apply onTotal (faceSelectedExp_total x.F (axis a) selected)
      intro s
      let t := s (⟨0, Finset.mem_univ _⟩ : SelectedIndex)
      have hs : s = fun _ => t := funext (fun k => congrArg s (Subsingleton.elim k _))
      change W (J.pair (x.J (S.pair (e s) (r fl))) (m z)) =
        J.pair (x.J (S.pair (e s) (r ⟨g', hg'⟩))) (m (fun i => pairAmp (u i) g))
      have hr : r fl = r ⟨g, hg⟩ := by
        have hproj : faceFamilyAmplitude (axis a) selected g = 0 :=
          faceFamilyAmplitude_zero_of_orthogonal (fun _ _ => hga)
        change (⟨_, _⟩ : (Remainder x.F a).E) = ⟨_, _⟩
        apply Subtype.ext
        change x.F.expVec g = x.F.expVec (g - faceFamilyAmplitude (axis a) selected g)
        rw [hproj, sub_zero]
      have hcoeff (i : Fin n) : pairAmp (u i) (t • a + g) = pairAmp (u i) g := by
        have h : pairAmp (u i) a = 0 := by rw [← pair_conj, hap, map_zero]
        rw [pair_add_right (amplitude_smul t ha) hg (hu i), pair_smul_right, h, mul_zero, zero_add]
      have hreplace : replace u (t • a + g) z = t • a + g' := by
        change replace u (t • a + g) z = t • a + replace u g z
        simp only [replace_eq, hcoeff, add_assoc]
      rw [hs, hr, ← spectrum_pair x.F a ha hn hg hga t,
        ← spectrum_pair x.F a ha hn hg' hg'a t,
        hW' _ (amplitude_add (amplitude_smul t ha) hg) z, hreplace, funext hcoeff]
    exact fun v => DFunLike.congr_fun hE v
  apply onTotal hTotal
  rintro ⟨⟨s,g⟩,z⟩
  change W (J.left.pull (unitaryOp (fieldPrecursor x a ha hn))
    (J.pair (x.J (S.pair (e s) (r g))) (m z))) =
    J.left.pull (unitaryOp (fieldPrecursor x a ha hn))
      (W (J.pair (x.J (S.pair (e s) (r g))) (m z)))
  have hC (v w) : fieldPrecursor x a ha hn (x.J (S.pair v w)) = x.J (S.pair (U v) w) := by
    simp only [fieldPrecursor, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      precursor, splitUnitary_pair, S, U]
    rfl
  rw [J.first, show ∀ y, unitaryOp (fieldPrecursor x a ha hn) y = fieldPrecursor x a ha hn y from fun _ => rfl,
    hC, hAxis g z (U (e s)), hAxis g z (e s), J.first]
  exact congrArg (fun p => J.pair p _) (hC _ _).symm

end Exchange

section Receipt

open QG.ScalarModel.BH QG.ScalarModel.BH.Body

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : ScalarModel.Null.Harmonics}
  (W : Swap x H l) (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)

private theorem swap_commutes
    (hu : ∀ j, Amplitude (l.packet c H j)) (hap : ∀ j, pairAmp a (l.packet c H j) = 0) :
    Function.Commute W.W (W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn))) := by
  let b := HilbertBasis.mk (orthonormal_iff_ite.mpr W.unit)
    (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp W.full])
  have hm (z) : W.mem z = memoryCoherent b z := by
    apply ReceiptOrdinaryExchange.memoryCoherent_unique
    intro j
    rw [show b j = W.basis j from congrFun (HilbertBasis.coe_mk _ _) j, W.coherent]
  have hc := precursor_commutes_exchange x a ha hn W.kit.split b (l.packet c H) hu hap W.W
    (fun f hf z => by simpa only [← hm] using W.exchange f hf z)
  exact fun v => DFunLike.congr_fun hc.eq v

theorem ordinary_finish_commutes
    (hu : ∀ j, Amplitude (l.packet c H j)) (hap : ∀ j, pairAmp a (l.packet c H j) = 0)
    (v : x.H.E) : W.finish false (fieldPrecursor x a ha hn v) =
      W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn)) (W.finish false v) := by
  let C := fieldPrecursor x a ha hn
  let P := W.kit.split.left.pull (unitaryOp C)
  have hstart : P (W.kit.split.pair v (W.basis 0)) = W.kit.split.pair (C v) (W.basis 0) :=
    W.kit.split.first _ _ _
  change W.W (W.kit.split.pair (C v) (W.basis 0)) = P (W.W (W.kit.split.pair v (W.basis 0)))
  rw [← hstart]
  exact swap_commutes W a ha hn hu hap _

/-- Commutation on the literal finite Wick prefixes passes to the receipt
phase in the strong limit. -/
theorem phase_commutes_of_prefix
    (hPrefix : ∀ n : ℕ, Function.Commute
      (fun v : x.H.E => x.J ((x.θ.boundary.cut.joint n).bounded
        (fun k => forward c.hbar 1 (wickAction x W.P k)) (ordinary x v)))
      (fieldPrecursor x a ha hn)) :
    Function.Commute W.phase (fieldPrecursor x a ha hn) := by
  intro v
  let C := fieldPrecursor x a ha hn
  have h := (C.continuous.tendsto (W.phase v)).comp (W.wick v)
  exact tendsto_nhds_unique (W.wick (C v)) (h.congr (fun n => (hPrefix n v).symm))

/-- The phase-conjugated receipt transports the same precursor, once the
phase commutation on the selected axis has been established. -/
theorem physical_finish_commutes
    (hu : ∀ j, Amplitude (l.packet c H j)) (hap : ∀ j, pairAmp a (l.packet c H j) = 0)
    (hphase : Function.Commute W.phase (fieldPrecursor x a ha hn))
    (v : x.H.E) : W.finish true (fieldPrecursor x a ha hn v) =
      W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn)) (W.finish true v) := by
  let C := fieldPrecursor x a ha hn
  let P := W.kit.split.left.pull (unitaryOp C)
  let A := W.kit.split.left.pull (unitaryOp W.phase)
  have hInv : Function.Commute W.phase.symm C := by
    intro w
    apply W.phase.injective
    rw [W.phase.apply_symm_apply]
    exact (congrArg C (W.phase.apply_symm_apply w).symm).trans (hphase (W.phase.symm w)).symm
  have lift (D : Unitary x.H x.H) (hD : Function.Commute D C) :
      Function.Commute (W.kit.split.left.pull (unitaryOp D)) P := by
    let B := W.kit.split.left.pull (unitaryOp D)
    have h : B.comp P = P.comp B := by
      apply onTotal (pairTotal W.kit.split)
      rintro ⟨w, m⟩
      simp only [B, P, ContinuousLinearMap.comp_apply, W.kit.split.first]
      exact congrArg (fun z => W.kit.split.pair z m) (hD w)
    exact fun w => DFunLike.congr_fun h w
  have hAdj : A.adjoint = W.kit.split.left.pull (unitaryOp W.phase.symm) := by
    rw [← pullAdjoint]
    exact congrArg W.kit.split.left.pull W.phase.adjoint_eq_symm
  have hstart : P (W.kit.split.pair v (W.basis 0)) = W.kit.split.pair (C v) (W.basis 0) :=
    W.kit.split.first _ _ _
  have hA : Function.Commute A P := lift W.phase hphase
  have hW : Function.Commute W.W P := swap_commutes W a ha hn hu hap
  change A (W.W (A.adjoint (W.kit.split.pair (C v) (W.basis 0)))) =
    P (A (W.W (A.adjoint (W.kit.split.pair v (W.basis 0)))))
  rw [← hstart, hAdj, lift W.phase.symm hInv, hW, hA]

/-- Undoing the precursor on the output field restores the whole joint
output of the ordinary receipt, including its memory. -/
theorem ordinary_finish_restore
    (hu : ∀ j, Amplitude (l.packet c H j)) (hap : ∀ j, pairAmp a (l.packet c H j) = 0)
    (v : x.H.E) : W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn))
      (W.finish false (fieldPrecursor x a ha hn v)) = W.finish false v := by
  rw [← ordinary_finish_commutes W a ha hn hu hap, fieldPrecursor_involutive]

/-- The same exact joint restoration for the physical receipt, given
commutation of its Wick phase with the selected oscillator operation. -/
theorem physical_finish_restore
    (hu : ∀ j, Amplitude (l.packet c H j)) (hap : ∀ j, pairAmp a (l.packet c H j) = 0)
    (hphase : Function.Commute W.phase (fieldPrecursor x a ha hn))
    (v : x.H.E) : W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn))
      (W.finish true (fieldPrecursor x a ha hn v)) = W.finish true v := by
  rw [← physical_finish_commutes W a ha hn hu hap hphase, fieldPrecursor_involutive]

end Receipt

end QG.Scalar.Binding.ReceiptPrecursor
