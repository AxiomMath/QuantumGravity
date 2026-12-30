import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGeometry
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Finite orthonormal filling families on the canonical nearest fourth power. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalLargeFilling

open PhysicalFillingGeometry
open private scalar scalar_memLp scalar_nonzero scalar_inner_self scalar_inner_disjoint
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private disjoint_open_bins from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} {b : Radius}

def target (p : Body.Calibration b) (m : ℝ) : ℝ :=
  (m / Body.kappa p true) ^ (8/3:ℝ) / BodyPlacement.nearestScale m

def admissible (p : Body.Calibration b) (q : ℕ) (m ε : ℝ) : Set ℝ :=
  {E | legEnergy q E ∈ fillingWindow q ∧ |E - target p m| < ε}

theorem admissible_open (p : Body.Calibration b) (q : ℕ) (m ε : ℝ) :
    IsOpen (admissible p q m ε) :=
  (isOpen_Ioo.preimage (continuous_id.div_const _)).inter
    (isOpen_Iio.preimage (continuous_id.sub continuous_const).abs)

structure Room (p : Body.Calibration b) (m C : ℝ) (q : ℕ) : Prop where
  scale_eq : scale q = BodyPlacement.nearestScale m
  bands : Bands q
  targetInside : legEnergy q (target p m) ∈ fillingWindow q
  count : (size q : ℝ) ≤ C*m^2

structure Column (x : Realized c) (p : Body.Calibration b) (m τ C : ℝ)
    (q : ℕ) (V : Set ℝ) (v : x.H.E) : Prop where
  filled : BodyPlacement.Filling x p m τ C v
  oneSector : ∀ n, n ≠ size q → x.F.wave n v =ᵐ[volume] 0
  energy : BodyPlacement.Supported x v (fun _ k _ =>
    Body.bandSum c k (Body.filling (scale q)) ∈ V)

variable (x : Realized c) (p : Body.Calibration b)

def width (m τ C : ℝ) : ℝ := C * m^(-1+2*τ:ℝ) / 2

private def markerWidth (q : ℕ) (τ C : ℝ) : ℝ := C * (scale q)^(-1+τ:ℝ)

private def kept (m τ C : ℝ) (q : ℕ) (V : Set ℝ) : Set (Shell (size q)) :=
  event c q (width m τ C) (markerWidth q τ C) V

private theorem install {m τ C : ℝ} {q : ℕ} (R : Room p m C q)
    (hm : 0 < m) (hC : 0 < C) {V : Set ℝ} (hVo : IsOpen V)
    (hVn : V.Nonempty) (hVs : V ⊆ admissible p q m (width m τ C)) :
    ∃ v : x.H.E, Column x p m τ C q V v ∧
      x.F.wave (size q) v =ᵐ[volume] vacancyScalarSector (scalar (kept (c := c) m τ C q V)) := by
  let S := kept (c := c) m τ C q V
  have hS : IsOpen S := event_open c R.bands.pos _ _ hVo
  have hF : 0 < width m τ C := half_pos (mul_pos hC (Real.rpow_pos_of_pos hm _))
  have hM : 0 < markerWidth q τ C := mul_pos hC
    (Real.rpow_pos_of_pos (pow_pos (Nat.cast_pos.mpr R.bands.pos) _) _)
  obtain ⟨e, he⟩ := hVn
  have hpos : 0 < volume S := hS.measure_pos volume
    (event_nonempty c R.bands.pos hF hM he (hVs he).1)
  have hfin : volume S < ⊤ := (event_bounded R.bands).measure_lt_top
  have hperm (π : Equiv.Perm (Fin (size q))) (k : Shell (size q)) :
      scalar S (k ∘ π) = scalar S k := by
    simp only [scalar, Set.indicator_apply, S, kept, event_perm]
  obtain ⟨v, hv, hz⟩ := vacancyFock_singleSector x.F
    (vacancyScalarSector_valid (scalar_memLp hS.measurableSet hfin) hperm)
  have hrot : BodyPlacement.RotationSinglet x v := by
    intro A hA
    apply vacancyFock_boost_singleScalar x.F A hA hv hv hz hz
    apply Eventually.of_forall
    intro k
    change scalar S (fun j => (vacancyLorentzRotation A hA).val (k j)) = scalar S k
    simp only [scalar, Set.indicator_apply, S, kept, event_rotate]
  have hself : ⟪v, v⟫_ℂ = 1 :=
    (vacancyFock_pairing x.F hv hv hz).trans (scalar_inner_self hS.measurableSet hpos hfin)
  have hunit : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hself, RCLike.one_re]
    nlinarith [norm_nonneg v]
  have hsupported : BodyPlacement.Supported x v
      (fun n k σ =>
        Body.bandSum c k (Body.filling (scale q)) ∈ V ∧
        ‖BodyPlacement.bandMomentum c k (Body.filling (scale q))‖ < width m τ C ∧
        ‖BodyPlacement.bandMomentum c k (BodyPlacement.markerBand (scale q))‖ < markerWidth q τ C ∧
        (BodyPlacement.bandLegs c k (BodyPlacement.markerBand (scale q))).card = 3 ∧
        ∀ j, frequency c (k j) ∈ Body.filling (scale q) ∨
          (frequency c (k j) ∈ markerWindow q ∧ σ j = sc)) := by
    intro n
    by_cases hn : n = size q
    · subst n
      filter_upwards [hv] with k hk σ hne
      have hσ : σ = vacancyScalarSpin (size q) := by
        by_contra hbad
        exact hne (by simp [hk, vacancyScalarSector, hbad])
      have hscalar : scalar S k ≠ 0 := by simpa [hk, hσ, vacancyScalarSector] using hne
      obtain ⟨he', hp', hm', hc', hj'⟩ :=
        event_reads R.bands ((scalar_nonzero hpos hfin k).mp hscalar)
      exact ⟨he', hp', hm', hc', fun j => (hj' j).imp id (fun hj => ⟨hj, by simp [hσ, vacancyScalarSpin]⟩)⟩
    · filter_upwards [hz n hn] with k hk σ hne
      exact False.elim (hne (by simp [hk]))
  refine ⟨v, ⟨⟨hrot, hunit, ?_⟩, hz, ?_⟩, hv⟩
  · intro n
    by_cases hn : n = size q
    · subst n
      filter_upwards [hsupported (size q)] with k hk σ hne
      obtain ⟨he', hp', hm', hc', hj'⟩ := hk σ hne
      dsimp only
      rw [← R.scale_eq]
      refine ⟨fun j => (hj' j).imp id (fun hj => ⟨markerWindow_subset q hj.1, hj.2⟩),
        Or.inl hc', R.count, hm'.le, ?_⟩
      have he'' := (hVs he').2
      change |Body.bandSum c k (Body.filling (scale q)) -
        (m / Body.kappa p true) ^ (8 / 3 : ℝ) / BodyPlacement.nearestScale m| <
          width m τ C at he''
      rw [← R.scale_eq] at he''
      unfold width at hp' he''
      linarith only [hp', he'']
    · filter_upwards [hz n hn] with k hk σ hne
      exact False.elim (hne (by simp [hk]))
  · intro n
    exact (hsupported n).mono fun _ h σ hne => (h σ hne).1

/-- Finite multiplicity with the exact filling and same-level complex Gram.
A further open energy cut may be prescribed inside the canonical window. -/
theorem family_in_open {m τ C : ℝ} {q N : ℕ} (R : Room p m C q)
    (hm : 0 < m) (hC : 0 < C) {U : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty)
    (hUs : U ⊆ admissible p q m (width m τ C)) :
    ∃ V : Fin N → Set ℝ, ∃ v : Fin N → x.H.E,
      (∀ j, IsOpen (V j) ∧ (V j).Nonempty ∧ V j ⊆ U ∧ Column x p m τ C q (V j) (v j)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
  obtain ⟨V, hV, hd⟩ := disjoint_open_bins hU hUn N
  choose v hcol hwave using fun j => install x p R hm hC (hV j).1 (hV j).2.1
    ((hV j).2.2.trans hUs)
  refine ⟨V, v, fun j => ⟨(hV j).1, (hV j).2.1, (hV j).2.2, hcol j⟩, hd, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [(hcol i).filled.2.1, inner_self_eq_norm_sq_to_K]
  · rw [ite_eq_right hij, vacancyFock_pairing x.F (hwave i) (hwave j) (hcol j).oneSector]
    apply scalar_inner_disjoint
    rw [Set.disjoint_left]
    intro k hi hj
    exact Set.disjoint_left.mp (hd hij) (event_reads R.bands hi).1 (event_reads R.bands hj).1

theorem family {m τ C : ℝ} {q N : ℕ} (R : Room p m C q)
    (hm : 0 < m) (hC : 0 < C) :
    ∃ v : Fin N → x.H.E, (∀ j, BodyPlacement.Filling x p m τ C (v j)) ∧
      ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
  obtain ⟨_, v, hv, _, hGram⟩ := family_in_open x p R hm hC
    (τ := τ) (N := N) (admissible_open p q m _) (U := admissible p q m (width m τ C))
    ⟨target p m, R.targetInside, by
      rw [sub_self, abs_zero]
      exact half_pos (mul_pos hC (Real.rpow_pos_of_pos hm _))⟩ Subset.rfl
  exact ⟨v, fun j => (hv j).2.2.2.filled, hGram⟩

/-- Cross-level pairing is zero by distinct occupied sectors or by a
disjoint physical filling-energy read within a single occupied sector. -/
theorem Column.inner_eq_zero {m m' τ τ' C C' : ℝ} {q q' : ℕ} {V V' : Set ℝ}
    {v w : x.H.E} (hv : Column x p m τ C q V v) (hw : Column x p m' τ' C' q' V' w)
    (h : q ≠ q' ∨ Disjoint V V') : ⟪v, w⟫_ℂ = 0 := by
  by_cases hq : q = q'
  · subst q'
    obtain hdisj := h.resolve_left (fun hh => hh rfl)
    rw [vacancyFock_pairing x.F Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hw.oneSector]
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hv.energy (size q), hw.energy (size q)] with k hk hk'
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hzero : x.F.wave (size q) v k σ = 0
    · simp [hzero]
    by_cases hzero' : x.F.wave (size q) w k σ = 0
    · simp [hzero']
    exact False.elim (Set.disjoint_left.mp hdisj (hk σ hzero) (hk' σ hzero'))
  · have hstrict : StrictMono size := by
      intro s t hst
      have hp : s^8 < t^8 := pow_lt_pow_left₀ hst (Nat.zero_le _) (by decide)
      unfold size
      omega
    rw [vacancyFock_pairing x.F (hv.oneSector (size q') (Ne.symm (hstrict.injective.ne hq)))
      Filter.EventuallyEq.rfl hw.oneSector]
    simp [sectorInner]

end QG.Scalar.Microscopic.PhysicalLargeFilling
