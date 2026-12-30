import QG.Boson.TensorTests.Screen

/-! Products of independently chosen screen amplitudes test every spin
coordinate on bounded rectangles. Use an increasing cutoff on the
projection coefficients as well as on the momentum. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal
namespace QG.Boson
open ScalarModel
open TensorTests

private def spinCons {n : ℕ} (c : Component) (b : Spins n) : Spins (n + 1) :=
  @Fin.cons n (fun _ => Component) c b

theorem sum_coordinate_products {n : ℕ} (k : Shell n) (a : Spins n)
    (w : Spins n → ℂ) (hk : ∀ j, k j ≠ 0)
    (hw : ∀ b j, Screen (k j) fun c => w (Function.update b j c)) :
    ∑ b, (∏ j, conj (screenCoordinate (a j) (k j) (b j))) * w b = w a := by
  classical
  induction n with
  | zero =>
    have : Unique (Spins 0) := ⟨⟨a⟩, fun b => Subsingleton.elim b a⟩
    simp
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    let e : Component × Spins n ≃ Spins (n + 1) := Fin.consEquiv (fun _ : Fin (n + 1) => Component)
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    change (∑ c : Component, ∑ b : Spins n,
      (∏ j, conj (screenCoordinate (a j) (k j) (spinCons c b j))) *
        w (spinCons c b)) = w a
    simp_rw [spinCons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
    have tail_sum (c : Component) :
        (∑ b : Spins n, (∏ j, conj (screenCoordinate (a j.succ) (k j.succ) (b j))) *
          w (spinCons c b)) = w (spinCons c (Fin.tail a)) := by
      apply ih (Fin.tail k) (Fin.tail a) (fun b => w (spinCons c b)) (fun j => hk j.succ)
      intro b j
      simpa only [spinCons, Fin.tail, Fin.cons_update] using hw (spinCons c b) j.succ
    unfold spinCons at tail_sum
    simp_rw [tail_sum]
    have hzero : Screen (k 0) (fun c => w (spinCons c (Fin.tail a))) := by
      simpa only [spinCons, Fin.update_cons_zero] using hw (spinCons (a 0) (Fin.tail a)) 0
    simpa only [spinCons, Fin.cons_self_tail] using screenCoordinate_pair (hk 0) hzero (a 0)

private def coordinateCutoff (m : ℕ) : Set Space3 :=
  Metric.closedBall 0 m ∩ ⋂ a : Component, ⋂ b : Component,
    {k | ‖screenCoordinate a k b‖ ≤ (m : ℝ)}

private theorem measurable_coordinateCutoff (m : ℕ) : MeasurableSet (coordinateCutoff m) := by
  apply measurableSet_closedBall.inter
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    measurableSet_le (measurable_screenCoordinate a b).norm measurable_const

private theorem exists_coordinateCutoff (k : Space3) : ∃ m : ℕ, k ∈ coordinateCutoff m := by
  classical
  obtain ⟨r, hr⟩ := exists_nat_ge ‖k‖
  choose M hM using (fun a b : Component => exists_nat_ge ‖screenCoordinate a k b‖)
  let m : ℕ := max r (Finset.univ.sup fun ab : Component × Component => M ab.1 ab.2)
  refine ⟨m, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hr.trans (by exact_mod_cast le_max_left r _)
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro a b
    have hm : M a b ≤ m :=
      (Finset.le_sup (s := Finset.univ) (f := fun ab : Component × Component => M ab.1 ab.2)
        (Finset.mem_univ (a, b))).trans (le_max_right _ _)
    exact (hM a b).trans (by exact_mod_cast hm)

private def localizedCoordinate (a : Component) (s : Set Space3) : Amp :=
  fun k => s.indicator (screenCoordinate a) k

private theorem localizedCoordinate_amplitude (a : Component) {s : Set Space3}
    (hs : MeasurableSet s) {m : ℕ} (hsub : s ⊆ coordinateCutoff m) :
    Amplitude (localizedCoordinate a s) := by
  refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
  · intro b
    have hfinite : volume s < ∞ :=
      (measure_mono (fun k hk => (hsub hk).1)).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure ((volume : Measure Space3).restrict s) := ⟨by simpa using hfinite⟩
    have heq : (fun k => localizedCoordinate a s k b) =
        s.indicator (fun k => screenCoordinate a k b) := by
      funext k
      by_cases hk : k ∈ s <;> simp [localizedCoordinate, hk]
    rw [heq, memLp_indicator_iff_restrict hs.nullMeasurableSet]
    refine MemLp.of_bound (measurable_screenCoordinate a b).aestronglyMeasurable (m : ℝ) ?_
    filter_upwards [ae_restrict_mem hs] with k hk
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (hsub hk).2 a) b
  · by_cases hk : k ∈ s
    · simpa [localizedCoordinate, hk] using screenCoordinate_screen a k
    · simp [localizedCoordinate, hk, Screen]

private theorem setIntegral_rectangle_eq_zero {n : ℕ} {v : Sector n}
    (hv : SymmetricSector v)
    (h : ∀ f : Fin n → Amp, (∀ j, Amplitude (f j)) → sectorInner (productSector f) v = 0)
    (a : Spins n) {s : Fin n → Set Space3} {m : Fin n → ℕ}
    (hs : ∀ j, MeasurableSet (s j)) (hsub : ∀ j, s j ⊆ coordinateCutoff (m j)) :
    ∫ k in Set.univ.pi s, v k a = 0 := by
  classical
  let f : Fin n → Amp := fun j => localizedCoordinate (a j) (s j)
  have htest := h f (fun j => localizedCoordinate_amplitude (a j) (hs j) (hsub j))
  have hk : ∀ᵐ k : Shell n ∂volume, ∀ j, k j ≠ 0 :=
    ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ => volume) j 0
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  rw [← htest]
  apply integral_congr_ae
  filter_upwards [hk, hv.2.2] with k hk hscreen
  by_cases hm : k ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hm]
    have hmem (j : Fin n) : k j ∈ s j := hm j (Set.mem_univ j)
    unfold productSector
    simp_rw [map_prod, show ∀ j b, f j (k j) b = screenCoordinate (a j) (k j) b by
      intro j b
      simp [f, localizedCoordinate, hmem j]]
    exact (sum_coordinate_products k a (v k) hk hscreen).symm
  · rw [Set.indicator_of_notMem hm]
    simp only [Set.mem_univ_pi, not_forall] at hm
    obtain ⟨j, hj⟩ := hm
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hprod : productSector f k b = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [f, localizedCoordinate, hj]
    simp [hprod]

theorem ae_zero_of_rectangles {n : ℕ} {μ : Measure (Shell n)} {g : Shell n → ℂ}
    (hg : Integrable g μ)
    (h : ∀ s : Fin n → Set Space3, (∀ j, MeasurableSet (s j)) →
      ∫ k in Set.univ.pi s, g k ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  have huniv : ∫ k, g k ∂μ = 0 := by
    simpa using h (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  suffices hall : ∀ t : Set (Shell n), MeasurableSet t → ∫ k in t, g k ∂μ = 0 from
    hg.ae_eq_zero_of_forall_setIntegral_eq_zero (fun t ht _ => hall t ht)
  intro t ht
  induction t, ht using MeasurableSpace.induction_on_inter
      (generateFrom_pi (α := fun _ : Fin n => Space3)).symm (isPiSystem_pi (α := fun _ : Fin n => Space3)) with
  | empty => simp
  | basic s hs =>
    obtain ⟨s, hs, rfl⟩ := hs
    exact h s (fun j => hs j (Set.mem_univ j))
  | compl s hs hzero =>
    simpa [hzero, huniv] using integral_add_compl hs hg
  | iUnion s hdisj hs hzero =>
    simp [integral_iUnion hs hdisj hg.integrableOn, hzero]

/-- Orthogonality to products of screen amplitudes separates every symmetric sector. -/
theorem sector_zero_of_products {n : ℕ} {v : Sector n} (hv : SymmetricSector v)
    (h : ∀ f : Fin n → Amp, (∀ j, Amplitude (f j)) → sectorInner (productSector f) v = 0) :
    v =ᵐ[volume] 0 := by
  have hloc (a : Spins n) (m : Fin n → ℕ) :
      ∀ᵐ k : Shell n ∂volume, k ∈ Set.univ.pi (fun j => coordinateCutoff (m j)) → v k a = 0 := by
    let B : Set (Shell n) := Set.univ.pi fun j => coordinateCutoff (m j)
    have hB : MeasurableSet B := MeasurableSet.univ_pi (fun j => measurable_coordinateCutoff (m j))
    have hBfinite : volume B < ∞ := by
      rw [show B = Set.univ.pi (fun j => coordinateCutoff (m j)) from rfl, volume_pi_pi]
      exact ENNReal.prod_lt_top (fun j _ =>
        (measure_mono (fun _ hk => hk.1)).trans_lt measure_closedBall_lt_top)
    have : IsFiniteMeasure ((volume : Measure (Shell n)).restrict B) := ⟨by simpa using hBfinite⟩
    apply (ae_restrict_iff' hB).1
    have hg : Integrable (fun k => v k a) ((volume : Measure (Shell n)).restrict B) :=
      ((hv.1 a).restrict B).integrable (by norm_num)
    apply ae_zero_of_rectangles hg
    intro s hs
    rw [Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
    change ∫ k in (Set.univ.pi s) ∩ (Set.univ.pi _), v k a = 0
    rw [← Set.pi_inter_distrib]
    exact setIntegral_rectangle_eq_zero hv h a
      (fun j => (hs j).inter (measurable_coordinateCutoff (m j))) (fun _ => Set.inter_subset_right)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hloc a)] with k hk
  funext a
  choose m hm using (fun j => exists_coordinateCutoff (k j))
  exact hk a m (fun j _ => hm j)

end QG.Boson
