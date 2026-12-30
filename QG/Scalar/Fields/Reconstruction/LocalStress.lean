import QG.Scalar.Fields.Reconstruction.SourceCutoff
import QG.Scalar.Fields.Reconstruction.StressAssembly
import QG.Scalar.Fields.Peierls.WaitRankStress

/-! From a local stationary source action to the full slow-rank stress test. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open WaitRankStress WaitRankCutoff

variable {c : Constants} {x : Realized c}

def stressRankBall (e : Canonical.Background x) (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∑ j, (u j) ^ 2 < e.radius ^ 2}

/-- The classical local stationary problem on the common rank ball. The
action agrees with the actual canonical action along the sourced stationary
path and its first derivative gives the stationary spatial stress. -/
structure LocalStationaryStress (e : Canonical.Background x) (b : ℕ → Amp)
    (m : Metric4) (R α C : ℝ) (n : ℕ) where
  symbol : ℝ → ℝ → (Fin n → ℝ) → ℝ
  smooth : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => symbol p.1.1 p.1.2 p.2)
    ((Ioo (-α) α ×ˢ univ) ×ˢ stressRankBall e n)
  stationary : ∀ t u, xNorm 2 (combination b u) ≤ R →
    let y := combination b u
    ∃ v : ℝ → Aux, v 0 = e.lift y ∧
      (∀ r, ContinuousOn (fun a => liftMetric c y (v a) r) (Ioo (-α) α)) ∧
      ∀ a, |a| < α →
        let ma := fun r => a • m (t,r)
        Canonical.Energy.Stationary c y ma (v a) ∧
          Canonical.SmallBranch.smallAux e.stationaryBranch.auxRadius (v a) ∧
          InverseBound (Canonical.Energy.action c y ma) (v a) C ∧
          symbol a t u = Canonical.Energy.action c y ma (v a) - e.E y
  derivative : ∀ t u, xNorm 2 (combination b u) ≤ R →
    HasDerivAt (fun a => symbol a t u) ((-(1 / 2) : ℝ) * sliceStress e m (combination b u) t) 0

private theorem rankBall_open (e : Canonical.Background x) (n : ℕ) :
    IsOpen (stressRankBall e n) :=
  isOpen_lt (by fun_prop) continuous_const

private theorem rankBall_mem (e : Canonical.Background x) {b : ℕ → Amp} (hb : XBasis b)
    {n : ℕ} {u : Fin n → ℝ} (hu : xNorm 2 (combination b u) < e.radius) : u ∈ stressRankBall e n := by
  change ∑ j, (u j) ^ 2 < e.radius ^ 2
  rw [← combination_xNorm_two_sq hb]
  exact (sq_lt_sq₀ (xNorm_nonneg _ _) e.positive.1.le).mpr hu

/-- Local solutions on every rank with a common source radius and inverse
bound supply the globally smooth perturbations and their signed classical
readout limit. The extension preserves the original source derivative. -/
theorem smooth_stress_symbols_of_local (e : Canonical.Background x)
    (B : StationaryEnergy c) (hr : e.radius ≤ B.radius) (hl : e.lift = B.lift)
    (he : ReadingOrbit.OrbitStability e) {b : ℕ → Amp} (hb : XBasis b)
    {D : Set History} (hD : Canonical.GoodFamily e D) {i : ℕ} {m : Metric4}
    (hm : MetricSource m) (hi : ∀ d ∈ D, i < d.length)
    (hlocal : ∃ R, e.bound * e.small < R ∧ R < e.radius ∧ ∃ α > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ n, Nonempty (LocalStationaryStress e b m R α C n)) :
    ∃ η > (0 : ℝ), ∃ A : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
      (∀ n, SmoothStressSymbol e b D i m η (A n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ d ∈ D,
        |(∫ s in (0 : ℝ)..(waitTime d i), stressSymbolDensity e b (A n) i d s) -
          Canonical.orientedStress e m d i| < ε := by
  obtain ⟨R, hMR, hR, α, hα, C, hC, hloc⟩ := hlocal
  let ρ := (e.bound * e.small + R) / 2
  obtain ⟨χ, hχ⟩ := wait_rank_cutoff_of_radii hD hb
    (show e.bound * e.small < ρ by dsimp only [ρ]; linarith)
    (show ρ < R by dsimp only [ρ]; linarith) hR
  have hreach (d : History) (hd : d ∈ D) (s : ℝ) (hs : s ∈ uIcc 0 (waitTime d i)) :
      Canonical.segment e d i s ∈ reachedStates e D :=
    ⟨d, hd, i, hi d hd, s, hs, rfl⟩
  have hlim := reached_rank_sliceStress_uniform (B := B) e hr
    (fun y _ _ => congrFun hl y) he hD hb hm
  let η := min (α / 2) (C + 1)⁻¹
  have hη : 0 < η := lt_min (half_pos hα) (by positivity)
  classical
  let S (n : ℕ) := Classical.choice (hloc n)
  have hA (n : ℕ) : ∃ A : ℝ → ℝ → (Fin n → ℝ) → ℝ,
      SmoothStressSymbol e b D i m η A ∧
      ∀ d ∈ D, ∀ s ∈ uIcc 0 (waitTime d i),
        stressSymbolDensity e b A i d s =
          χ n (stressCoordinates e b i d s) * sliceStress e m
            (combination b (stressCoordinates (n := n) e b i d s)) s := by
    obtain ⟨hc, hs, _, hbranch, hone⟩ := hχ n
    have hv : tsupport (χ n) ⊆ stressRankBall e n := fun u hu =>
      rankBall_mem e hb ((hbranch u hu).1.trans_lt hR)
    obtain ⟨A, hpert, hAs, hAz, _, hAzero, hAder⟩ :=
      perturbation_of_local_stationary e b m D i hα hC (rankBall_open e n) hc hs hv
        (fun d hd t ht => (hone _ (hreach d hd t (uIoo_subset_uIcc_self ht))).2)
        (fun u hu => (hbranch u hu).2) (S n).symbol (S n).smooth
        (fun t u hu => (S n).stationary t u (hbranch u hu).1)
    refine ⟨A, ⟨hpert, hAs, ⟨tsupport (χ n), hc, hAz⟩, ?_⟩, ?_⟩
    · intro s
      simp only [hAzero, deriv_const]
    · intro d hd s hs
      let u := stressCoordinates (n := n) e b i d s
      have hχu : χ n u = 1 := (hone _ (hreach d hd s hs)).2.self_of_nhds
      have hus : u ∈ tsupport (χ n) := subset_tsupport _ (by change χ n u ≠ 0; rw [hχu]; exact one_ne_zero)
      change (-2 : ℝ) * deriv (fun a => A a s u) 0 = χ n u * sliceStress e m (combination b u) s
      rw [hAder, ((S n).derivative s u (hbranch u hus).1).deriv]
      ring
  choose A hA hAread using hA
  refine ⟨η, hη, A, hA, ?_⟩
  let J (d : History) (s : ℝ) := sliceStress e m (Canonical.segment e d i s) s
  have hdiff : ∀ ε > 0, ∀ᶠ n in atTop, ∀ d ∈ D, ∀ s ∈ uIcc 0 (waitTime d i),
      |stressSymbolDensity e b (A n) i d s - J d s| < ε := by
    intro ε hε
    filter_upwards [hlim ε hε] with n hn
    intro d hd s hs
    have hχu : χ n (stressCoordinates e b i d s) = 1 :=
      ((hχ n).2.2.2.2 _ (hreach d hd s hs)).2.self_of_nhds
    rw [hAread n d hd s hs, hχu, one_mul]
    exact hn _ (hreach d hd s hs) s
  have hJ (d : History) (hd : d ∈ D) :
      ContinuousOn (J d) (uIcc 0 (waitTime d i)) := by
    have hu : TendstoUniformlyOn (fun n => stressSymbolDensity e b (A n) i d) (J d)
        atTop (uIcc 0 (waitTime d i)) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hdiff ε hε] with n hn
      intro s hs
      simpa only [dist_comm, Real.dist_eq] using hn d hd s hs
    exact hu.continuousOn (Eventually.of_forall fun n => stressSymbolDensity_continuousOn e hb
      (regular_of_goodFamily e hD hd) (hi d hd) (hA n).2.1).frequently
  obtain ⟨T, hT, hbound⟩ := stress_waitTime_bounded e hD i
  intro ε hε
  let δ := ε / (T + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδT : δ * T < ε := by
    have heq : δ * (T + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [hdiff δ hδ] with n hn
  intro d hd
  let τ := waitTime d i
  let F := stressSymbolDensity e b (A n) i d
  have hF : IntervalIntegrable F volume 0 τ := (stressSymbolDensity_continuousOn e hb
    (regular_of_goodFamily e hD hd) (hi d hd) (hA n).2.1).intervalIntegrable
  have hJT : IntervalIntegrable (J d) volume 0 τ := (hJ d hd).intervalIntegrable
  have heq : (∫ s in (0 : ℝ)..τ, J d s) = Canonical.orientedStress e m d i := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact sliceStress_eq_canonical e (regular_of_goodFamily e hD hd) (hi d hd) hs m
  change |(∫ s in (0 : ℝ)..τ, F s) - Canonical.orientedStress e m d i| < ε
  rw [← heq, ← intervalIntegral.integral_sub hF hJT, ← Real.norm_eq_abs]
  have hs : ‖∫ s in (0 : ℝ)..τ, F s - J d s‖ ≤ δ * |τ| := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := τ) (f := fun s => F s - J d s) (C := δ) fun s hs => by
        rw [Real.norm_eq_abs]
        exact (hn d hd s (uIoc_subset_uIcc hs)).le
    simpa only [sub_zero] using hh
  exact hs.trans_lt ((mul_le_mul_of_nonneg_left (hbound d hd) hδ.le).trans_lt hδT)

/-- The certified stress test on a matched Hamiltonian background reduces to
the classical local stationary source problem and physical marked rms. -/
theorem stressTest_of_local_stationary (w : Field x) (e : Canonical.Background x)
    (H : HamiltonianBranch c) (hr : e.radius ≤ H.radius) (hg : e.grad = H.gradient.grad)
    (hl : e.lift = H.base.lift) (b : ℕ → Amp)
    (hfield : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f →
      ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    (hlocal : ∀ m, MetricSource m → XBasis b →
      ∃ R, e.bound * e.small < R ∧ R < e.radius ∧ ∃ α > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ n, Nonempty (LocalStationaryStress e b m R α C n)) :
    Canonical.StressTest w e b := by
  apply stressTest_of_smooth_symbols w e b hfield
  intro D hD i m hm hin hb
  exact smooth_stress_symbols_of_local e H.base (hr.trans (H.subset.trans H.gradient.subset))
    hl (ReadingOrbit.OrbitStability.ofHamiltonian e H hr hg) hb hD hm
    (fun d hd => (hin.2 d hd).1) (hlocal m hm hb)

end QG.Scalar.Fields
