import QG.Scalar.Geometry.Flow.KernelInduction
import QG.Scalar.Geometry.Flow.FlowDirection
import QG.Scalar.Geometry.Flow.SmoothFamilies

/-! Bootstrap the actual solved family and its two-date tangent together. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {F : EinsteinFlow c} {d K δ T : ℝ}

/-- On a fixed signed slab, each bootstrap uses the linearized dynamics
at the preceding order; the slab and its size and time margin are independent of the order. -/
theorem family_smooth_on (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT₀ : 0 < T) (hT : 4 * T < F.time / δ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {x : P → Amp} {O : Set P}
    (hO : IsOpen O) (hx : F.KernelDomain x O δ T)
    (hs : TangentBuffer.SmoothFamily x O)
    (hC : ∀ m, ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
      (O ×ˢ Ioo (-T) T)) :
    ∀ m, ContDiffOn ℝ ∞ (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
      (O ×ˢ Ioo (-T) T) := by
  let J := Ioo (-T) T
  let U := O ×ˢ J
  let y (q : P × ℝ) := F.flow (x q.1) q.2
  have hU : IsOpen U := hO.prod isOpen_Ioo
  have htime : T < F.time / δ := by linarith
  have hzero : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hT₀, hT₀⟩
  have hsol (p : P) (hp : p ∈ O) := W.interval hδ (hx p hp).1 (hx p hp).2.1
  have hy (q : P × ℝ) (hq : q ∈ U) : inBall F.gradient.radius (y q) ∧ SmoothEnergy (y q) := by
    obtain ⟨hb,hS,_⟩ := (hsol q.1 hq.1).solved.2 q.2 (abs_le.mp ((abs_lt.mpr hq.2).trans htime).le)
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hS⟩
  have hfinite (n : ℕ) : ∀ m, ContDiffOn ℝ n (coordinates m ∘ y) U := by
    induction n with
    | zero =>
      intro m
      exact (hC m).of_le (by simp)
    | succ n ih =>
      intro m
      have hvel : ContDiffOn ℝ n (fun q => coordinates m (vectorField (F.gradient.grad (y q)))) U := by
        apply (scaleHamiltonian.contDiff.comp_contDiffOn
          (F.gradient.contDiffOn_grad hy ih (m+1))).congr
        intro q hq
        exact coordinates_vectorField (F.gradient.grad_smoothEnergy (hy q hq).1 (hy q hq).2 (m+1))
      apply contDiffOn_prod_of_directions hU (n := n) (f := coordinates m ∘ y) ?_
        ⟨_,hvel,fun q hq => solves_coordinates_hasDerivAt (hsol q.1 hq.1).solved m q.2
          (abs_le.mp ((abs_lt.mpr hq.2).trans htime).le)⟩
      intro e
      obtain ⟨a,ha,ca,hda⟩ := scale_direction hO hs.1
        (fun j => (hs.2 j).of_le (by simp : ((n+1 : ℕ) : ℕ∞ω) ≤ ∞)) e
      let D (q : P × ℝ) := coordinates m (F.tangent (x q.1) (a q.1) q.2)
      have cD : ContDiffOn ℝ n D U := by
        have hX : F.KernelDomain (fun q : P × ℝ => x q.1) U δ T :=
          fun _ hq => hx _ hq.1
        have cX (j : ℕ) : ContDiffOn ℝ n (fun q : (P × ℝ) × ℝ =>
            coordinates j (F.flow (x q.1.1) q.2)) (U ×ˢ J) :=
          (ih j).comp (f := fun q : (P × ℝ) × ℝ => (q.1.1,q.2)) (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun _ hq => ⟨hq.1.1,hq.2⟩)
        have h := KernelRegular.moving (W.kernel_regular hδ hT n) hU hX (fun q hq => ha q.1 hq.1) cX
          (fun j => (ca j).comp (f := Prod.fst) contDiffOn_fst (fun _ hq => hq.1))
          (s := fun _ => 0) (t := Prod.snd) contDiffOn_const contDiffOn_snd
          (fun _ _ => hzero) (fun _ hq => hq.2) m
        apply h.congr
        intro q hq
        have H := hsol q.1 hq.1
        have H₀ := W.at_date hδ (hx _ hq.1).1 (hx _ hq.1).2.1 hT (hx _ hq.1).2.2
          (show |(0 : ℝ)| ≤ T by simpa only [abs_zero] using hT₀.le)
        have hb := ((abs_lt.mpr hq.2).trans htime).le
        have hA := ha _ hq.1
        have hrestart := H.compose (a := 0) (b := q.2) H₀ (by simpa only [abs_zero,zero_add] using hb)
          hb EventuallyEq.rfl hA (H.initial _ hA) hA
        simp only [zero_add] at hrestart
        change coordinates m (F.tangent (x q.1) (a q.1) q.2) =
          coordinates m (F.tangent (F.flow (x q.1) 0) (a q.1) (q.2-0))
        rw [sub_zero]
        exact SmallBranch.coordinates_congr ((H.equation _ hA _ hb).1 m) ((H₀.equation _ hA _ hb).1 m) hrestart
      refine ⟨D,cD,fun q hq => ?_⟩
      exact W.family_direction hδ htime hO (fun p hp => ⟨(hx p hp).1,(hx p hp).2.1⟩)
        ha hC e hda q.1 hq.1 q.2 (abs_lt.mpr hq.2) m
  intro m
  exact contDiffOn_infty.mpr (fun n => hfinite n m)

/-- The kernel of the same solved family is jointly smooth in the
parameter, source date, and target date on the common open slab. -/
theorem kernel_smooth_family_on (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT₀ : 0 < T) (hT : 4 * T < F.time / δ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {x v : P → Amp} {O : Set P} (hO : IsOpen O) (hx : F.KernelDomain x O δ T)
    (hs : TangentBuffer.SmoothFamily x O) (hv : TangentBuffer.SmoothFamily v O)
    (hC : ∀ m, ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
      (O ×ˢ Ioo (-T) T)) (m : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : P × (ℝ × ℝ) => coordinates m (F.tangent (F.flow (x q.1) q.2.1) (v q.1) (q.2.2-q.2.1)))
      (O ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T)) := by
  have hsmooth := W.family_smooth_on hδ hT₀ hT hO hx hs hC
  apply contDiffOn_infty.mpr
  intro n
  have H : F.KernelRegular δ T n := W.kernel_regular hδ hT n
  exact H hO hx hv.1 (fun j => contDiffOn_infty.mp (hsmooth j) n)
    (fun j => contDiffOn_infty.mp (hv.2 j) n) m

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

variable {c : Constants} (F : EinsteinFlow c)

/-- The untruncated flow is jointly smooth on a common neighborhood
and a signed slab strictly larger than the stated size-dependent interval. -/
theorem family_smooth_buffered_below {cap : ℝ} (hcap : 0 < cap) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {x : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily x O → xNorm 6 (x p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.ball p ρ ⊆ O ∧ ∃ T > τ / δ, ∃ ε > δ,
          ε ∈ Ioc 0 cap ∧ T ≤ F.time / ε ∧
          (∀ q ∈ Metric.ball p ρ, SmoothEnergy (x q) ∧ xNorm 6 (x q) ≤ ε ∧
            solves F.radius F.gradient.grad (x q) (F.flow (x q)) T) ∧
          (∀ m, ContDiffOn ℝ ∞ (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
            (Metric.ball p ρ ×ˢ Ioo (-T) T)) ∧
          ∀ {v : P → Amp}, TangentBuffer.SmoothFamily v (Metric.ball p ρ) → ∀ m,
            ContDiffOn ℝ ∞ (fun q : P × (ℝ × ℝ) =>
              coordinates m (F.tangent (F.flow (x q.1) q.2.1) (v q.1) (q.2.2-q.2.1)))
              (Metric.ball p ρ ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T)) := by
  obtain ⟨D,K,W⟩ := F.tangent_window
  obtain ⟨D₁,hD₁,hD₁F,hC⟩ := F.family_c1
  have hg : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hg₀ := zero_lt_one.trans_le hg
  let d := min D₁ (min D cap / (2 * F.growth))
  let τ := F.time / (32 * F.growth)
  have hτ : 0 < τ := div_pos F.sizes.2.1 (mul_pos (by norm_num) hg₀)
  have hd := lt_min hD₁ (div_pos (lt_min W.positive hcap) (mul_pos zero_lt_two hg₀))
  refine ⟨d,hd,(min_le_left _ _).trans hD₁F,τ,hτ,div_le_self F.sizes.2.1.le (by linarith),?_⟩
  intro P _ _ _ x O p δ hO hp hx hsize hδ
  obtain ⟨ρ,hρ,hsub,S,hS,hdata,cx⟩ :=
    hC hO hp hx hsize ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  let ε := F.growth * (2 * δ)
  let T := F.time / ε / 8
  have hδε : 2 * δ ≤ ε := le_mul_of_one_le_left (mul_nonneg zero_le_two hδ.1.le) hg
  have hε₀ : ε ∈ Ioc 0 (min D cap) := by
    refine ⟨mul_pos hg₀ (mul_pos zero_lt_two hδ.1),?_⟩
    have hle := (le_div_iff₀ (mul_pos zero_lt_two hg₀)).mp (hδ.2.trans (min_le_right _ _))
    change F.growth * (2 * δ) ≤ min D cap
    calc
      F.growth * (2 * δ) = δ * (2 * F.growth) := by ring
      _ ≤ min D cap := hle
  have hε : ε ∈ Ioc 0 D := ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hTτ : τ / δ < T := by
    have he : T = 2 * (τ / δ) := by dsimp only [T, ε, τ]; field_simp [hg₀.ne', hδ.1.ne']; ring
    rw [he]
    linarith [div_pos hτ hδ.1]
  have hT₀ : 0 < T := (div_pos hτ hδ.1).trans hTτ
  have hT' : 4 * T < F.time / ε := by dsimp only [T]; linarith [div_pos F.sizes.2.1 hε.1]
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) := ⟨mul_pos zero_lt_two hδ.1,
    mul_le_mul_of_nonneg_left (hδ.2.trans ((min_le_left _ _).trans hD₁F)) zero_le_two⟩
  have hTδ : T ≤ F.time / (2 * δ) := by
    exact (div_le_self (div_nonneg F.sizes.2.1.le hε.1.le) (by norm_num : (1 : ℝ) ≤ 8)).trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hδ₂.1 hδε)
  have hTS : T ≤ S := hTδ.trans ((div_le_div_of_nonneg_left F.sizes.2.1.le hδ.1
    (by linarith [hδ.1])).trans hS.le)
  have hTL : T ≤ 4 * F.time / (2 * δ) := hTδ.trans
    (div_le_div_of_nonneg_right (by linarith [F.sizes.2.1]) hδ₂.1.le)
  have hDomain : F.KernelDomain x (Metric.ball p ρ) ε T := by
    intro q hq
    have hqS := hx.1 q (hsub hq)
    have hqsize := (hdata q hq).1
    exact ⟨hqS,hqsize.trans hδε,fun u hu => (F.solved (x q) hqS (2 * δ) hqsize hδ₂).2 u (hu.trans hTL)⟩
  have hTF : T ≤ F.time / ε :=
    div_le_self (div_nonneg F.sizes.2.1.le hε.1.le) (by norm_num)
  refine ⟨ρ,hρ,hsub,T,hTτ,ε,(by linarith [hδ.1]),⟨hε₀.1,hε₀.2.trans (min_le_right _ _)⟩,hTF,?_ ,?_⟩
  · intro q hq
    have h := (hdata q hq).2
    exact ⟨(hDomain q hq).1,(hDomain q hq).2.1,h.1,
      fun t ht => h.2 t (Icc_subset_Icc (neg_le_neg hTS) hTS ht)⟩
  · have hx' : TangentBuffer.SmoothFamily x (Metric.ball p ρ) :=
      ⟨fun q hq => hx.1 q (hsub hq),fun m => (hx.2 m).mono hsub⟩
    have cx' (m : ℕ) : ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
        (Metric.ball p ρ ×ˢ Ioo (-T) T) :=
      (cx m).mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hTS) hTS))
    exact ⟨W.family_smooth_on hε hT₀ hT' Metric.isOpen_ball hDomain hx' cx',
      fun hv m => W.kernel_smooth_family_on hε hT₀ hT' Metric.isOpen_ball hDomain hx' hv cx' m⟩

theorem family_smooth_buffered :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {x : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily x O → xNorm 6 (x p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.ball p ρ ⊆ O ∧ ∃ T > τ / δ, ∃ ε > δ,
          ε ∈ Ioc 0 F.size ∧ T ≤ F.time / ε ∧
          (∀ q ∈ Metric.ball p ρ, SmoothEnergy (x q) ∧ xNorm 6 (x q) ≤ ε ∧
            solves F.radius F.gradient.grad (x q) (F.flow (x q)) T) ∧
          (∀ m, ContDiffOn ℝ ∞ (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
            (Metric.ball p ρ ×ˢ Ioo (-T) T)) ∧
          ∀ {v : P → Amp}, TangentBuffer.SmoothFamily v (Metric.ball p ρ) → ∀ m,
            ContDiffOn ℝ ∞ (fun q : P × (ℝ × ℝ) =>
              coordinates m (F.tangent (F.flow (x q.1) q.2.1) (v q.1) (q.2.2-q.2.1)))
              (Metric.ball p ρ ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T)) :=
  F.family_smooth_buffered_below F.sizes.1

/-- The selected nonlinear flow and its two-date tangent are jointly smooth
for every smooth finite-dimensional input family on a common open slab. -/
theorem family_smooth :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {x : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily x O → xNorm 6 (x p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.ball p ρ ⊆ O ∧ ∃ T > τ / δ, ∃ ε > δ,
          (∀ q ∈ Metric.ball p ρ, SmoothEnergy (x q) ∧ xNorm 6 (x q) ≤ ε ∧
            solves F.radius F.gradient.grad (x q) (F.flow (x q)) T) ∧
          (∀ m, ContDiffOn ℝ ∞ (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
            (Metric.ball p ρ ×ˢ Ioo (-T) T)) ∧
          ∀ {v : P → Amp}, TangentBuffer.SmoothFamily v (Metric.ball p ρ) → ∀ m,
            ContDiffOn ℝ ∞ (fun q : P × (ℝ × ℝ) =>
              coordinates m (F.tangent (F.flow (x q.1) q.2.1) (v q.1) (q.2.2-q.2.1)))
              (Metric.ball p ρ ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T)) := by
  obtain ⟨d,hd,hdF,τ,hτ,hτF,h⟩ := F.family_smooth_buffered
  refine ⟨d,hd,hdF,τ,hτ,hτF,?_⟩
  intro P _ _ _ x O p δ hO hp hx hs hδ
  obtain ⟨ρ,hρ,hsub,T,hT,ε,hε,_,_,he,hf,hk⟩ := h hO hp hx hs hδ
  exact ⟨ρ,hρ,hsub,T,hT,ε,hε,he,hf,hk⟩

end QG.Scalar.Geometry.EinsteinFlow
