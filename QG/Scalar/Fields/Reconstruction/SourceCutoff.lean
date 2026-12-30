import QG.Scalar.Fields.Reconstruction.SourceFlight
import QG.Scalar.Fields.Reconstruction.VacuumSourceBranch
import QG.Scalar.Fields.Peierls.WaitRankCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth extension of the local stationary action symbol at each rank. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet VacuumSourceBranch

variable {c : Constants} {x : Realized c} {n : ℕ}

private theorem smooth_cutoff_symbol {α : ℝ} (β : ContDiffBump (0 : ℝ))
    (hβα : β.rOut < α) {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχV : tsupport χ ⊆ V)
    (S : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hS : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => S p.1.1 p.1.2 p.2)
      ((Ioo (-α) α ×ˢ univ) ×ˢ V)) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) =>
      β p.1.1 * (χ p.2 * S p.1.1 p.1.2 p.2)) := by
  let Ω := (Ioo (-α) α ×ˢ (univ : Set ℝ)) ×ˢ V
  let K := (Metric.closedBall (0 : ℝ) β.rOut ×ˢ (univ : Set ℝ)) ×ˢ tsupport χ
  let F := fun p : (ℝ × ℝ) × (Fin n → ℝ) => β p.1.1 * (χ p.2 * S p.1.1 p.1.2 p.2)
  have hΩ : IsOpen Ω := (isOpen_Ioo.prod isOpen_univ).prod hV
  have hK : IsClosed K := (Metric.isClosed_closedBall.prod isClosed_univ).prod (isClosed_tsupport χ)
  have hsub : K ⊆ Ω := by
    intro p hp
    have h := Metric.mem_closedBall.mp hp.1.1
    rw [Real.dist_eq, sub_zero] at h
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    exact ⟨⟨⟨(neg_lt_neg hβα).trans_le hlo, hhi.trans_lt hβα⟩, mem_univ _⟩, hχV hp.2⟩
  have hF : ContDiffOn ℝ ∞ F Ω :=
    (β.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffOn.mul
      ((hχ.comp contDiff_snd).contDiffOn.mul hS)
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ Ω
  · exact hF.contDiffAt (hΩ.mem_nhds hp)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds (show p ∉ K from fun h => hp (hsub h))] with q hq
    by_cases ht : q.1.1 ∈ Metric.closedBall (0 : ℝ) β.rOut
    · have hqu : q.2 ∉ tsupport χ := fun h => hq ⟨⟨ht, mem_univ _⟩, h⟩
      have hz : χ q.2 = 0 := notMem_tsupport_iff_eventuallyEq.mp hqu |>.self_of_nhds
      simp [hz]
    · have hz := β.zero_of_le_dist (not_le.mp (fun h => ht (Metric.mem_closedBall.mpr h))).le
      simp [hz]

/-- At vacuum the metric source has no scalar contribution to any auxiliary
test plane. A sourced stationary solution therefore solves the unsourced
equations on the same Dirichlet class. -/
theorem vacuum_stationary_of_sourced {m : Space3 → Tensor} {a : Aux}
    (h : Canonical.Energy.Stationary c 0 m a) : Canonical.Energy.Stationary c 0 0 a := by
  have hfin (v : Aux) : Canonical.Energy.finite c 0 m v ↔ Canonical.Energy.finite c 0 0 v := by
    simp [Canonical.Energy.finite, vacuum_source_zero]
  refine ⟨h.regular, h.dirichlet, fun r => ?_, (hfin a).mp h.defined, ?_, ?_⟩
  · obtain ⟨hh, hN, _, _⟩ := h.margins r
    exact ⟨hh, hN, zeroSource_margins hh hN⟩
  · intro v hv
    simpa only [vacuum_action_source c m] using h.critical v hv
  · intro v w hv hw
    obtain ⟨hf, hd⟩ := h.planes v w hv hw
    exact ⟨hf.mono (fun _ ht => (hfin _).mp ht),
      by simpa only [Function.comp_def, vacuum_action_source c m] using hd⟩

/-- A smooth local stationary action path on the support of a branch cutoff
gives a globally smooth certified perturbation symbol. The inner source-amplitude
cutoff is identically one near zero, preserving the original first derivative. -/
theorem perturbation_of_local_stationary (e : Canonical.Background x) (b : ℕ → Amp)
    (m : Metric4) (D : Set History) (i : ℕ) {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) {χ : (Fin n → ℝ) → ℝ}
    (hχ : HasCompactSupport χ) (hχs : ContDiff ℝ ∞ χ) (hχV : tsupport χ ⊆ V)
    (hone : ∀ d ∈ D, ∀ t ∈ interior d i, ∀ᶠ u in 𝓝 (fun j : Fin n =>
      ell c (coordinate c b j) (Canonical.segment e d i t)), χ u = 1)
    (hbranch : ∀ u ∈ tsupport χ, Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b u))
    (S : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hS : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => S p.1.1 p.1.2 p.2)
      ((Ioo (-α) α ×ˢ univ) ×ˢ V))
    (hstat : ∀ t u, u ∈ tsupport χ →
      let y := combination b u
      ∃ v : ℝ → Aux, v 0 = e.lift y ∧
        (∀ r, ContinuousOn (fun a => liftMetric c y (v a) r) (Ioo (-α) α)) ∧
        ∀ a, |a| < α →
          let ma := fun r => a • m (t,r)
          Canonical.Energy.Stationary c y ma (v a) ∧
            Canonical.SmallBranch.smallAux e.stationaryBranch.auxRadius (v a) ∧
            InverseBound (Canonical.Energy.action c y ma) (v a) C ∧
            S a t u = Canonical.Energy.action c y ma (v a) - e.E y) :
    ∃ A : ℝ → ℝ → (Fin n → ℝ) → ℝ,
      Canonical.Perturbation e b m D i (min (α / 2) (C + 1)⁻¹) A ∧
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => A p.1.1 p.1.2 p.2) ∧
      (∀ a t u, u ∉ tsupport χ → A a t u = 0) ∧ (∀ t u, A 0 t u = 0) ∧
      (∀ a t, A a t 0 = 0) ∧
      ∀ t u, deriv (fun a => A a t u) 0 = χ u * deriv (fun a => S a t u) 0 := by
  let η := min (α / 2) (C + 1)⁻¹
  have hC₁ : 0 < C + 1 := by linarith
  have hη : 0 < η := lt_min (half_pos hα) (inv_pos.mpr hC₁)
  have hηα : η < α := (min_le_left _ _).trans_lt (half_lt_self hα)
  have hCη : C ≤ η⁻¹ := calc
    C ≤ C + 1 := le_add_of_nonneg_right zero_le_one
    _ = ((C + 1)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ η⁻¹ := inv_anti₀ hη (min_le_right _ _)
  let β : ContDiffBump (0 : ℝ) := ⟨η, (η + α) / 2, hη, by linarith⟩
  let A (a t : ℝ) (u : Fin n → ℝ) := β a * (χ u * S a t u)
  have hAcut (a t : ℝ) (u : Fin n → ℝ) (ha : |a| < η) : A a t u = χ u * S a t u := by
    have hβ := β.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ha.le)
    simp only [A, hβ, one_mul]
  have hχ0 (u : Fin n → ℝ) (hu : u ∉ tsupport χ) : χ u = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hu |>.self_of_nhds
  have hA0 (t : ℝ) (u : Fin n → ℝ) : A 0 t u = 0 := by
    by_cases hu : χ u = 0
    · simp [A, hu]
    · have hus : u ∈ tsupport χ := subset_tsupport χ hu
      obtain ⟨v, hv₀, _, hv⟩ := hstat t u hus
      have hS0 := (hv 0 (by simpa only [abs_zero] using hα)).2.2.2
      have hE := (e.constrained _ (hbranch u hus).ball (hbranch u hus).smooth).2.2.1
      rw [hAcut 0 t u (by simpa only [abs_zero] using hη), hS0, hv₀, hE]
      rw [show (fun r : Space3 => (0 : ℝ) • m (t,r)) = 0 by ext r j k; simp]
      simp
  have hAzero (a t : ℝ) : A a t 0 = 0 := by
    by_cases hχzero : χ 0 = 0
    · simp [A, hχzero]
    by_cases ha : |a| < α
    · have hcomb : combination b (0 : Fin n → ℝ) = 0 := by simp [combination]
      have hus : (0 : Fin n → ℝ) ∈ tsupport χ := subset_tsupport χ hχzero
      have hB := hbranch 0 hus
      rw [hcomb] at hB
      obtain ⟨v, _, _, hv⟩ := hstat t 0 hus
      obtain ⟨hs, hsmall, _, hval⟩ := hv a ha
      rw [hcomb] at hs hval
      have he := e.stationaryBranch.unique 0 hB.ball hB.smooth _ (vacuum_stationary_of_sourced hs) hsmall
      have hE := (e.constrained _ hB.ball hB.smooth).2.2.1
      simp only [hval, vacuum_action_source, he, hE, sub_self, mul_zero, A]
    · have hβ : β a = 0 := β.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact le_trans (by change (η + α) / 2 ≤ α; linarith) (le_of_not_gt ha))
      simp [A, hβ]
  refine ⟨A, ?_, smooth_cutoff_symbol β (by change (η + α) / 2 < α; linarith)
    hV hχs hχV S hS, fun a t u hu => by simp [A, hχ0 u hu], hA0, hAzero, ?_⟩
  · refine ⟨χ, hχ, fun k => hχs.of_le (by simp), hone, fun t u => ⟨?_, ?_⟩⟩
    · intro hu a
      simp [A, hu]
    · intro hu
      have hus : u ∈ tsupport χ := subset_tsupport χ hu
      obtain ⟨v, hv₀, hvc, hv⟩ := hstat t u hus
      refine ⟨hbranch u hus, v, hv₀, fun r => (hvc r).mono ?_, ?_⟩
      · exact Ioo_subset_Ioo (neg_le_neg hηα.le) hηα.le
      · intro a ha
        obtain ⟨hs, hsmall, hInv, hSval⟩ := hv a (ha.trans hηα)
        exact ⟨hs, hsmall, inverseBound_mono hInv hCη, (hAcut a t u ha).trans (congrArg _ hSval)⟩
  · intro t u
    have heq : (fun a => A a t u) =ᶠ[𝓝 (0 : ℝ)] fun a => χ u * S a t u := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with a ha
      exact hAcut a t u (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha)
    rw [heq.deriv_eq, deriv_const_mul_field]

end QG.Scalar.Fields
