import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Convex.Integral

/-! Screen relations for vector-valued columns in the exact spin-counting space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 1200000

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

/-- The tensor slot relations with coefficients in a complex vector space. -/
def ColumnScreen {E : Type*} [AddCommMonoid E] [Module ℂ E] (k : Space3)
    (f : Hel → E) : Prop :=
  (∀ i j, f (i,j) = f (j,i)) ∧ (∑ i : Axis, f (i,i)) = 0 ∧
    ∀ j : Axis, (∑ i : Axis, (k i : ℂ) • f (i,j)) = 0

theorem columnScreen_complex {k : Space3} {f : Hel → ℂ} :
    ColumnScreen k f ↔ Screen k (Sum.elim f 0) := by
  simp only [ColumnScreen, Screen, tt, Sum.elim_inl, smul_eq_mul]

namespace ColumnScreen

variable {E F : Type*} [AddCommMonoid E] [Module ℂ E]
  [AddCommMonoid F] [Module ℂ F]

theorem zero (k : Space3) : ColumnScreen k (fun _ => (0 : E)) := by
  simp [ColumnScreen]

theorem add {k : Space3} {f g : Hel → E} (hf : ColumnScreen k f)
    (hg : ColumnScreen k g) : ColumnScreen k (fun i => f i + g i) := by
  refine ⟨fun i j => congrArg₂ (· + ·) (hf.1 i j) (hg.1 i j), ?_, fun j => ?_⟩
  · simp only [Finset.sum_add_distrib, hf.2.1, hg.2.1, add_zero]
  · simp only [smul_add, Finset.sum_add_distrib, hf.2.2 j, hg.2.2 j, add_zero]

theorem smul {k : Space3} {f : Hel → E} (hf : ColumnScreen k f)
    (a : ℂ) : ColumnScreen k (fun i => a • f i) := by
  refine ⟨fun i j => congrArg (a • ·) (hf.1 i j), ?_, fun j => ?_⟩
  · rw [← Finset.smul_sum, hf.2.1, smul_zero]
  · change (∑ i : Axis, (k i : ℂ) • (a • f (i,j))) = 0
    conv_lhs => enter [2, i]; rw [smul_comm (k i : ℂ) a]
    rw [← Finset.smul_sum, hf.2.2, smul_zero]

theorem map {k : Space3} {f : Hel → E} (hf : ColumnScreen k f)
    (L : E →ₗ[ℂ] F) : ColumnScreen k (fun i => L (f i)) := by
  refine ⟨fun i j => congrArg L (hf.1 i j), ?_, fun j => ?_⟩
  · rw [← map_sum, hf.2.1, map_zero]
  · simp_rw [← map_smul]
    rw [← map_sum, hf.2.2, map_zero]

theorem conj {k : Space3} {f : Hel → ℂ} (hf : ColumnScreen k f) :
    ColumnScreen k (fun i => star (f i)) := by
  refine ⟨fun i j => congrArg star (hf.1 i j), ?_, fun j => ?_⟩
  · rw [← star_sum, hf.2.1, star_zero]
  · simp only [smul_eq_mul] at hf ⊢
    calc
      _ = ∑ i : Axis, starRingEnd ℂ ((k i : ℂ) * f (i,j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, Complex.conj_ofReal]
        rfl
      _ = 0 := by
        have hz := hf.2.2 j
        simp only [smul_eq_mul] at hz
        rw [← map_sum, hz, map_zero]

end ColumnScreen

theorem ae_all_spin {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] {μ : Measure X} [SFinite μ]
    {p : X × I → Prop} (h : ∀ᵐ x ∂μ.prod Measure.count, p x) :
    ∀ᵐ x ∂μ, ∀ i, p (x,i) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hx => Measure.ae_count_iff.mp hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isClosed_columnScreen (k : Space3) : IsClosed {f : Hel → E | ColumnScreen k f} := by
  simp only [ColumnScreen, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
    (IsClosed.inter ?_ (isClosed_iInter fun j => ?_))
  all_goals apply isClosed_eq <;> fun_prop

/-- The closed space of incident-screened columns on the physical angular measure. -/
def screenedAngularColumns (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Submodule ℂ (Lp E 2 angularPhase) where
  carrier := {f | ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => f (u,i))}
  zero_mem' := by
    filter_upwards [ae_all_spin (Lp.coeFn_zero E 2 angularPhase)] with u hu
    change ColumnScreen u.val (fun i => (0 : Lp E 2 angularPhase) (u,i))
    simpa only [hu, Pi.zero_apply] using ColumnScreen.zero (E := E) u.val
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, ae_all_spin (Lp.coeFn_add f g)] with u hu hv hfg
    change ColumnScreen u.val (fun i => (f+g) (u,i))
    simp only [hfg, Pi.add_apply]
    exact hu.add hv
  smul_mem' := by
    intro a f hf
    filter_upwards [hf, ae_all_spin (Lp.coeFn_smul a f)] with u hu h
    change ColumnScreen u.val (fun i => (a • f) (u,i))
    simp only [h, Pi.smul_apply]
    exact hu.smul a

theorem mem_screenedAngularColumns {f : Lp E 2 angularPhase} :
    f ∈ screenedAngularColumns E ↔ ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => f (u,i)) := Iff.rfl

theorem isClosed_screenedAngularColumns :
    IsClosed (screenedAngularColumns E : Set (Lp E 2 angularPhase)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have h (n : ℕ) : ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => f (s n) (u,i)) := hf (s n)
  change ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => g (u,i))
  filter_upwards [ae_all_spin hs, ae_all_iff.mpr h] with u hu hscreen
  exact (isClosed_columnScreen u.val).mem_of_tendsto
    (tendsto_pi_nhds.mpr hu) (Eventually.of_forall hscreen)

/-- Passage of the finite scalar relations into classes on a single outgoing measure. -/
theorem columnScreen_lp_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : Space3} {f : Hel → Lp ℂ 2 μ}
    (h : ∀ᵐ x ∂μ, ColumnScreen k (fun i => f i x)) : ColumnScreen k f := by
  refine ⟨fun i j => Lp.ext (h.mono fun _ hx => hx.1 i j), ?_, fun j => ?_⟩
  · apply Lp.ext
    filter_upwards [h, Lp.coeFn_finsetSum Finset.univ (fun i : Axis => f (i,i)),
      Lp.coeFn_zero ℂ 2 μ] with x hx hs hz
    rw [hs, hz, Pi.zero_apply, Finset.sum_apply]
    exact hx.2.1
  · apply Lp.ext
    filter_upwards [h, Lp.coeFn_finsetSum Finset.univ (fun i : Axis => (k i : ℂ) • f (i,j)),
      Lp.coeFn_zero ℂ 2 μ, ae_all_iff.mpr (fun i : Axis => Lp.coeFn_smul (k i : ℂ) (f (i,j)))]
      with x hx hs hz hsmul
    rw [hs, hz, Pi.zero_apply, Finset.sum_apply]
    simp only [hsmul, Pi.smul_apply]
    exact hx.2.2 j

end QG.Scalar.Scattering
