import QG.Scalar.Fields.Slices.ADMWaitSupport
import Mathlib.Tactic.DeriveFintype

/-! Smooth background coefficients and compact bounds for their spacetime jets. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Fields

open ScalarModel

theorem contDiffOn_d4_of_isOpen {f : Function4} {S : Set Four} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (k : Index) : ContDiffOn ℝ ∞ (d4 f k) S :=
  (hf.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_jet4_of_isOpen {f : Function4} {S : Set Four} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (l : List Index) : ContDiffOn ℝ ∞ (jet4 f l) S := by
  induction l with
  | nil => exact hf
  | cons k l ih => exact contDiffOn_d4_of_isOpen hS ih k

theorem contDiffOn_connection_entries {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (a i j : Index) :
    ContDiffOn ℝ ∞ (fun p => connection g p a i j) S := by
  simp only [connection]
  refine (ContDiffOn.sum fun b _ => (inv_contDiffOn_entries hg hd a b).mul ?_).div_const 2
  exact ((contDiffOn_d4_of_isOpen hS (hg b j) i).add
    (contDiffOn_d4_of_isOpen hS (hg b i) j)).sub (contDiffOn_d4_of_isOpen hS (hg i j) b)

theorem contDiffOn_ricci_entries {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => ricci g p i j) S := by
  have hΓ := contDiffOn_connection_entries hS hg hd
  simp only [ricci, riemann, Matrix.of_apply]
  exact ContDiffOn.sum fun a _ =>
    ((contDiffOn_d4_of_isOpen hS (hΓ a j i) a).sub
      (contDiffOn_d4_of_isOpen hS (hΓ a a i) j)).add
        (ContDiffOn.sum fun k _ => ((hΓ a a k).mul (hΓ k j i)).sub ((hΓ a j k).mul (hΓ k a i)))

inductive WaitWaveCoefficient where
  | metric : Index → Index → WaitWaveCoefficient
  | inverseMetric : Index → Index → WaitWaveCoefficient
  | spatial : Axis → Axis → WaitWaveCoefficient
  | inverseSpatial : Axis → Axis → WaitWaveCoefficient
  | lapse : WaitWaveCoefficient
  | shift : Axis → WaitWaveCoefficient
  | scalar : WaitWaveCoefficient
  | connection : Index → Index → Index → WaitWaveCoefficient
  | ricci : Index → Index → WaitWaveCoefficient
  deriving Fintype

/-- The background fields from which the coupled wave coefficients are assembled. -/
def waitWaveCoefficient {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) : WaitWaveCoefficient → Function4
  | .metric a b => fun p => Canonical.waitMetric e d i p a b
  | .inverseMetric a b => fun p => (Canonical.waitMetric e d i p)⁻¹ a b
  | .spatial a b => fun p => waitSpatialMetric e d i p a b
  | .inverseSpatial a b => fun p => (waitSpatialMetric e d i p)⁻¹ a b
  | .lapse => waitLapse e d i
  | .shift a => fun p => waitShift e d i p a
  | .scalar => Canonical.waitScalar e d i
  | .connection a b k => fun p => connection (Canonical.waitMetric e d i) p a b k
  | .ricci a b => fun p => ricci (Canonical.waitMetric e d i) p a b

theorem waitWaveCoefficient_smooth {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (j : WaitWaveCoefficient) :
    ContDiffOn ℝ ∞ (waitWaveCoefficient e d i j) (interior d i ×ˢ univ) := by
  obtain ⟨J, hJ⟩ := wait_openADM e hd hi
  have hS : IsOpen (interior d i ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hsub : interior d i ×ˢ (univ : Set Space3) ⊆ J ×ˢ univ :=
    prod_mono hJ.interior_subset subset_rfl
  have hg (a b : Index) := (hJ.metric_smooth a b).mono hsub
  have hdet (p : Four) (hp : p ∈ interior d i ×ˢ univ) :
      (Canonical.waitMetric e d i p).det ≠ 0 := (wait_ADM_positive e hd hi hp.1).2.2.ne
  cases j with
  | metric a b => exact hg a b
  | inverseMetric a b => exact inv_contDiffOn_entries hg hdet a b
  | spatial a b => exact (hJ.spatial_smooth a b).mono hsub
  | inverseSpatial a b => exact wait_inverseSpatial_smooth e hd hi a b
  | lapse => exact hJ.lapse_smooth.mono hsub
  | shift a => exact (hJ.shift_smooth a).mono hsub
  | scalar => exact hJ.scalar_smooth.mono hsub
  | connection a b k => exact contDiffOn_connection_entries hS hg hdet a b k
  | ricci a b => exact contDiffOn_ricci_entries hS hg hdet a b

/-- Any finite family of smooth coefficient expressions has simultaneous bounds for all
ordered coordinate derivatives of a prescribed order on a compact subset. -/
theorem finite_jet_bound_on_compact {κ : Type*} [Fintype κ] {f : κ → Function4}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) S) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ K, ∀ i (js : Fin r → Index),
      |jet4 (f i) (List.ofFn js) p| ≤ C := by
  classical
  have hb (v : κ × (Fin r → Index)) :
      ∃ C : ℝ, ∀ p ∈ K, |jet4 (f v.1) (List.ofFn v.2) p| ≤ C := by
    have hc := (contDiffOn_jet4_of_isOpen hS (hf v.1) (List.ofFn v.2)).continuousOn
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hc.abs.mono hKS)
    exact ⟨C, fun p hp => hC (mem_image_of_mem _ hp)⟩
  choose C hC using hb
  refine ⟨∑ v, max 0 (C v), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro p hp i js
  exact ((hC (i,js) p hp).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun v _ => le_max_left 0 (C v)) (Finset.mem_univ (i,js)))

/-- Every ordered coordinate jet of the actual wave background is uniformly bounded on a
closed interior time interval and a compact spatial carrier. -/
theorem wait_waveBackground_compact_bounds {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {a b : ℝ} (hJ : Icc a b ⊆ interior d i)
    {D : Set Space3} (hD : IsCompact D) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ Icc a b ×ˢ D, ∀ j (js : Fin r → Index),
      |jet4 (waitWaveCoefficient e d i j) (List.ofFn js) p| ≤ C :=
  finite_jet_bound_on_compact (isOpen_Ioo.prod isOpen_univ) (isCompact_Icc.prod hD)
    (prod_mono hJ (subset_univ D)) (waitWaveCoefficient_smooth e hd hi) r

end QG.Scalar.Fields
