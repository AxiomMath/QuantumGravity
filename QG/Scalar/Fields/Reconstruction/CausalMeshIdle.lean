import QG.Scalar.Fields.Reconstruction.CausalMeshPhase
import QG.Cutoffs.Trial

/-! From the fixed-node ordered expectations and the signed Peierls identity
 to the actual reachable causal phase test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson

variable {c : Constants} {x : Realized c}

/-- The four physical blocks at fixed resolution. -/
def meshCommutator (w : Field x) (d : History) (i : ℕ) (L : ℝ)
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp) : Op x.H :=
  palindrome w d i L P a * palindrome w d i L P b *
    palindrome w d i L P (-a) * palindrome w d i L P (-b)

private theorem product_preserves_norm {H : Hilbert} (s : List (Op H))
    (hs : ∀ A ∈ s, ∀ v : H.E, ‖A v‖ = ‖v‖) (v : H.E) : ‖s.prod v‖ = ‖v‖ := by
  induction s generalizing v with
  | nil => rfl
  | cons A s ih =>
    rw [List.prod_cons, mul_apply_eq_comp, hs A (List.mem_cons_self ..)]
    exact ih (fun B hB => hs B (List.mem_cons_of_mem A hB)) v

private theorem returned_preserves_norm (w : Field x) (L : ℝ) (h : History)
    (f : Amp) (v : x.H.E) : ‖returned w L h f v‖ = ‖v‖ := by
  change ‖(run w L h).symm (w.W f (run w L h v))‖ = ‖v‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

private theorem incidentWord_norm (w : Field x) (L : ℝ) (s : List (History × Amp)) :
    ‖incidentWord w L s‖ = 1 := by
  refine (product_preserves_norm _ ?_ _).trans (QG.Cutoffs.vacuumNorm x.D)
  intro A hA v
  obtain ⟨⟨d, f⟩, _, rfl⟩ := List.mem_map.mp hA
  change ‖cis (-L * Zmean w L d f) • (returned w L d (dilate L f) v)‖ = ‖v‖
  rw [norm_smul, show ‖cis (-L * Zmean w L d f)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    one_mul, returned_preserves_norm]

private theorem palindrome_preserves_norm (w : Field x) (d : History) (i : ℕ) (L : ℝ)
    (P : ScalarModel.Partition (interior d i)) (a : Fin P.n → Amp) (v : x.H.E) :
    ‖palindrome w d i L P a v‖ = ‖v‖ := by
  let s := List.ofFn fun j : Fin P.n =>
    returned w L (atDate d i (P.node j)) (dilate L ((P.width j / 2) • a j))
  have hs (A : Op x.H) (hA : A ∈ s) (u : x.H.E) : ‖A u‖ = ‖u‖ := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
    exact returned_preserves_norm ..
  change ‖s.prod (s.reverse.prod v)‖ = ‖v‖
  rw [product_preserves_norm s hs, product_preserves_norm s.reverse (by simpa only [List.mem_reverse] using hs)]

private theorem meshCommutator_preserves_norm (w : Field x) (d : History) (i : ℕ) (L : ℝ)
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp) (v : x.H.E) :
    ‖meshCommutator w d i L P a b v‖ = ‖v‖ := by
  simp only [meshCommutator, mul_apply_eq_comp, palindrome_preserves_norm]

private theorem norm_lift_from_expectation {H : Hilbert}
    {A : Op H} {v : H.E} {z : ℂ} {η : ℝ} (hv : ‖v‖ = 1) (hA : ‖A v‖ = 1)
    (hz : ‖z‖ = 1) (hη : 0 < η) (he : ‖ev v A - z‖ < η ^ 2 / 2) :
    ‖A v - z • v‖ < η := by
  have he' : -(η ^ 2 / 2) < (conj z * (ev v A - z)).re := by
    have h := Complex.abs_re_le_norm (conj z * (ev v A - z))
    rw [norm_mul, Complex.norm_conj, hz, one_mul] at h
    exact (neg_lt_neg (h.trans_lt he)).trans_le (neg_abs_le _)
  have hz' : conj z * z = 1 := by
    simp [mul_comm, Complex.mul_conj', hz]
  rw [mul_sub, hz', Complex.sub_re, Complex.one_re] at he'
  have hsq := norm_sub_sq (𝕜 := ℂ) (z • v) (A v)
  rw [norm_sub_rev, hA, norm_smul, hv, hz, mul_one, inner_smul_left] at hsq
  change ‖A v - z • v‖ ^ 2 = 1 ^ 2 - 2 * (conj z * ev v A).re + 1 ^ 2 at hsq
  exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp (by linarith)

/-- Apply the fixed-node vacuum expectation to the conjugated incident word.
The ordered expectation is a physical input at each fixed list; the norm
conclusion follows from isometry and the unit modulus of the Weyl phase. -/
theorem meshCommutator_incident_limit (w : Field x) (d : History) (i : ℕ)
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (s : List (History × Amp)) (θ : ℝ)
    (hordered : Tendsto (fun L : ℝ => ev (incidentWord w L s)
      (meshCommutator w d i L P a b)) atTop (𝓝 (cis θ))) :
    ∀ η > 0, ∀ᶠ L : ℝ in atTop,
      ‖meshCommutator w d i L P a b (incidentWord w L s) - cis θ • incidentWord w L s‖ < η := by
  intro η hη
  filter_upwards [Metric.tendsto_nhds.mp hordered (η ^ 2 / 2) (by positivity)] with L hL
  have hv := incidentWord_norm w L s
  exact norm_lift_from_expectation hv ((meshCommutator_preserves_norm ..).trans hv)
    (Complex.norm_exp_I_mul_ofReal _) hη (by simpa only [dist_eq_norm] using hL)

/-- Conditional C2 reduction. The fixed-node ordered expectations concern the
actual four blocks on the actual incident word. The signed Peierls pairing
identifies the limiting parameter with the retarded-minus-advanced source
pairing when that classical result is supplied. -/
theorem phaseTest_of_mesh_ordered (w : Field x) (d : History) (i : ℕ) (R : ℝ → Tangent)
    {f g : ℝ → Amp} {p : ℝ}
    (hf : ContinuousOn (fun t => ampLp ((R t).inverse (f t))) (uIcc 0 (waitTime d i)))
    (hg : ContinuousOn (fun t => ampLp ((R t).inverse (g t))) (uIcc 0 (waitTime d i)))
    (hpeierls : p = 2 * c.hbar * (⟪∫ t in 0..waitTime d i, ampLp ((R t).inverse (f t)),
      ∫ t in 0..waitTime d i, ampLp ((R t).inverse (g t))⟫_ℂ).im)
    (hordered : ∀ (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp),
      (∀ j, Annular (a j)) → (∀ j, Annular (b j)) →
      ∀ s : List (History × Amp), (∀ α ∈ s, Mark d α.1 ∧ Probe c α.2) →
      Tendsto (fun L : ℝ => ev (incidentWord w L s) (meshCommutator w d i L P a b)) atTop
        (𝓝 (causalWeylPhase (ampLp (transportedWaitSum P R a))
          (ampLp (transportedWaitSum P R b))))) :
    PhaseTest w d i f g p := by
  apply phaseTest_of_incidentWords
  intro s hs η hη
  have hphase : causalWeylPhase
      (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t)))
      (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (g t))) =
      cis (-p / c.hbar) := by
    rw [causalWeylPhase_chronological, causalWeylPhase, hpeierls]
    congr 1
    field_simp [c.quantum.ne']
  obtain ⟨δ, hδ, h⟩ := causalWeylPhase_nested_limit d i R hf hg (half_pos hη)
  refine ⟨δ, hδ, fun P hP a b ha hb => ?_⟩
  filter_upwards [h P hP a b ha hb] with n hn
  rw [hphase] at hn
  let z := causalWeylPhase (ampLp (transportedWaitSum P R (a n)))
    (ampLp (transportedWaitSum P R (b n)))
  have hL := meshCommutator_incident_limit w d i P (a n) (b n) s _
    (hordered P (a n) (b n) (fun j => (ha j).1 n) (fun j => (hb j).1 n) s hs)
    (η / 2) (half_pos hη)
  filter_upwards [hL] with L hL
  let u := incidentWord w L s
  let A := meshCommutator w d i L P (a n) (b n)
  change ‖A u - z • u‖ < η / 2 at hL
  change ‖z - cis (-p / c.hbar)‖ < η / 2 at hn
  change ‖A u - cis (-p / c.hbar) • u‖ < η
  have hu := incidentWord_norm w L s
  have htel : A u - cis (-p / c.hbar) • u = (A u - z • u) + (z - cis (-p / c.hbar)) • u := by
    rw [sub_smul]
    abel
  rw [htel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, hu, mul_one]
  linarith

end QG.Scalar.Fields
