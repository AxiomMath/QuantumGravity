import QG.Boson.Removal.Realizes
import QG.Boson.Removal.Transfer
import QG.Boson.Cyclic
import QG.Spectral.Powers

/-! Extension of coherent graph identities from an annular core. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Boson.Removal
open ScalarModel Recognition

variable {H : Hilbert} {S : Sectors H} {h : ℝ} {A X : Spectrum H}

private theorem config_total (S : Sectors H) :
    Total (fun u : realFrameSpace => S.expVec (configuration u)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp S.M_total).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  change S.displacement (configuration u) (S.expVec 0) ∈
    Submodule.span ℂ (Set.range (fun v : realFrameSpace => S.expVec (configuration v)))
  rw [S.displacement_vac (config_valid u)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

private def coherentInputs (S : Sectors H) (A : Spectrum H) : Set H.E :=
  {w | ∃ v : realFrameSpace, graphInverse A 1 w = S.expVec (configuration v)}

private theorem coherent_inputs_dense (hh : 0 < h) (ha : A.nonnegative)
    (hc : S.AnnularCore h (A.power 1)) :
    Dense (Submodule.span ℂ (coherentInputs S A) : Set H.E) := by
  let G := graphInverse A 1
  let V := Submodule.span ℂ (coherentInputs S A)
  have hInv (v w : H.E) : Graph (A.power 1) v w ↔ v = G w := by
    simpa only [Nat.cast_one] using graphInverse_iff ha 1 v w
  have hspan : S.annularSpan h ≤ V.map G.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    have hf := amplitude_valid hh z
    obtain ⟨u, hu⟩ := (shift_config_iff hf).mp (shift_zero_of_commuting hh hz.1)
    have hx : S.expVec (amplitude h z) ∈ (A.power 1).domain :=
      hc.1 (Submodule.subset_span ⟨z, hz, rfl⟩)
    let x : (A.power 1).domain := ⟨_, hx⟩
    have hG : G ((A.power 1) x) = S.expVec (amplitude h z) :=
      ((hInv _ _).mp ⟨hx, rfl⟩).symm
    exact ⟨_, Submodule.subset_span ⟨u, hG.trans (S.expVec_congr (config_valid u) hf hu).symm⟩, hG⟩
  intro y
  have hy : Graph (A.power 1) (G y) y := (hInv _ _).mpr rfl
  let v : (A.power 1).domain := ⟨G y, hy.choose⟩
  have hvalue : (A.power 1) v = y := hy.choose_spec
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, he⟩ := hc.2 v ε hε
  obtain ⟨w, hw, hGw⟩ := hspan hx
  have hgraph : Graph (A.power 1) (x : H.E) w := (hInv _ _).mpr hGw.symm
  have hxw : (A.power 1) x = w := QG.Spectral.graphUnique ⟨x.property, rfl⟩ hgraph
  rw [hvalue, hxw] at he
  refine ⟨w, hw, ?_⟩
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he)

theorem coherent_ext (hh : 0 < h) (ha : A.nonnegative) (hc : S.AnnularCore h (A.power 1))
    {T R : Op H}
    (he : ∀ (u v : realFrameSpace) w, graphInverse A 1 w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u), T w⟫_ℂ = ⟪S.expVec (configuration u), R w⟫_ℂ) :
    T = R := by
  have htotal : Total (fun w : coherentInputs S A => (w : H.E)) := by
    rw [totalSpan, Subtype.range_coe]
    exact coherent_inputs_dense hh ha hc
  apply onTotal htotal
  rintro ⟨w,v,hv⟩
  exact eqByTotal (config_total S) (fun u => he u v w hv)

theorem extend_realization (hh : 0 < h) (ha : A.nonnegative)
    (hc : S.AnnularCore h (A.power 1)) {m : ℕ}
    {F : realFrameSpace → realFrameSpace → ℂ} {B : ℝ}
    (hr : Realizes S (graphInverse A) m F B)
    (hx : ∀ v, ∃ y, Graph X.operator (S.expVec (configuration v)) y ∧
      ∀ u, ⟪S.expVec (configuration u), y⟫_ℂ =
        F u v * Complex.exp (pairAmp (configuration u) (configuration v))) :
    let G := graphInverse A
    ∃ T U Q : Op H, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ ‖Q‖ ≤ B ∧
      (∀ v, Graph X.operator (G 1 v) (T v)) ∧
      (∀ v, T (G m v) = G m (U v)) ∧
      (∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))) := by
  obtain ⟨T, U, Q, hT, hU, hQ, hpair, hconj, hcomm⟩ := hr
  refine ⟨T, U, Q, hT, hU, hQ, ?_, hconj, hcomm⟩
  let L : H.E →L[ℂ] H.E × H.E := (graphInverse A 1).prod T
  let V := X.operator.graph.comap L.toLinearMap
  have hclosed : IsClosed (V : Set H.E) := by
    have hcX : X.operator.IsClosed :=
      QG.Spectral.multClosed X (Complex.continuous_ofReal.measurable)
    exact hcX.preimage L.continuous
  have hspan : Submodule.span ℂ (coherentInputs S A) ≤ V := by
    apply Submodule.span_le.mpr
    rintro w ⟨v, hv⟩
    obtain ⟨y, hy, hcoeff⟩ := hx v
    have he : T w = y := eqByTotal (config_total S) fun u =>
      (hpair u v w hv).trans (hcoeff u).symm
    change (graphInverse A 1 w, T w) ∈ X.operator.graph
    rw [hv, he]
    exact graphMem.mp hy
  intro v
  have hv : v ∈ V :=
    (hclosed.closure_subset_iff.mpr hspan) (coherent_inputs_dense hh ha hc v)
  exact graphMem.mpr hv

end QG.Boson.Removal
