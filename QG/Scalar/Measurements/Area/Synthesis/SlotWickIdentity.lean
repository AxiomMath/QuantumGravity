import QG.Scalar.Measurements.Area.Synthesis.MeshCut

/-! Finite deterministic Wick kernel identities on the original
Gaussian law. The rank-two term retains its trace. -/

noncomputable section

open Filter MeasureTheory Finset QG.ScalarModel QG.Boson QG.Boson.Gaussian QG.Recognition
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private whiteLinear_tendsto from QG.Scalar.Measurements.Area.Synthesis.WhiteLinear

private theorem slot_finite_ae_prefix {ι : Type} [Fintype ι]
    (f : ι → ℕ → Lp ℝ 2 Gaussian.law) (F : ι → Lp ℝ 2 Gaussian.law)
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (F i))) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ y ∂Gaussian.law, ∀ i, Tendsto (fun n => f i (m n) y) atTop (𝓝 (F i y)) := by
  classical
  have hFin (s : Finset ι) : ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ᵐ y ∂Gaussian.law, ∀ i ∈ s, Tendsto (fun n => f i (m n) y) atTop (𝓝 (F i y)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, ae_of_all _ (fun _ i hi => (notMem_empty i hi).elim)⟩
    | @insert i s hi ih =>
      obtain ⟨m, hm, hOld⟩ := ih
      obtain ⟨n, hn, hNew⟩ := (tendstoInMeasure_of_tendsto_Lp ((h i).comp hm.tendsto_atTop)).exists_seq_tendsto_ae
      refine ⟨m ∘ n, hm.comp hn, ?_⟩
      filter_upwards [hOld, hNew] with y hy hz j hj
      obtain (rfl | hj) := mem_insert.mp hj
      · exact hz
      · exact (hy j hj).comp hn.tendsto_atTop
  obtain ⟨m, hm, hs⟩ := hFin univ
  exact ⟨m, hm, hs.mono fun y hy i => hy i (mem_univ i)⟩

private theorem slot_trace_prefix (b : WhiteBasis) (u v : realFrameSpace) :
    Tendsto (fun n => ∑ i : Fin n, ⟪u,b i.val⟫_ℝ * ⟪v,b i.val⟫_ℝ) atTop (𝓝 ⟪u,v⟫_ℝ) := by
  have hc : Continuous (fun w : realFrameSpace => ⟪w,v⟫_ℝ) := continuous_id.inner continuous_const
  have h := (hc.tendsto u).comp (project_tendsto b u)
  refine h.congr fun n => ?_
  rw [Function.comp_apply, project, assemble_inner]
  simp only [readout]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm _ u, real_inner_comm _ v]

/-- A deterministic identity of symmetric kernels gives an almost
everywhere identity for their Wick quadratics. Each real rank-two
product of white coordinates is centred by its exact trace. -/
theorem slot_Wick_kernel_ae {ι η : Type} [Fintype ι] [Fintype η] (b : WhiteBasis)
    (Q : ι → WickForm) (a : ι → ℝ) (u v : η → realFrameSpace) (d : η → ℝ)
    (hB : ∀ x y : realFrameSpace, (∑ j, a j * (Q j).B x y) =
      ∑ i, d i * ((⟪u i,x⟫_ℝ * ⟪v i,y⟫_ℝ + ⟪v i,x⟫_ℝ * ⟪u i,y⟫_ℝ) / 2)) :
    ∀ᵐ y ∂Gaussian.law,
      (∑ j, a j * (Q j).quadraticPart.random b y) =
        ∑ i, d i * (whiteLinear b (u i) y * whiteLinear b (v i) y - ⟪u i,v i⟫_ℝ) := by
  classical
  let q (j : ι) (n : ℕ) := Gaussian.wickVector ((Q j).matrix b) (fun _ => 0) 0 n
  let g (j : η) (ε : Bool) (n : ℕ) := Gaussian.wickVector (fun _ _ => 0)
    (fun i => ⟪b i,if ε then v j else u j⟫_ℝ) 0 n
  let f : ι ⊕ (η × Bool) → ℕ → Lp ℝ 2 Gaussian.law := Sum.elim q fun j => g j.1 j.2
  let F : ι ⊕ (η × Bool) → Lp ℝ 2 Gaussian.law :=
    Sum.elim (fun j => (Q j).quadraticPart.random b) fun j => whiteLinear b (if j.2 then v j.1 else u j.1)
  have hF : ∀ j, Tendsto (f j) atTop (𝓝 (F j)) := by
    intro j
    cases j with
    | inl j => exact ((Q j).quadraticPart.random_limit b).1
    | inr j => exact whiteLinear_tendsto b _
  obtain ⟨m, hm, hLim⟩ := slot_finite_ae_prefix f F hF
  have hQRep : ∀ᵐ y ∂Gaussian.law, ∀ n j, q j n y = (Q j).quadraticPart.poly b n (coords n y) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro j
    exact Gaussian.wickVector_ae _ _ _ n
  have hGRep : ∀ᵐ y ∂Gaussian.law, ∀ n j ε,
      g j ε n y = ⟪assemble b (coords n y),if ε then v j else u j⟫_ℝ := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro ε
    filter_upwards [Gaussian.wickVector_ae (fun _ _ => 0)
      (fun i => ⟪b i,if ε then v j else u j⟫_ℝ) 0 n] with y hy
    rw [show g j ε n y = _ from hy]
    simp only [Function.comp_apply, wickPrefix, wickPoly, wickQuad, zero_mul,
      sum_const_zero, zero_add, add_zero, wickLinear, assemble_inner, readout]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hDiag (x : realFrameSpace) :
      (∑ j, a j * (Q j).B x x) = ∑ i, d i * (⟪u i,x⟫_ℝ * ⟪v i,x⟫_ℝ) := by
    rw [hB]
    exact sum_congr rfl fun i _ => by ring
  filter_upwards [hLim, hQRep, hGRep] with y hLimY hQY hGY
  have hLHS : Tendsto (fun n => ∑ j, a j * q j (m n) y) atTop
      (𝓝 (∑ j, a j * (Q j).quadraticPart.random b y)) :=
    tendsto_finsetSum _ fun j _ => (hLimY (Sum.inl j)).const_mul (a j)
  have hRHS : Tendsto
      (fun n => ∑ j, d j * (g j false (m n) y * g j true (m n) y -
        ∑ i : Fin (m n), ⟪u j,b i.val⟫_ℝ * ⟪v j,b i.val⟫_ℝ)) atTop
      (𝓝 (∑ j, d j * (whiteLinear b (u j) y * whiteLinear b (v j) y - ⟪u j,v j⟫_ℝ))) :=
    tendsto_finsetSum _ fun j _ =>
      (((hLimY (Sum.inr (j,false))).mul (hLimY (Sum.inr (j,true)))).sub
        ((slot_trace_prefix b (u j) (v j)).comp hm.tendsto_atTop)).const_mul (d j)
  refine tendsto_nhds_unique hLHS (hRHS.congr fun n => ?_)
  simp only [hQY, hGY, Bool.false_eq_true, ↓reduceIte, WickForm.poly_eq, WickForm.quadraticPart,
    zero_apply, add_zero]
  let x := QG.Boson.assemble b (coords (m n) y)
  have hU (j : η) : ⟪x,u j⟫_ℝ = ⟪u j,x⟫_ℝ := real_inner_comm _ _
  have hV (j : η) : ⟪x,v j⟫_ℝ = ⟪v j,x⟫_ℝ := real_inner_comm _ _
  change (∑ j, d j * (⟪x,u j⟫_ℝ * ⟪x,v j⟫_ℝ -
      ∑ i : Fin (m n), ⟪u j,b i.val⟫_ℝ * ⟪v j,b i.val⟫_ℝ)) =
    ∑ j, a j * ((Q j).B x x - ∑ i : Fin (m n), (Q j).B (b i.val) (b i.val))
  simp only [hU, hV, mul_sub, sum_sub_distrib, mul_sum]
  rw [hDiag x, sum_comm (s := (univ : Finset ι)) (t := (univ : Finset (Fin (m n)))),
    sum_comm (s := (univ : Finset η)) (t := (univ : Finset (Fin (m n))))]
  exact congrArg ((∑ j, d j * (⟪u j,x⟫_ℝ * ⟪v j,x⟫_ℝ)) - ·)
    (sum_congr rfl fun i _ => (hDiag (b i.val)).symm)

end QG.Scalar.Measurements.Area.Synthesis
