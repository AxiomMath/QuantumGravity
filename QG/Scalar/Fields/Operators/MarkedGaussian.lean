import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import QG.Scalar.Fields.Returns.Laws.Concentration
import QG.Scalar.Fields.Reconstruction.ReadingTransfer

/-! Exact Gaussian expectations of the ordinary Weyl words and transport
from a single centered physical field acting on each ordinary coherent column. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry.DifferenceProof
open private macroUnitary macroUnitary_op from QG.Scalar.Fields.Reconstruction.ReadingTransfer

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- The ordered product acts as the single summed displacement with the
exact signed symplectic scalar, on every vector. -/
theorem ordinary_displacement_word (S : Sectors H) (s : List Amp)
    (hs : ∀ a ∈ s, Amplitude a) (v : H.E) :
    (s.map fun a => unitaryOp (S.displacement a)).prod v =
      cis (-orderedPhase s) • S.displacement s.sum v := by
  induction s with
  | nil => simp [orderedPhase,cis,S.displacement_zero]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have ht : ∀ b ∈ s, Amplitude b := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,orderedPhase]
    change S.displacement a ((s.map fun b => unitaryOp (S.displacement b)).prod v) = _
    rw [ih ht,map_smul,S.displacement_mul ha (amplitude_list_sum ht),smul_smul]
    congr 1
    simp only [cis,ordinaryPhase,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_add]
    congr 1
    ring

/-- The exact characteristic of a finite ordinary vacuum word in the
same order used by the physical centered field. -/
theorem ordinary_gaussian_word (S : Sectors H) (s : List Amp)
    (hs : ∀ a ∈ s, Amplitude a) :
    ev S.vac (s.map fun a => unitaryOp (S.displacement a)).prod = gaussianWord s := by
  rw [ev,ordinary_displacement_word S s hs,inner_smul_right]
  have h := S.displacement_expect (amplitude_list_sum hs)
  change ⟪S.vac,S.displacement s.sum S.vac⟫_ℂ = _ at h
  rw [h,gaussianWord,pair_norm_sq (amplitude_list_sum hs),cis,← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem norm_fluctuation (w : Field x) (L : ℝ) (a : History × Amp) (v : x.H.E) :
    ‖fluctuation w L a v‖ = ‖v‖ := by
  change ‖cis (-L * Zmean w L a.1 a.2) •
    (run w L a.1).symm (w.W (dilate L a.2) (run w L a.1 v))‖ = ‖v‖
  simp only [norm_smul,LinearIsometryEquiv.norm_map,show ∀ t : ℝ, ‖cis t‖ = 1 from
    Complex.norm_exp_I_mul_ofReal,one_mul]

/-- One-letter comparison on the actual ordinary coherent inputs suffices
for the centered physical characteristic functions of every fixed marked
word. The comparison is on the registered field and uses the measured mean. -/
theorem markedCharacteristics_of_coherent (w : Field x) (e : Canonical.Background x)
    (S : History → Tangent) (B : Sectors x.H) (hB : x.o = B.vac)
    (hLetter : ∀ d, Canonical.Regular e d → ∀ h, Mark d h → ∀ f, Probe c f →
      ∀ g, Amplitude g →
        Tendsto (fun L : ℝ => ‖fluctuation w L (h,f) (x.F.scaling L (B.displacement g x.o)) -
          x.F.scaling L (B.displacement ((S h).inverse f) (B.displacement g x.o))‖) atTop (𝓝 0)) :
    MarkedCharacteristics w e S := by
  intro d hd s hs
  let g := fun a : History × Amp => (S a.1).inverse a.2
  let V := fun t : List (History × Amp) => (t.map fun a => unitaryOp (B.displacement (g a))).prod
  have hValid (a : History × Amp) (ha : Probe c a.2) : Amplitude (g a) :=
    mapValid (S a.1).continuous.2 ha.1
  have hWord : Tendsto (fun L : ℝ => ‖(s.map (fluctuation w L)).prod x.o -
      x.F.scaling L (V s x.o)‖) atTop (𝓝 0) := by
    induction s with
    | nil =>
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      simp [V,scaling_vacuum x hL]
    | cons a s ih =>
      have ha := hs a List.mem_cons_self
      have ht : ∀ b ∈ s, Mark d b.1 ∧ Probe c b.2 := fun b hb => hs b (List.mem_cons_of_mem _ hb)
      have hsAmp : ∀ b ∈ s.map g, Amplitude b := by
        intro u hu
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
        exact hValid b (ht b hb).2
      let u := (s.map g).sum
      let α := cis (-orderedPhase (s.map g))
      have hV : V s x.o = α • B.displacement u x.o := by
        simpa only [V,List.map_map,Function.comp_def,α,u] using
          ordinary_displacement_word B (s.map g) hsAmp x.o
      have hα : ‖α‖ = 1 := Complex.norm_exp_I_mul_ofReal _
      have hStep := hLetter d hd a.1 ha.1 a.2 ha.2 u (amplitude_list_sum hsAmp)
      have hSum := (ih ht).add hStep
      rw [zero_add] at hSum
      apply squeeze_zero (fun _ => norm_nonneg _) _ hSum
      intro L
      simp only [List.map_cons,List.prod_cons,V,mul_apply_eq_comp]
      let F := fluctuation w L a
      let D := B.displacement (g a)
      let U := x.F.scaling L
      change ‖F ((s.map (fluctuation w L)).prod x.o) - U (D (V s x.o))‖ ≤ _
      calc
        _ ≤ ‖F ((s.map (fluctuation w L)).prod x.o) - F (U (V s x.o))‖ +
            ‖F (U (V s x.o)) - U (D (V s x.o))‖ := by
          simpa only [dist_eq_norm] using dist_triangle
            (F ((s.map (fluctuation w L)).prod x.o)) (F (U (V s x.o))) (U (D (V s x.o)))
        _ = _ := by
          rw [← map_sub,norm_fluctuation,hV,map_smul,map_smul,map_smul,map_smul,
            ← smul_sub,norm_smul,hα,one_mul]
  have hV : ev x.o (V s) = gaussianWord (s.map g) := by
    rw [hB]
    simpa only [V,List.map_map,Function.comp_def] using ordinary_gaussian_word B (s.map g) (by
      intro u hu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      exact hValid a (hs a ha).2)
  rw [← hV]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hWord ε hε,eventually_gt_atTop (0 : ℝ)] with L hl hL
  rw [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hl
  have hInner : ⟪x.o,V s x.o⟫_ℂ = ⟪x.o,x.F.scaling L (V s x.o)⟫_ℂ := by
    rw [← (x.F.scaling L).inner_map_map x.o (V s x.o),scaling_vacuum x hL]
  rw [dist_eq_norm,ev,ev,hInner,← inner_sub_right]
  have hnorm : ‖x.o‖ = 1 := hB ▸ B.vac_norm
  exact (norm_inner_le_norm _ _).trans_lt (by simpa only [hnorm,one_mul] using hl)

/-- The uniform individual RMS estimates imply the macroscopic part of
`WordsAt` with one threshold for every placement of the fixed probes. -/
theorem macroscopic_words_of_moves (w : Field x) (e : Canonical.Background x)
    (D : Set History)
    (hMove : ∀ f, Probe c f → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ d ∈ D, Canonical.Moves w e L ε d f)
    (F : List Amp) (hF : ∀ f ∈ F, Probe c f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ D, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) →
      let s := h.zip F
      let phase := (s.map (fun a => cis (ell c a.2 (Canonical.follow e a.1)))).prod
      ‖(s.map (fun a => macroscopic w L a.1 a.2)).prod x.o - phase • x.o‖ < ε := by
  let δ := ε / (1 + (F.length : ℝ))
  have hden : 0 < 1 + (F.length : ℝ) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hFreq : ∀ᶠ L in atTop, ∀ f ∈ F, ∀ d ∈ D, Canonical.Moves w e L δ d f := by
    exact (List.finite_toSet F).eventually_all.mpr fun f hf => hMove f (hF f hf) δ hδ
  filter_upwards [hFreq,eventually_gt_atTop (0 : ℝ)] with L hL hpos
  intro d hd h hlen hh s phase
  let U := fun a : History × Amp => macroUnitary w L a.1 a.2
  let p := fun a : History × Amp => ell c a.2 (Canonical.follow e a.1)
  have hBound (a : History × Amp) (ha : a ∈ s) : ‖U a x.o - cis (p a) • x.o‖ ≤ δ := by
    obtain ⟨ha₁,ha₂⟩ := List.of_mem_zip (show a ∈ h.zip F from ha)
    have hProbe := hF a.2 ha₂
    exact (macroscopic_of_rms w hpos a.1 hProbe.1
      ((hL a.2 ha₂ d hd a.1 (hh a.1 ha₁)).1)).le
  have hLen : s.length = F.length := by simp [s,List.length_zip,hlen]
  have hSum : (s.map fun a => ‖U a x.o - cis (p a) • x.o‖).sum ≤ (F.length : ℝ) * δ := by
    calc
      _ ≤ (s.map fun _ => δ).sum := List.sum_le_sum hBound
      _ = _ := by simp [List.sum_replicate, nsmul_eq_mul,hLen]
  have hEst := (ordered_phase_error s U p x.o).trans hSum
  have hlt : (F.length : ℝ) * δ < ε := by
    calc
      _ < (1 + (F.length : ℝ)) * δ := by linarith only [hδ]
      _ = ε := mul_div_cancel₀ _ hden.ne'
  simpa only [Function.comp_def,U,macroUnitary_op,p,phase] using hEst.trans_lt hlt

end QG.Scalar.Fields
