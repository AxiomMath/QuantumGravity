import QG.Scalar.Laboratory.Communication.Offers.ConfidenceAssembly
import QG.Scalar.Laboratory.Controls.LabClockReadout

/-! The installed clock-bin probability and the mesh cardinality pay
the exact pre- and post-opening confidence sums. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Witness MeasureTheory
open scoped Classical

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

private theorem mesh_date_mem {S l r : ℝ} {n k : ℕ} {dates : Fin (k+1) → ℝ}
    (h : mesh dates l r S n) (i : Fin (k+1)) : dates i ∈ Set.Icc l r :=
  ⟨h.2.1 ▸ h.1 (Fin.zero_le i), h.2.2.1 ▸ h.1 (Fin.le_last i)⟩

private theorem mesh_size_bound {n k : ℕ} (hn : 4 ≤ n)
    (hk : k ≤ 5*n^6 + 8*n + 40) : (k : ℝ) + 1 ≤ ((n : ℝ)+1)^8 / 4 := by
  let N : ℝ := n
  have hN : 4 ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hN₁ : 1 ≤ N := by linarith
  have hNk : (k : ℝ) ≤ 5 * N^6 + 8 * N + 40 := by
    dsimp [N]
    exact_mod_cast hk
  have hCube : 4^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hN 3
  have hFour : N^3 * N ≤ N^6 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hN₁ (by decide)
  have hSmall : 8*N + 41 ≤ N^6 := by
    norm_num at hCube
    nlinarith [mul_le_mul_of_nonneg_right hCube (by positivity : 0 ≤ N)]
  have hBig : 6*N^6 ≤ (N+1)^8/4 := by
    have h₁ : N^6 ≤ (N+1)^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h₂ : 25 ≤ (N+1)^2 := by nlinarith
    calc
      _ ≤ N^6 * (N+1)^2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ N^6)]
      _ ≤ (N+1)^6 * (N+1)^2 / 4 := by gcongr
      _ = _ := by ring
  linarith

private theorem clockBin_failure_bound {A : OscFrame w ι} {L₀ : Pilot ι}
    (D : Dials A L₀) (ρ : State x.H) {n : ℕ} (hn : 0 < n)
    (S a δ : ℝ) (tag : ℤ) (u : ℝ → ℝ)
    (hCover : covers D ρ n (targetRow S tag u a) δ) :
    probability ρ ((w.Φ (A.q (L₀ 7))).P (confidence S n a)ᶜ) ≤
      (δ / ((n : ℝ) + 1)^8)^2 := by
  have hPass : 1 - (δ / ((n : ℝ) + 1)^8)^2 ≤
      probability ρ ((w.Φ (A.q (L₀ 7))).P (confidence S n a)) :=
    QG.Scalar.Laboratory.labDials_bins_probability D ρ hn S a δ tag u hCover
  have hMeas := measurableSet_confidence S n a
  unfold probability at hPass ⊢
  rw [readProjection _ _ hMeas, Complex.ofReal_re] at hPass
  rw [readProjection _ _ hMeas.compl, Complex.ofReal_re, measureReal_compl hMeas]
  have hOne : (stateLaw ρ (w.Φ (A.q (L₀ 7)))).real Set.univ = 1 := by simp [Measure.real]
  linarith

private theorem mesh_confidence_sum {H : Hilbert} {S l r δ : ℝ} {n k : ℕ}
    {dates : Fin (k+1) → ℝ} (hMesh : mesh dates l r S n)
    (hn : 4 ≤ n) (hδ : 0 ≤ δ) (ρ : State H) (P : ℝ → Op H)
    (hPoint : ∀ a ∈ Set.Icc l r, probability ρ (P a) ≤ (δ / ((n : ℝ)+1)^8)^2) :
    (∑ i, Real.sqrt (probability ρ (P (dates i)))) ≤ δ/4 := by
  have hDen : 0 < ((n : ℝ)+1)^8 := by positivity
  have hCap (i : Fin (k+1)) :
      Real.sqrt (probability ρ (P (dates i))) ≤ δ/((n : ℝ)+1)^8 := by
    have hi := Real.sqrt_le_sqrt (hPoint (dates i) (mesh_date_mem hMesh i))
    rwa [Real.sqrt_sq (div_nonneg hδ hDen.le)] at hi
  have hSize := mesh_size_bound hn hMesh.2.2.2.2
  calc
    _ ≤ ∑ _ : Fin (k+1), δ/((n : ℝ)+1)^8 := Finset.sum_le_sum fun i _ => hCap i
    _ = ((k : ℝ)+1) * (δ/((n : ℝ)+1)^8) := by simp
    _ ≤ (((n : ℝ)+1)^8/4) * (δ/((n : ℝ)+1)^8) :=
      mul_le_mul_of_nonneg_right hSize (div_nonneg hδ hDen.le)
    _ = _ := by field_simp

private theorem end_cover_budget {A : OscFrame w ι} {L₀ : Pilot ι}
    (D : Dials A L₀) (ρ : State x.H) {n : ℕ} {δ : ℝ}
    (hn : 4 ≤ n) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (target : Values)
    (hCover : covers D ρ n target δ) :
    1 - δ/2 ≤ probability ρ (D.joint.P {y | passes n y target 1}) := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hPow : (2 : ℝ) ≤ ((n : ℝ)+1)^8 := by
    have h : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact h.trans (by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by linarith : 1 ≤ (n : ℝ)+1) (by decide : 1 ≤ 8)))
  have hSmall := div_le_div_of_nonneg_left hδ (by norm_num : (0 : ℝ) < 2) hPow
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ δ/((n : ℝ)+1)^8) hSmall 2
  unfold covers at hCover
  linarith [show (δ/2)^2 ≤ δ/2 by nlinarith]


private theorem mesh_confidence_of_covers {H : Hilbert} {A : OscFrame w ι} {L₀ : Pilot ι}
    (D : Dials A L₀) (ρ : State H) (Φ : ℝ → Pull H x.H)
    {S l r δ : ℝ} {n k : ℕ} {dates : Fin (k+1) → ℝ} (hMesh : mesh dates l r S n)
    (hn : 4 ≤ n) (hδ : 0 ≤ δ) (tag : ℤ) (u : ℝ → ℝ)
    (hCover : ∀ a ∈ Set.Icc l r, ∃ σ, Reduced (Φ a) ρ σ ∧
      covers D σ n (targetRow S tag u a) δ) :
    (∑ i, Real.sqrt (probability ρ
      (Φ (dates i) ((w.Φ (A.q (L₀ 7))).P (confidence S n (dates i))ᶜ)))) ≤ δ/4 := by
  refine mesh_confidence_sum hMesh hn hδ ρ
    (fun a => Φ a ((w.Φ (A.q (L₀ 7))).P (confidence S n a)ᶜ)) ?_
  intro a ha
  obtain ⟨σ, hσ, hRead⟩ := hCover a ha
  let B := (w.Φ (A.q (L₀ 7))).P (confidence S n a)ᶜ
  change probability ρ (Φ a B) ≤ _
  rw [show probability ρ (Φ a B) = probability σ B from
    congrArg Complex.re (hσ B).symm]
  exact clockBin_failure_bound D σ (by omega) S a δ tag u hRead

/-- The supplementary passage follows from the two untested entrance
histories and the terminal joint-dial cover on the same fresh output. -/
theorem trialPassage_of_covers {A : OscFrame w ι} {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ}
    (z : Check) (W : Wiring ι) (side : Rails ι) (P : TrialGrid A) (direct : Bool)
    (ρ : State x.H) (o : Fresh A press) (inputs : Set (State (Register β)))
    {S t δ Δ : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hLocal : z.local)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hPre : ∀ a ∈ Set.Icc (-S) t, ∃ σ,
      Reduced (waitMap x ((a+S)*c.length)) ρ σ ∧ covers (P.entrance direct).dials σ n
        (targetRow S (P.entrance direct).tag (P.entrance direct).switch a) δ)
    (hPost : ∀ input ∈ inputs, ∀ a ∈ Set.Icc t (z.whenRead S n .second), ∃ σ,
      Reduced (o.output (a-t)) input σ ∧ covers (P.entrance direct).dials σ n
        (targetRow S (P.entrance direct).tag (P.entrance direct).switch a) δ)
    (hEnd : ∀ input ∈ inputs, ∃ σ,
      Reduced (o.output (z.whenRead S n .second-t)) input σ ∧ covers P.endDials σ n
        (targetRow S P.endTag (fun _ => 1) (z.whenRead S n .second)) δ) :
    trialPassage z P direct ((z.steps W side S n).map Prod.snd) ρ o inputs S n δ Δ t := by
  obtain ⟨hStart, hStop, hDates⟩ := trialPassage_meshes z W side direct hS hn hLocal ht hΔ hWidth hδ₁
  refine ⟨hS, by omega, hStart, hStop, hΔ, fun a ha => ?_⟩
  obtain ⟨k, m, pre, post, hPreMesh, hPostMesh, hDate, hSlots⟩ := hDates a ha
  refine ⟨k, m, pre, post, hPreMesh, hPostMesh, hDate, hSlots, ?_, ?_⟩
  · have h := mesh_confidence_of_covers (P.entrance direct).dials ρ
      (fun b => waitMap x ((b+S)*c.length)) hPreMesh hn hδ _ _ hPre
    exact h.trans (by linarith)
  · refine trialConfidence_of_budget z W side P direct o inputs post hS hn hLocal hδ hδ₁
      (endClock_resolution_of_width hS (by omega) hWidth) hPostMesh.2.2.1 ?_ ?_
    · intro input hInput
      exact mesh_confidence_of_covers (P.entrance direct).dials input
        (fun b => o.output (b-t)) hPostMesh hn hδ _ _ (hPost input hInput)
    · intro input hInput
      obtain ⟨σ, hσ, hCover⟩ := hEnd input hInput
      exact ⟨σ, hσ, end_cover_budget P.endDials σ hn hδ hδ₁ _ hCover⟩

variable [Fintype ι]

/-- The main passage uses the actual split opening, the installed pilot
throughout the history, and the printed effect of the output dials. -/
theorem mainPassage_of_covers (T : Installation w ι) (s : Program)
    (D : Dials T.modes (T.pilot s)) (E : Dials T.modes (T.output s))
    {S t δ Δ : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hPrinted : printedTimes E s S n (T.label s+1) (commands s S n) (T.triggers s))
    (hPre : ∀ a ∈ Set.Icc (-S) t, ∃ σ,
      Reduced (waitMap x ((a+S)*c.length)) (T.install s) σ ∧
      covers D σ n (targetRow S (T.label s) (T.switch s) a) δ)
    (hPost : ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second), ∃ σ,
      Reduced ((T.openAt s t).localOutput (a-t)) input σ ∧
      covers D σ n (targetRow S (T.label s) (T.switch s) a) δ)
    (hEnd : ∀ input ∈ allowed, ∃ σ,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second-t)) input σ ∧ covers E σ n
        (targetRow S (T.label s+1) (fun _ => 1) (terminal s S n .second)) δ) :
    Passage T s S n δ Δ t := by
  obtain ⟨_, _, hDates⟩ := mainPassage_meshes s hS hn hdiv ht hΔ hWidth hδ₁
  refine ⟨hS, by omega, hΔ, fun a ha => ?_⟩
  obtain ⟨k, m, pre, post, hPreMesh, hPostMesh, hDate, hSlots⟩ := hDates a ha
  refine ⟨k, m, pre, post, hPreMesh, hPostMesh, hDate, hSlots, ?_, ?_⟩
  · have h := mesh_confidence_of_covers D (T.install s)
      (fun b => waitMap x ((b+S)*c.length)) hPreMesh hn hδ _ _ hPre
    exact h.trans (by linarith)
  · refine mainConfidence_of_budget T s E post hS hn hdiv hδ hδ₁
      (endClock_resolution_of_width hS (by omega) hWidth) hPrinted hPostMesh.2.2.1 ?_ ?_
    · intro input hInput
      exact mesh_confidence_of_covers D input (fun b => (T.openAt s t).localOutput (b-t))
        hPostMesh hn hδ _ _ (hPost input hInput)
    · intro input hInput
      obtain ⟨σ, hσ, hCover⟩ := hEnd input hInput
      exact ⟨σ, hσ, end_cover_budget E σ hn hδ hδ₁ _ hCover⟩

end QG.Scalar.Measurements.Laboratory
