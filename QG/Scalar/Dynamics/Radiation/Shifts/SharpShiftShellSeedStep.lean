import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeed

/-! A normal step applied to the original retained column and both of its spectral parts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private retainedBandObservable retainedFillingEvent retainedFillingEvent_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBandRetained

private theorem seed_project_norm {X : Type} [MeasurableSpace X]
    (A : SpinShellObservable X) {D : Set X} (hD : MeasurableSet D)
    (w : completedHilbert.E) : ‖(A.spectral completedSectors).P D w‖ ≤ ‖w‖ := by
  let E := A.spectral completedSectors
  have hP : IsStarProjection (E.P D) := by
    refine ⟨?_, E.symm D hD⟩
    change E.P D * E.P D = E.P D
    rw [← E.inter _ _ hD hD, inter_self]
  simpa only [one_mul] using (E.P D).le_of_opNorm_le hP.norm_le w

private theorem seed_project_support {c : Constants} {X : Type} [MeasurableSpace X]
    (A : SpinShellObservable X) {D : Set X} (hD : MeasurableSet D)
    {w : completedHilbert.E} {P : ∀ n, Shell n → Spins n → Prop}
    (h : Supported (base c) w P) : Supported (base c) ((A.spectral completedSectors).P D w) P := by
  intro n
  filter_upwards [A.event completedSectors D hD w n, h n] with k hProj hk σ hσ
  apply hk σ
  intro hz
  apply hσ
  change completedSectors.wave n w k σ = 0 at hz
  change completedSectors.wave n ((A.spectral completedSectors).P D w) k σ = 0
  simp only [hProj σ, hz, ite_self]

private theorem seed_add_support {c : Constants} {u v : completedHilbert.E}
    {P : ∀ n, Shell n → Spins n → Prop}
    (hu : Supported (base c) u P) (hv : Supported (base c) v P) :
    Supported (base c) (u + v) P := by
  intro n
  filter_upwards [hu n, hv n, completedSectors.wave_add n u v] with k hu hv hAdd σ hσ
  by_contra hp
  have huz := not_ne_iff.mp (fun h => hp (hu σ h))
  have hvz := not_ne_iff.mp (fun h => hp (hv σ h))
  apply hσ
  change completedSectors.wave n (u+v) k σ = 0
  rw [hAdd]
  change (base c).F.wave n u k σ + (base c).F.wave n v k σ = 0
  rw [huz, hvz, add_zero]

open private outside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns

/-- A specified event on the hard variables can be carried along the
second shell. Its threshold uses the original row constant throughout. -/
def ShiftMarkedStep (c : Constants) (H : ℝ)
    (Q : ℝ → ℝ → SpinShellObservable Prop → Prop)
    (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {C C₀ θ θ' δ N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 < θ → θ < θ' → θ' < 1/10000 →
    0 < δ → 0 ≤ N → ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
    ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 → L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') →
    ∀ P : SpinShellObservable Prop, Q C₀ d P →
    ShiftOuterStep c H (U L t) (K*d^(-N))
      (fun v => ShiftOuterHard c C C₀ d θ' v ∧ Supported (base c) v (fun _ k σ => P.value k σ))
      (fun v => ShiftOuterHard c C C₀ d θ v ∧ Supported (base c) v (fun _ k σ => P.value k σ))

theorem sharp_shift_shell_retained_marked (c : Constants)
    {C H δ θ ρ N : ℝ} {U : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    {Q : ℝ → ℝ → SpinShellObservable Prop → Prop}
    (h : ShiftNormalStep c H U) (hMark : ShiftMarkedStep c H Q U) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hθ : 0 < θ) (hθ' : θ < 1/20000) (hρ : 0 < ρ) (hρθ : ρ < θ/10) (hN : 0 ≤ N) :
    ∃ C' ≥ C, ∃ K ≥ (0 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ (R₀ : ℝ)
      (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 → L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-4*θ) →
      ∀ P : SpinShellObservable Prop, Q C d P →
      (∀ {n : ℕ} (k : Shell n) (σ : Spins n), patch.value k σ i → P.value k σ) →
      let w := responseRetainedVector (x := base c) completedSectors C R₀ patch top order v i
      ∃ z, ‖z‖ ≤ 2*‖w‖ ∧ ‖U L t w-z‖ ≤ K*d^(-N)*‖w‖ ∧
        Supported (base c) z (fun _ k σ =>
          ShiftFillingShell c C' d (if d ≤ L^8 then ρ else 0) θ k ∨
          (ShiftHardShell c C' C d θ k σ ∧ P.value k σ)) ∧ ShiftOuterTT c H w z := by
  obtain ⟨B, hCB, b, hb, hSeed⟩ := sharp_shift_shell_seed c (θ := 2*θ) hC
    (by linarith) (by linarith)
  obtain ⟨D, hBD, hStep⟩ := h (C := B) (C₀ := C) (θ := θ) (θ' := 2*θ)
    (ρ := 0) (ρ' := ρ) (δ := δ) (α := 49/200) (β := 29/200) (η := 1/1000)
    (hC.trans hCB) hC le_rfl hρ hρθ hθ (by linarith) (by linarith) hδ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁, hStep⟩ := hStep hN
  obtain ⟨K₂, hK₂, hHard⟩ := hMark (C := B) (C₀ := C) (θ := θ) (θ' := 2*θ)
    (hC.trans hCB) hC hθ (by linarith) (by linarith) hδ hN
  let K := K₁+K₂
  have hK : 0 ≤ K := add_nonneg hK₁ hK₂
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hStep.and hHard)
  refine ⟨D, hCB.trans hBD, 2*K, by positivity, max b a, hb.trans (le_max_left ..), ?_⟩
  intro R₀ patch top order v i d hd L t hL ht hLd hClock P hP hPatch w
  have hd₁ : 1 ≤ d := hb.trans ((le_max_left ..).trans hd)
  have hdp : 0 < d := zero_lt_one.trans_le hd₁
  have hBp : 0 < B := zero_lt_one.trans_le (hC.trans hCB)
  have hFock : (base c).F = completedSectors.fock c.hbar := rfl
  let f : completedHilbert.E := responseRetainedFillingVector (x := base c) completedSectors C R₀ patch top order v i
  let g : completedHilbert.E := responseRetainedHardVector (x := base c) completedSectors C R₀ patch top order v i
  have hw : f+g = w :=
    (responseRetained_band_partition (x := base c) completedSectors hFock C R₀ patch top order v i).1
  let A := retainedBandObservable c C d
  let J := retainedFillingEvent C d
  have hJ : MeasurableSet J := retainedFillingEvent_measurable C d
  have hfNorm : ‖f‖ ≤ ‖w‖ := seed_project_norm A hJ w
  have hgNorm : ‖g‖ ≤ ‖w‖ := seed_project_norm A hJ.compl w
  obtain ⟨hf, hg⟩ := hSeed R₀ patch top order v i ((le_max_left ..).trans hd)
  have hShift : 1+L*t^2 ≤ d^(1-2*(2*θ)) :=
    hClock.trans_eq (congrArg (fun z : ℝ => d^z) (by ring))
  obtain ⟨hStep, hHard⟩ := ha d ((le_max_right ..).trans hd)
  have hF := (hStep hL ht hLd hShift).1.error_mono (mul_le_mul_of_nonneg_right
    (show K₁ ≤ K from le_add_of_nonneg_right hK₂) (Real.rpow_nonneg hdp.le (-N)))
  have hG := (hHard hL ht hLd hShift P hP).error_mono (mul_le_mul_of_nonneg_right
    (show K₂ ≤ K from le_add_of_nonneg_left hK₁) (Real.rpow_nonneg hdp.le (-N)))
  have hgP : Supported (base c) g (fun _ k σ => P.value k σ) := by
    intro n
    have hPart := (responseRetained_band_partition (x := base c) completedSectors hFock
      C R₀ patch top order v i).2.2
    exact (hPart n).mono fun k hk σ hn => hPatch k σ (hk σ hn).2.2.2
  simp only [ite_self] at hF
  obtain ⟨y, hyNorm, hyError, hyShell, hyTT⟩ := hF f hf
  obtain ⟨q, hqNorm, hqError, ⟨hqShell,hqP⟩, hqTT⟩ := hG g ⟨hg,hgP⟩
  let test := fun (n : ℕ) (k : Shell n) (σ : Spins n) =>
    ShiftFillingShell c D d (if d ≤ L^8 then ρ else 0) θ k ∨ (ShiftHardShell c D C d θ k σ ∧ P.value k σ)
  have hy : Supported (base c) y test := by
    intro n
    refine (hyShell n).mono fun k hk σ hn => Or.inl ⟨(hk σ hn).1, ?_⟩
    have hD := (hBp.trans_le hBD).le
    have hBand : Icc (d^(-(49/200+1/1000 : ℝ))/D) (D*d^(-(29/200-1/1000 : ℝ))) ⊆
        Icc (d^(-(247/1000 : ℝ))/D) (D*d^(-(143/1000 : ℝ))) :=
      Icc_subset_Icc
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)) hD)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)) hD)
    exact (outside_mono c hBand k).trans (hk σ hn).2
  have hq' : ShiftOuterHard c D C d θ q := by
    intro n
    filter_upwards [hqShell n] with k hk σ hn
    obtain ⟨hGroup, ⟨hl, hu⟩, hOut⟩ := hk σ hn
    exact ⟨hGroup, ⟨(div_le_div_of_nonneg_left hdp.le hBp hBD).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hBD hdp.le)⟩, hOut⟩
  have hq : Supported (base c) q test := by
    intro n
    filter_upwards [hq' n,hqP n] with k hk hP' σ hn
    exact Or.inr ⟨hk σ hn,hP' σ hn⟩
  have hSumNorm : ‖f‖+‖g‖ ≤ 2*‖w‖ := by linarith
  refine ⟨y+q, (norm_add_le _ _).trans ((add_le_add hyNorm hqNorm).trans hSumNorm),
    ?_, seed_add_support hy hq, ?_⟩
  · have he : 0 ≤ K*d^(-N) := mul_nonneg hK (Real.rpow_nonneg hdp.le _)
    calc
      ‖U L t w-(y+q)‖ = ‖(U L t f-y)+(U L t g-q)‖ := by
        have hMap : U L t w = U L t f + U L t g :=
          (congrArg (fun u : completedHilbert.E => U L t u) hw.symm).trans ((U L t).map_add f g)
        rw [hMap]
        congr 1
        abel
      _ ≤ ‖U L t f-y‖ + ‖U L t g-q‖ := norm_add_le _ _
      _ ≤ K*d^(-N)*‖f‖ + K*d^(-N)*‖g‖ := add_le_add hyError hqError
      _ = (K*d^(-N))*(‖f‖+‖g‖) := (mul_add _ _ _).symm
      _ ≤ (K*d^(-N))*(2*‖w‖) := mul_le_mul_of_nonneg_left hSumNorm he
      _ = (2*K)*d^(-N)*‖w‖ := by ring
  · intro I hI hSub p hTT
    exact seed_add_support
      (hyTT hI hSub p (seed_project_support A hJ hTT))
      (hqTT hI hSub p (seed_project_support A hJ.compl hTT))

theorem sharp_shift_shell_retained_step (c : Constants)
    {C H δ θ ρ N : ℝ} {U : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (h : ShiftNormalStep c H U) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hθ : 0 < θ) (hθ' : θ < 1/20000) (hρ : 0 < ρ) (hρθ : ρ < θ/10) (hN : 0 ≤ N) :
    ∃ C' ≥ C, ∃ K ≥ (0 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ (R₀ : ℝ)
      (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 → L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-4*θ) →
      let w := responseRetainedVector (x := base c) completedSectors C R₀ patch top order v i
      ∃ z, ‖z‖ ≤ 2*‖w‖ ∧ ‖U L t w-z‖ ≤ K*d^(-N)*‖w‖ ∧
        ShiftShellColumn c C' C d (if d ≤ L^8 then ρ else 0) θ z ∧ ShiftOuterTT c H w z := by
  let Q := fun (_ _ : ℝ) (P : SpinShellObservable Prop) => ∀ {n : ℕ} (k : Shell n) (σ : Spins n), P.value k σ
  have hMark : ShiftMarkedStep c H Q U := by
    intro A A₀ t t' e m hA hA₀ ht ht' ht'' he hm
    obtain ⟨_,_,hs⟩ := h hA hA₀ (le_refl (0:ℝ)) (show 0 < t/20 by positivity)
      (by linarith) ht ht' ht'' he (le_refl (24/100:ℝ))
      (η := 1/1000) (β := 15/100) (by norm_num) (by norm_num) le_rfl (by norm_num)
    obtain ⟨K,hK,hs⟩ := hs hm
    refine ⟨K,hK,hs.mono fun _ hd _ _ hl hb hld hc P hP v hv => ?_⟩
    obtain ⟨z,hn,herr,hz,hTT⟩ := (hd hl hb hld hc).2 v hv.1
    exact ⟨z,hn,herr,⟨hz,fun _ => Eventually.of_forall fun k σ _ => hP k σ⟩,hTT⟩
  let P : SpinShellObservable Prop := ⟨fun _ _ => True, fun _ => measurable_const,
    fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨D,hD,K,hK,d₀,hd₀,hStep⟩ :=
    sharp_shift_shell_retained_marked c h hMark hC hδ hθ hθ' hρ hρθ hN
  refine ⟨D,hD,K,hK,d₀,hd₀,?_⟩
  intro R₀ patch top order v i d hd L t hL ht hLd hClock w
  obtain ⟨z,hn,he,hz,hTT⟩ := hStep R₀ patch top order v i hd hL ht hLd hClock P
    (fun _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨z,hn,he,fun n => (hz n).mono fun _ hk σ hσ => (hk σ hσ).imp_right And.left,hTT⟩

end QG.Scalar.Dynamics.Radiation
