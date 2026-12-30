import QG.Scalar.Scattering.DatedPackets.FieldLocalInputContact
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Scattering.Products.PoleMultiplier
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRadialPhase

/-! Covariance of the literal signed physical windows under spatial flight. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Binding
open BindingSourceRotation (wave_boost_rest spinMix)
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private forward_conj_neg from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

variable {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
include hF

private theorem fieldWindowFlight_wave (t : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (fieldFlight x t v) k =
      forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave n v k := by
  have h := fieldFlight_wave x n v t
  rw [hF] at h
  exact h

/-- Flight uses the norm of the total spatial momentum, which a physical
rotation preserves on every occupation. -/
theorem fieldWindowFlight_rotation (t : ℝ) (g : Rotation) (v : x.H.E) :
    fieldFlight x t (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (fieldFlight x t v) := by
  apply S.ext
  intro n
  let G := wickVertexDyadic_restFrame g
  have hG : G.L (1, 0) = (1, 0) := wickVertexDyadic_restFrame_fixes_time g 1
  let R := (vacancyLorentzRotation G hG).val
  let J := vacancyShellIsometry R.symm n
  have hV (u : x.H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (wickVertexDyadic_physicalRotation S g u) k σ =
        spinMix R (S.wave n u (J k)) σ :=
    wave_boost_rest (S.fock 1) G hG n u
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [fieldWindowFlight_wave S hF t n (wickVertexDyadic_physicalRotation S g v),
    hV v, hV (fieldFlight x t v), hJ.ae (fieldWindowFlight_wave S hF t n v)]
    with k hL hv hR hJv
  have hJv' : S.wave n (fieldFlight x t v) (J k) =
      forward c.hbar t ‖(freeTotal c.hbar (J k)).2‖ • S.wave n v (J k) := hJv
  have hNorm : ‖(freeTotal c.hbar (J k)).2‖ = ‖(freeTotal c.hbar k).2‖ := by
    rw [freeTotal_space, freeTotal_space]
    simp only [J, vacancyShellIsometry_apply, ← map_smul, ← map_sum, R.symm.norm_map]
  funext σ
  rw [hL, hR, hJv', hNorm]
  simp only [Pi.smul_apply, smul_eq_mul, hv, spinMix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- Scalar parity commutes with the total spatial momentum phase. -/
theorem fieldWindowFlight_sign (t : ℝ) (v : x.H.E) :
    fieldFlight x t (S.sign v) = S.sign (fieldFlight x t v) := by
  apply S.ext
  intro n
  have hSign (u : x.H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (S.sign u) k σ = RowSign.weight σ * S.wave n u k σ :=
    RowSign.wave_sign (S.symmetries 1) n u
  filter_upwards [fieldWindowFlight_wave S hF t n (S.sign v),
    fieldWindowFlight_wave S hF t n v, hSign v, hSign (fieldFlight x t v)]
    with k hL hPhase hv hR
  funext σ
  rw [hL, hR, hPhase]
  simp only [Pi.smul_apply, smul_eq_mul, hv]
  ring

/-- The antiunitary mate preserves the norm of spatial momentum and
reverses the flight time. -/
theorem fieldWindowFlight_mate (t : ℝ) (v : x.H.E) :
    fieldFlight x t (S.mate v) = S.mate (fieldFlight x (-t) v) := by
  apply S.ext
  intro n
  have hNeg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [fieldWindowFlight_wave S hF t n (S.mate v), S.wave_mate v n,
    S.wave_mate (fieldFlight x (-t) v) n,
    hNeg.quasiMeasurePreserving.ae (fieldWindowFlight_wave S hF (-t) n v)]
    with k hL hv hR hNegv
  have hNegv' : S.wave n (fieldFlight x (-t) v) (-k) =
      forward c.hbar (-t) ‖(freeTotal c.hbar (-k)).2‖ • S.wave n v (-k) := hNegv
  have hNorm : ‖(freeTotal c.hbar (-k)).2‖ = ‖(freeTotal c.hbar k).2‖ := by
    simp only [freeTotal_space, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, norm_neg]
  funext σ
  rw [hL, hv, hR]
  simp only [mateSector]
  rw [hNegv', hNorm]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [forward_conj_neg, neg_neg]
  rfl

/-- The free-energy and squared one-particle-energy phases each commute
with the total spatial momentum phase. -/
theorem fieldWindowFlight_phase (A : Spectrum x.H)
    (hA : A = (S.fock c.hbar).energy ∨ A = (relativeEntry_countSquareEnergy c.hbar).spectral S)
    (s t : ℝ) (v : x.H.E) :
    fieldFlight x t (A.bounded (wave s) v) = A.bounded (wave s) (fieldFlight x t v) := by
  have hDiagonal (B : Op x.H) (p : ∀ n, Shell n → ℂ)
      (hB : ∀ n u, ∀ᵐ k ∂volume, S.wave n (B u) k = p n k • S.wave n u k) :
      fieldFlight x t (B v) = B (fieldFlight x t v) := by
    apply S.ext
    intro n
    filter_upwards [fieldWindowFlight_wave S hF t n (B v), fieldWindowFlight_wave S hF t n v,
      hB n v, hB n (fieldFlight x t v)] with k h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄, h₂, smul_comm]
  rcases hA with rfl | rfl
  · apply hDiagonal _ (fun _ k => wave s (freeTotal c.hbar k).1)
    intro n u
    change ∀ᵐ k ∂volume, S.wave n
      ((marginal (S.fock c.hbar).charge measurable_fst).spectral.bounded (wave s) u) k = _
    rw [marginalBounded (S.fock c.hbar).charge measurable_fst (waveBB s)]
    exact S.charge_bounded (hbar := c.hbar)
      ⟨(waveBB s).1.comp measurable_fst, 1, fun p => (waveNorm s p.1).le⟩ n u
  · exact hDiagonal _ _ fun n u =>
      (relativeEntry_countSquareEnergy c.hbar).spectral_bounded S (waveBB s) n u

omit hF in
private theorem fieldWindowFlight_cube {H : Hilbert} {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    (m cap : ℕ) (F : ℕ → ℝ) (y : Space3) (u v : H.E) :
    wickVertexCubeTranslatedForm C l S ħ m cap F (fieldLocalInput S ħ y u)
        (fieldLocalInput S ħ y v) =
      wickVertexCubeTranslatedForm C l S ħ m cap F u v := by
  let L := relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp (C.amplitude (l 0)) 0)
  let R := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (C.amplitude (l 2)) 0)
  let T := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
  let f (u v : H.E) (b : Space3) :=
    ⟪L (fieldLocalInput S ħ b u), T (R (fieldLocalInput S ħ b v))⟫_ℂ
  have hForm (u v : H.E) : wickVertexCubeTranslatedForm C l S ħ m cap F u v =
      (∫ b, f u v b) / ((2 * Real.pi)^3 : ℝ) := by
    unfold wickVertexCubeTranslatedForm
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun b => fieldLocalInput_cube_integrand C l S hħ m cap F u v b
  have hAdd (b : Space3) (v : H.E) :
      fieldLocalInput S ħ b (fieldLocalInput S ħ y v) = fieldLocalInput S ħ (b+y) v := by
    simp only [fieldLocalInput, countSpatial, neg_neg, translations_add, Prod.mk_add_mk, zero_add]
  rw [hForm, hForm]
  congr 1
  simpa only [f, hAdd] using (integral_add_right_eq_self (μ := (volume : Measure Space3)) (f u v) y)

omit hF in
private theorem fieldWindowFlight_clip_spatial {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (D : ℝ) (y : Space3) (u : H.E) :
    let Q := (S.fock ħ).energy.P (Iic D)
    Q (fieldLocalInput S ħ y u) = fieldLocalInput S ħ y (Q u) := by
  intro Q
  have hEvent (n : ℕ) (v : H.E) : ∀ᵐ k ∂volume, S.wave n (Q v) k =
      if (freeTotal ħ k).1 ≤ D then S.wave n v k else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) n v
  apply S.ext
  intro n
  filter_upwards [hEvent n (fieldLocalInput S ħ y u), hEvent n u,
    countSpatial_wave S hħ (-y) n u, countSpatial_wave S hħ (-y) n (Q u)] with k h₁ h₂ h₃ h₄
  change S.wave n (fieldLocalInput S ħ y u) k = _ at h₃
  change S.wave n (fieldLocalInput S ħ y (Q u)) k = _ at h₄
  rw [h₁, h₃, h₄, h₂]
  split <;> simp

private theorem fieldWindowFlight_window_spatial {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ) (I : Finset (WickVertexShellCell N))
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op x.H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (y : Space3) (v : x.H.E) :
    U (freeTranslation x (0, y) v) = freeTranslation x (0, y) (U v) := by
  let P := fieldLocalInput S c.hbar y
  have hP (v : x.H.E) : P v = freeTranslation x (0, y) v := by
    simp only [P, fieldLocalInput, countSpatial, neg_neg, translations_spectral, freeTranslation, hF]
  have hCov (u v : x.H.E) : ⟪P u, U (P v)⟫_ℂ = ⟪u, U v⟫_ℂ := by
    rw [hU, hU]
    dsimp only [P, wickVertexDyadic_windowForm]
    simp only [fieldWindowFlight_clip_spatial S c.quantum.ne', wickVertexDyadic_shellContact,
      fieldWindowFlight_cube _ _ S c.quantum.ne']
  rw [← hP, ← hP]
  apply ext_inner_left ℂ
  intro u
  have h := (hCov (P.symm u) v).trans (P.inner_map_map (P.symm u) (U v)).symm
  simpa only [P.apply_symm_apply] using h

omit hF in
private theorem fieldWindowFlight_adj (t : ℝ) : (fieldFlight x t).adjoint = fieldFlight x (-t) := by
  let f (t : ℝ) (P : Four) := forward c.hbar t ‖P.2‖
  have hf : IsBoundedBorel (f t) :=
    bb_comp (g := fun P : Four => ‖P.2‖) (forwardBB c.hbar t) measurable_snd.norm
  change (x.F.charge.bounded (f t)).adjoint = x.F.charge.bounded (f (-t))
  rw [boundedAdj _ hf]
  exact congrArg x.F.charge.bounded (funext fun P => forward_conj_neg c.hbar t ‖P.2‖)

private theorem fieldWindowFlight_projected (T : Op x.H)
    (hT : ∀ t v, T (fieldFlight x t v) = fieldFlight x t (T v)) (wE wSq : ℝ) :
    ∀ t v, wickVertexDyadic_projectedShell S c.hbar wE wSq T (fieldFlight x t v) =
      fieldFlight x t (wickVertexDyadic_projectedShell S c.hbar wE wSq T v) := by
  let V := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  let Z := wickVertexDyadic_physicalSymmetry S T
  have hA (t : ℝ) (v : x.H.E) : A (fieldFlight x t v) = fieldFlight x t (A v) := by
    change (∫ g, wickVertexDyadic_rotationOrbit V T (fieldFlight x t v) g ∂rotationHaar) =
      fieldFlight x t (∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar)
    have hIntegral : fieldFlight x t (∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar) =
        ∫ g, fieldFlight x t (wickVertexDyadic_rotationOrbit V T v g) ∂rotationHaar :=
      (((fieldFlight x t).restrictScalars ℝ).integral_comp_comm
        (wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
          (wickVertexDyadic_physicalRotation_inv_continuous S) T v)).symm
    rw [hIntegral]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      change V g (T ((V g).symm (fieldFlight x t v))) =
        fieldFlight x t (V g (T ((V g).symm v)))
      simp only [V, wickVertexDyadic_physicalRotation_symm,
        ← fieldWindowFlight_rotation S hF, hT]
  have hSign (t : ℝ) (v : x.H.E) :
      wickVertexDyadic_signConjugate S A (fieldFlight x t v) =
        fieldFlight x t (wickVertexDyadic_signConjugate S A v) := by
    change S.sign (A (S.sign (fieldFlight x t v))) =
      fieldFlight x t (S.sign (A (S.sign v)))
    rw [← fieldWindowFlight_sign S hF, hA, ← fieldWindowFlight_sign S hF]
  have hB (t : ℝ) (v : x.H.E) : B (fieldFlight x t v) = fieldFlight x t (B v) := by
    simp only [B, smul_apply, add_apply, map_smul, map_add, hA, hSign]
  have hMate (t : ℝ) (v : x.H.E) :
      wickVertexDyadic_mateConjugate S B (fieldFlight x t v) =
        fieldFlight x t (wickVertexDyadic_mateConjugate S B v) := by
    change S.mate (B (S.mate (fieldFlight x t v))) =
      fieldFlight x t (S.mate (B (S.mate v)))
    have hRev (v : x.H.E) : S.mate (fieldFlight x t v) = fieldFlight x (-t) (S.mate v) := by
      rw [fieldWindowFlight_mate S hF, neg_neg]
    rw [hRev, hB, ← fieldWindowFlight_mate S hF]
  have hZ (t : ℝ) (v : x.H.E) : Z (fieldFlight x t v) = fieldFlight x t (Z v) := by
    change ((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)) (fieldFlight x t v) =
      fieldFlight x t (((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)) v)
    simp only [smul_apply, sub_apply, map_smul, map_sub, hB, hMate]
  have hAvg (E : Spectrum x.H)
      (hE : E = (S.fock c.hbar).energy ∨ E = (relativeEntry_countSquareEnergy c.hbar).spectral S)
      (w : ℝ) (D : Op x.H)
      (hD : ∀ t v, D (fieldFlight x t v) = fieldFlight x t (D v)) (t : ℝ) (v : x.H.E) :
      relativeEntry_countAverage E w D wickVertexPlateauWindow_integrable (fieldFlight x t v) =
        fieldFlight x t (relativeEntry_countAverage E w D wickVertexPlateauWindow_integrable v) := by
    let L := fieldFlight x t
    have h := relativeEntry_countAverage_compression E w L 1 D wickVertexPlateauWindow_integrable
      (fun s u => fieldWindowFlight_phase S hF E hE s t u) (fun s u => by simp)
    have h' := relativeEntry_countAverage_compression E w 1 L D wickVertexPlateauWindow_integrable
      (fun s u => by simp) (fun s u => fieldWindowFlight_phase S hF E hE s t u)
    have e : L.comp (D.comp (1 : Op x.H)) = (1 : Op x.H).comp (D.comp L) := by
      ext u
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using (hD t u).symm
    rw [e] at h
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun (h'.trans h.symm) v
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  exact hAvg _ (Or.inr rfl) wSq _ (hAvg _ (Or.inl rfl) wE Z hZ)

private theorem fieldWindowFlight_shell {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ) (I : Finset (WickVertexShellCell N))
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op x.H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    ∀ t v, T (fieldFlight x t v) = fieldFlight x t (T v) := by
  have hUp (t : ℝ) (v : x.H.E) : U (fieldFlight x t v) = fieldFlight x t (U v) :=
    spatial_op_commute U (fieldWindowFlight_window_spatial S hF C R ρ s ℓ I cap F D U hU)
      (bb_comp (g := fun k : Space3 => ‖k‖) (forwardBB c.hbar t) measurable_norm) v
  have hAdj (t : ℝ) (v : x.H.E) :
      U.adjoint (fieldFlight x t v) = fieldFlight x t (U.adjoint v) := by
    have e : (fieldFlight x (-t)).comp U = U.comp (fieldFlight x (-t)) :=
      DFunLike.ext _ _ fun u => (hUp (-t) u).symm
    have he := congrArg ContinuousLinearMap.adjoint e
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      fieldWindowFlight_adj, neg_neg] at he
    exact DFunLike.congr_fun he v
  apply fieldWindowFlight_projected S hF _ _ wE wSq
  intro t v
  rw [add_apply, add_apply, map_add, hUp, hAdj]

/-- Each bounded generator of the literal square-block colour prefix
commutes with total spatial flight for every real time. -/
theorem fieldWindowFlight_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (d : ℕ) (J : ℕ → ℝ)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (C₁ C₂ : ℝ) (i : Fin 2) (U : ℕ → ℕ → Op x.H) :
    let s (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let T (j n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/s n) (C₂/(s n)^2)
      (U j n + (U j n).adjoint)
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, T j n
    (∀ j n u v, ⟪u, U j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (s n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
    ∀ M j t u, A M j (fieldFlight x t u) = fieldFlight x t (A M j u) := by
  intro s ℓ D T A hU M j t u
  dsimp only [A]
  rw [sum_apply, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact fieldWindowFlight_shell S hF C R ρ (s n) (ℓ n) (I n) (cap n) (F n) (D j)
    (C₁/s n) (C₂/(s n)^2) (U j n) (hU j n) t u

end QG.Scalar.Scattering
