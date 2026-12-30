import QG.Scalar.Measurements.NullFaces.Operators.FaceSplitStepSpectra

/-! Sharp ordinary occupation bounds from the original dyadic energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

private theorem faceStepLaw_ae_mem (F : Fock H hbar) (he : Measurable e)
    {E : Set ℝ} (hE : MeasurableSet E)
    (h : ∀ n (k : Shell n), (faceStepEnergyShell e he).value n k ∈ E) (v : H.E) :
    ∀ᵐ z ∂(faceStepEnergy F he).law v, z ∈ E := by
  apply (faceProjection_fixed_ae _ hE v).mp
  apply (faceFockSectors F).ext
  intro n
  filter_upwards [(faceStepEnergyShell e he).spectral_event (faceFockSectors F) E hE n v]
    with k hk
  change F.wave n ((faceStepEnergy F he).P E v) k = F.wave n v k
  change F.wave n ((faceStepEnergy F he).P E v) k =
    (if (faceStepEnergyShell e he).value n k ∈ E then F.wave n v k else 0) at hk
  rwa [ite_eq_left (h n k)] at hk

theorem faceStepLaw_nonneg (F : Fock H hbar) (he : Measurable e) (he₀ : ∀ k, 0 ≤ e k) (v : H.E) :
    ∀ᵐ z ∂(faceStepEnergy F he).law v, 0 ≤ z :=
  faceStepLaw_ae_mem F he (E := Ici 0) measurableSet_Ici
    (fun n k => by
      change 0 ≤ ∑ i : Fin n, e (k i)
      exact Finset.sum_nonneg (fun i _ => he₀ (k i))) v

theorem faceStepLaw_constant_zero (F : Fock H hbar) (v : H.E) :
    ∀ᵐ z ∂(faceStepEnergy F (e := fun _ => 0) measurable_const).law v, z ∈ ({0} : Set ℝ) :=
  faceStepLaw_ae_mem F measurable_const (measurableSet_singleton 0)
    (fun _ _ => by simp [faceStepEnergyShell]) v

private theorem faceStepProjection_imp (F : Fock H hbar) (he : Measurable e)
    {f : Space3 → ℝ} (hf : Measurable f)
    {E G : Set ℝ} (hE : MeasurableSet E) (hG : MeasurableSet G)
    (h : ∀ n (k : Shell n), (faceStepEnergyShell e he).value n k ∈ E →
      (faceStepEnergyShell f hf).value n k ∈ G)
    (v : H.E) (hv : (faceStepEnergy F he).P E v = v) :
    (faceStepEnergy F hf).P G v = v := by
  apply (faceFockSectors F).ext
  intro n
  have hA := (faceStepEnergyShell e he).spectral_event (faceFockSectors F) E hE n v
  change ∀ᵐ k : Shell n ∂volume,
    F.wave n ((faceStepEnergy F he).P E v) k =
      if (faceStepEnergyShell e he).value n k ∈ E then F.wave n v k else 0 at hA
  rw [hv] at hA
  filter_upwards [hA, (faceStepEnergyShell f hf).spectral_event (faceFockSectors F) G hG n v]
    with k hx hy
  change F.wave n ((faceStepEnergy F hf).P G v) k = F.wave n v k
  change F.wave n ((faceStepEnergy F hf).P G v) k =
    (if (faceStepEnergyShell f hf).value n k ∈ G then F.wave n v k else 0) at hy
  rw [hy]
  by_cases hk : (faceStepEnergyShell e he).value n k ∈ E
  · rw [ite_eq_left (h n k hk)]
  · rw [ite_eq_right hk] at hx
    rw [hx, ite_self]

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))

include hu in
theorem faceSelectedOccupationCut (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s))
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    {ε d : ℝ} (hε : 0 < ε) (hw : ∀ i, ε ≤ w i) (σ : ℝ) (hσ : |σ| ≤ 1) :
    ∃ N : Spectrum (faceSelectedFock F u s),
      (∀ t c, N.bounded (wave t) (faceSelectedExp F u s c) =
        faceSelectedExp F u s (faceStepCoordinates (fun _ => σ) t c)) ∧
      ∀ v, B.P (Iic d) v = v → N.P (Icc (-(d / ε)) (d / ε)) v = v := by
  let f (k : Space3) := max ε (e k)
  have hf : Measurable f := measurable_const.max he
  have hSupport' (i : s) : ∀ᵐ k ∂volume, f k ≠ w i → u i k = 0 := by
    filter_upwards [hSupport i] with k hk
    exact fun h => hk (fun heq => h (by simp [f, heq, max_eq_right (hw i)]))
  obtain ⟨B', hLawB', hActB'⟩ := faceSelectedStepRestricted_exists F hu hf hSupport'
  have hSame (t : ℝ) : B.bounded (wave t) = B'.bounded (wave t) := by
    apply onTotal (faceSelectedExp_total F u s)
    intro c
    rw [hB, hActB']
  have hσMeas : Measurable (fun _ : Space3 => σ) := measurable_const
  obtain ⟨N, hLawN, hActN⟩ := faceSelectedStepRestricted_exists F hu hσMeas
    (w := fun _ => σ) (fun i => ae_of_all _ fun _ h => (h rfl).elim)
  refine ⟨N, hActN, fun v hv => ?_⟩
  have hB' : B'.P (Iic d) v = v :=
    (faceProjection_eq_of_wave (fun t q => DFunLike.congr_fun (hSame t) q)
      measurableSet_Iic v).symm.trans hv
  have hV : (faceStepEnergy F hf).P (Iic d) (v : H.E) = (v : H.E) := by
    apply projectionFixed _ measurableSet_Iic
    rw [← hLawB']
    exact (faceProjection_fixed_ae B' measurableSet_Iic v).mp hB'
  apply projectionFixed N measurableSet_Icc
  rw [hLawN]
  apply (faceProjection_fixed_ae _ measurableSet_Icc (v : H.E)).mp
  apply faceStepProjection_imp F hf hσMeas measurableSet_Iic measurableSet_Icc _ _ hV
  intro n k hk
  have hSum : ε * (n : ℝ) ≤ (faceStepEnergyShell f hf).value n k := by
    change ε * (n : ℝ) ≤ ∑ j : Fin n, f (k j)
    calc
      ε * (n : ℝ) = ∑ _j : Fin n, ε := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  have hn : (n : ℝ) ≤ d / ε :=
    (le_div_iff₀ hε).2 ((mul_comm _ _).trans_le (hSum.trans hk))
  have habs : |(faceStepEnergyShell (fun _ => σ) hσMeas).value n k| ≤ d / ε := by
    change |∑ _j : Fin n, σ| ≤ d / ε
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg n) hσ).trans hn
  exact abs_le.mp habs

end QG.Scalar.Laboratory
