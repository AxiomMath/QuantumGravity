import QG.Scalar.Scattering.Reserves.ReserveCellFibre
import QG.Scalar.Scattering.Reserves.ReserveClosed

/-! Pairing preservation for the concrete spatial fibre embedding. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open Canonical.CellFrame (fibreInner)
open private reserveColumn reserveColumn_profile from QG.Scalar.Scattering.Reserves.ReserveClosed
open private profileAmplitude profileAmplitude_return profileAmplitude_measurable from QG.Scalar.Scattering.Reserves.ReserveSpatialEmbedding

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n l : ℕ}

private def spinSq {n : ℕ} (u : Spins n → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

private def spinLin {n : ℕ} (u v : Spins n → ℂ) (z : ℂ) : Spins n → ℂ := u + z • v

private theorem spinPair_polarize {n : ℕ} (u v : Spins n → ℂ) :
    spinPair u v = ((spinSq (spinLin u v 1) : ℂ) - (spinSq (spinLin u v (-1)) : ℂ) +
      ((spinSq (spinLin u v (-Complex.I)) : ℂ) - (spinSq (spinLin u v Complex.I) : ℂ)) * Complex.I) / 4 := by
  let U : PiLp 2 (fun _ : Spins n => ℂ) := WithLp.toLp 2 u
  let V : PiLp 2 (fun _ : Spins n => ℂ) := WithLp.toLp 2 v
  have hp := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) U V
  simp only [← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2] at hp
  simpa [U, V, spinSq, spinLin, spinPair, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.I, sub_eq_add_neg, mul_comm] using hp

private theorem integral_spinPair_polarize {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : X → Spins n → ℂ)
    (h₁ : Integrable (fun q => spinSq (spinLin (u q) (v q) 1)) μ)
    (h₂ : Integrable (fun q => spinSq (spinLin (u q) (v q) (-1))) μ)
    (h₃ : Integrable (fun q => spinSq (spinLin (u q) (v q) (-Complex.I))) μ)
    (h₄ : Integrable (fun q => spinSq (spinLin (u q) (v q) Complex.I)) μ) :
    (∫ q, spinPair (u q) (v q) ∂μ) =
      (((∫ q, spinSq (spinLin (u q) (v q) 1) ∂μ) : ℂ) -
        ((∫ q, spinSq (spinLin (u q) (v q) (-1)) ∂μ) : ℂ) +
        (((∫ q, spinSq (spinLin (u q) (v q) (-Complex.I)) ∂μ) : ℂ) -
          ((∫ q, spinSq (spinLin (u q) (v q) Complex.I) ∂μ) : ℂ)) * Complex.I) / 4 := by
  simp_rw [spinPair_polarize (u _) (v _)]
  have h₁' : Integrable (fun q => (spinSq (spinLin (u q) (v q) 1) : ℂ)) μ := h₁.ofReal
  have h₂' : Integrable (fun q => (spinSq (spinLin (u q) (v q) (-1)) : ℂ)) μ := h₂.ofReal
  have h₃' : Integrable (fun q => (spinSq (spinLin (u q) (v q) (-Complex.I)) : ℂ)) μ := h₃.ofReal
  have h₄' : Integrable (fun q => (spinSq (spinLin (u q) (v q) Complex.I) : ℂ)) μ := h₄.ofReal
  have hA : Integrable (fun q => (spinSq (spinLin (u q) (v q) 1) : ℂ) -
      (spinSq (spinLin (u q) (v q) (-1)) : ℂ)) μ := h₁'.sub h₂'
  have hB : Integrable (fun q => ((spinSq (spinLin (u q) (v q) (-Complex.I)) : ℂ) -
      (spinSq (spinLin (u q) (v q) Complex.I) : ℂ)) * Complex.I) μ := (h₃'.sub h₄').mul_const _
  rw [integral_div, integral_add hA hB, integral_mul_const, integral_sub h₁' h₂', integral_sub h₃' h₄']

private theorem reserveSpatialEmbedding_lin (p : Profile c M ϑ j) (h : l + 1 = 2 + n)
    (u v : ShapeField (2+n)) (z : ℂ) (P : Space3) (q : Shell l) :
    reserveSpatialEmbedding p h (fun P q => spinLin (u P q) (v P q) z) P q =
      spinLin (reserveSpatialEmbedding p h u P q) (reserveSpatialEmbedding p h v P q) z := by
  funext i
  change reserveSpatialEmbedding p h (fun P q => spinLin (u P q) (v P q) z) P q i =
    reserveSpatialEmbedding p h u P q i + z * reserveSpatialEmbedding p h v P q i
  simp only [reserveSpatialEmbedding]
  rw [reserveColumn_profile p (fun P q => spinLin (u P q) (v P q) z),
    reserveColumn_profile p u, reserveColumn_profile p v]
  unfold spinLin
  rw [map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem ae_reserveSpatialEmbedding_aestronglyMeasurable (p : Profile c M ϑ j)
    (h : l + 1 = 2 + n) (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i)) :
    ∀ᵐ P : Space3 ∂volume, ∀ i, AEStronglyMeasurable (fun q => reserveSpatialEmbedding p h u P q i) volume := by
  have hcart : ∀ᵐ k : Shell (2+n) ∂volume, massShell (c.hbar • k) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne').ae
      (ae_shell_massShell c (by omega))
  filter_upwards [ae_spatialShell_of_ae c h hcart] with P hP i
  have hg : Measurable (fun q : Shell l => spatialShell c P h q) :=
    (measurable_spatialShell c h).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable (fun q : Shell l => (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (occupationRadialReturn ϑ (profileAmplitude p u)) (spatialShell c P h q) i) :=
    measurable_const.mul ((measurable_cartesian_component c (measurable_occupationRadialReturn ϑ
      (profileAmplitude_measurable p u hu) i)).comp hg)
  refine hF.aestronglyMeasurable.congr (hP.mono fun q hq => ?_)
  simp only [reserveSpatialEmbedding, cartesian, profileAmplitude_return p u hq]

private theorem ae_reserveSpatialEmbedding_integral_sq (p : Profile c M ϑ j)
    (h : l + 1 = 2 + n) (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i))
    (hs : ∀ P q, SpinScreened q (u P q)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ i, MemLp (fun q => u P q i) 2 (occupationRestMeasure n)) →
      Integrable (fun q : Shell l => spinSq (reserveSpatialEmbedding p h u P q)) volume ∧
      (∫ q : Shell l, spinSq (reserveSpatialEmbedding p h u P q)) =
        ∫ q, spinSq (u P q) ∂occupationRestMeasure n := by
  filter_upwards [ae_reserveSpatialEmbedding_norm_sq p h u hu hs,
    ae_reserveSpatialEmbedding_aestronglyMeasurable p h u hu] with P hN hM hP hL
  have ha : AEStronglyMeasurable (fun q => spinSq (reserveSpatialEmbedding p h u P q)) volume :=
    (Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Spins (2+n))) fun i _ =>
      (hM i).norm.pow 2).congr (ae_of_all _ fun q => by simp only [spinSq, Finset.sum_apply, Pi.pow_apply])
  have hi : Integrable (fun q => spinSq (u P q)) (occupationRestMeasure n) :=
    integrable_finsetSum _ fun i _ => (hL i).integrable_norm_pow (by decide)
  have hn {a : ℕ} (u : Spins a → ℂ) : 0 ≤ spinSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := hN hP
  change (∫⁻ q, ENNReal.ofReal (spinSq (reserveSpatialEmbedding p h u P q))) =
    ∫⁻ q, ENNReal.ofReal (spinSq (u P q)) ∂occupationRestMeasure n at he
  have hf : HasFiniteIntegral (fun q => spinSq (reserveSpatialEmbedding p h u P q)) volume := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hn _), he]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hn _)).mp hi.2
  refine ⟨⟨ha, hf⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hn _) ha,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hn _) hi.aestronglyMeasurable, he]

/-- Pairing preservation, in the canonical Cartesian fibre and in the
physical rest measure at one occupation. -/
theorem ae_reserveSpatialFibreColumn_inner_eq (p : Profile c M ϑ j) (h : l + 1 = 2 + n)
    (u v : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i))
    (hv : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => v z.1 z.2 i))
    (hsu : ∀ P q, SpinScreened q (u P q)) (hsv : ∀ P q, SpinScreened q (v P q)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ i, MemLp (fun q => u P q i) 2 (occupationRestMeasure n)) →
      (∀ i, MemLp (fun q => v P q i) 2 (occupationRestMeasure n)) →
      fibreInner (reserveSpatialFibreColumn p u P) (reserveSpatialFibreColumn p v P) =
        ∫ q, spinPair (u P q) (v P q) ∂occupationRestMeasure n := by
  let f (z : ℂ) : ShapeField (2+n) := fun P q => spinLin (u P q) (v P q) z
  have hF (z : ℂ) (i : Spins (2+n)) : Measurable (fun x : Space3 × Shell (2+n) => f z x.1 x.2 i) :=
    (hu i).add (measurable_const.mul (hv i))
  have hS (z : ℂ) (P : Space3) (q : Shell (2+n)) : SpinScreened q (f z P q) :=
    fun l i => Boson.screen_add (hsu P q l i) (Boson.screen_smul z (hsv P q l i))
  have hf (z : ℂ) := ae_reserveSpatialEmbedding_integral_sq p h (f z) (hF z) (hS z)
  filter_upwards [hf 1, hf (-1), hf (-Complex.I), hf Complex.I] with P h₁ h₂ h₃ h₄ hP hU hV
  have hLp (z : ℂ) (i : Spins (2+n)) : MemLp (fun q => f z P q i) 2 (occupationRestMeasure n) :=
    (hU i).add ((hV i).const_smul z)
  have hrest (z : ℂ) : Integrable (fun q => spinSq (f z P q)) (occupationRestMeasure n) :=
    integrable_finsetSum _ fun i _ => (hLp z i).integrable_norm_pow (by decide)
  obtain ⟨h₁i,h₁e⟩ := h₁ hP (hLp 1)
  obtain ⟨h₂i,h₂e⟩ := h₂ hP (hLp (-1))
  obtain ⟨h₃i,h₃e⟩ := h₃ hP (hLp (-Complex.I))
  obtain ⟨h₄i,h₄e⟩ := h₄ hP (hLp Complex.I)
  simp only [f, reserveSpatialEmbedding_lin] at h₁i h₂i h₃i h₄i h₁e h₂e h₃e h₄e
  rw [reserveSpatialFibreColumn_inner p u v P h]
  change (∫ q, spinPair (reserveSpatialEmbedding p h u P q) (reserveSpatialEmbedding p h v P q)) = _
  rw [integral_spinPair_polarize _ _ h₁i h₂i h₃i h₄i,
    integral_spinPair_polarize _ _ (hrest 1) (hrest (-1)) (hrest (-Complex.I)) (hrest Complex.I)]
  simp only [integral_complex_ofReal, h₁e, h₂e, h₃e, h₄e]

end QG.Scalar.Scattering
