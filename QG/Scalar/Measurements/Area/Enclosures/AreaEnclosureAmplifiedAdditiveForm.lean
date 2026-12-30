import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedMixedRoot

/-! The exact mixed additive root on the unrestricted coherent occupation form domain. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral Matrix
open scoped InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory.Enlargement

open private screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

variable {H : Hilbert} {hbar : ℝ}

private def logBandProject (KR : Spectrum areaEnclosureScreenHilbert) (m : ℕ) :
    dialScreen →L[ℂ] dialScreen := (amplifiedLogSpectrum KR).P (band freq m)

private theorem logBandProject_limit (KR : Spectrum areaEnclosureScreenHilbert) (a : dialScreen) :
    Tendsto (fun m => logBandProject KR m a) atTop (𝓝 a) :=
  bandLimit (amplifiedLogSpectrum KR) freqMeas a

private theorem logBandProject_support (KR : Spectrum areaEnclosureScreenHilbert) (m : ℕ)
    (a : dialScreen) : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law (logBandProject KR m a),
      k ∈ band freq m := by
  rw [logBandProject, projLaw _ (bandMeas freqMeas m)]
  exact ae_restrict_mem (bandMeas freqMeas m)

private theorem logBandProject_root (KR : Spectrum areaEnclosureScreenHilbert) (m : ℕ)
    {a p : dialScreen} (hp : Graph (positiveMomentRoot KR) a p) :
    Graph (positiveMomentRoot KR) (logBandProject KR m a) (logBandProject KR m p) := by
  let s : Set ℝ := (Real.log ∘ amplifiedWeight) ⁻¹' (band freq m)
  have hs : MeasurableSet s := (Real.measurable_log.comp amplifiedWeight_measurable) (bandMeas freqMeas m)
  have he : logBandProject KR m = KR.P s := rfl
  rw [he, ← boundedInd KR hs]
  have hf : Measurable (fun k : ℝ => (Real.sqrt (max 0 k) : ℂ)) := by fun_prop
  exact boundedPreserves hf (indBB hs) hp

private theorem cauchySeq_of_inner_limit (r : ℕ → H.E) (z : ℂ)
    (h : ∀ q₁ q₂ : ℕ × ℕ → ℕ, Tendsto q₁ atTop atTop → Tendsto q₂ atTop atTop →
      Tendsto (fun p => ⟪r (q₁ p),r (q₂ p)⟫_ℂ) atTop (𝓝 z)) : CauchySeq r := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.mpr fun j => (eventually_ge_atTop (j,0)).mono fun _ hp => hp.1
  have hs : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.mpr fun j => (eventually_ge_atTop (0,j)).mono fun _ hp => hp.2
  have hre (q₁ q₂) (h₁ : Tendsto q₁ atTop atTop) (h₂ : Tendsto q₂ atTop atTop) :
      Tendsto (fun p => (⟪r (q₁ p),r (q₂ p)⟫_ℂ).re) atTop (𝓝 z.re) :=
    (Complex.continuous_re.tendsto _).comp (h q₁ q₂ h₁ h₂)
  have hsq := ((hre _ _ hf hf).sub ((hre _ _ hf hs).const_mul 2)).add (hre _ _ hs hs)
  have h0 : z.re - 2 * z.re + z.re = 0 := by ring
  rw [h0] at hsq
  have hd : Tendsto (fun p : ℕ × ℕ => dist (r p.1) (r p.2) ^ 2) atTop (𝓝 0) := by
    apply hsq.congr
    intro p
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) (r p.1), norm_sq_eq_re_inner (𝕜 := ℂ) (r p.2)]
    rfl
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hd
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro p
  exact Real.sqrt_sq (dist_nonneg)

set_option maxHeartbeats 1600000 in
private theorem amplifiedOccupation_additiveRoot_limit (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E))) (n : ℕ)
    {a p : dialScreen} (hp : Graph (positiveMomentRoot KR) a p) :
    ∃ (r : H.E) (rm : ℕ → H.E),
      Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n a) r ∧
      (∀ m, Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n (logBandProject KR m a)) (rm m)) ∧
      Tendsto rm atTop (𝓝 r) := by
  let am (m : ℕ) := logBandProject KR m a
  let pm (m : ℕ) := logBandProject KR m p
  obtain ⟨rm,hrm⟩ := Classical.axiomOfChoice fun m => amplifiedOccupation_boundedAdditiveRoot F KR W
    hW hGraph n m (am m) (logBandProject_support KR m a)
  let c : ℂ := (n : ℂ) / n.factorial
  have hpL := logBandProject_limit KR p
  have haL := logBandProject_limit KR a
  let : CompleteSpace H.E := H.complete
  have hC : CauchySeq rm := by
    apply cauchySeq_of_inner_limit rm (c * (⟪p,p⟫_ℂ * ⟪a,a⟫_ℂ ^ (n-1)))
    intro q₁ q₂ h₁ h₂
    have hb := ((hpL.comp h₁).inner (𝕜 := ℂ) (hpL.comp h₂)).mul
      (((haL.comp h₁).inner (𝕜 := ℂ) (haL.comp h₂)).pow (n-1))
    apply (hb.const_mul c).congr
    intro k
    exact (amplifiedOccupation_boundedAdditive_pair F KR W hW hGraph n (q₂ k)
      (logBandProject_support KR _ a) (logBandProject_root KR _ hp) (logBandProject_root KR _ hp)
      (hrm _) (hrm _)).symm
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨r,rm,?_,hrm,hr⟩
  have haOcc : Tendsto (fun m => screenExpOccupation F n (am m)) atTop
      (𝓝 (screenExpOccupation F n a)) :=
    ((F.number.P ({(n : ℝ)} : Set ℝ)).continuous.tendsto _).comp
      (((screenExp_continuous F).tendsto a).comp haL)
  exact graphLimit (multClosed W (amplifiedAdditiveRoot_symbol_measurable n)) haOcc hr
    (Eventually.of_forall hrm)

set_option maxHeartbeats 1600000 in
/-- Every label in the maximal one-particle positive-part form domain
has an amplified additive root. The mixed pairing retains the exact
occupation normalization after removing spectral cuts. -/
theorem amplifiedOccupation_additiveRoot_pair (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E))) (n : ℕ)
    {a b ap bp : dialScreen}
    (hap : Graph (positiveMomentRoot KR) a ap) (hbp : Graph (positiveMomentRoot KR) b bp) :
    ∃ ra rb : H.E, Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n a) ra ∧
      Graph (amplifiedAdditiveRoot W n) (screenExpOccupation F n b) rb ∧
      ⟪ra,rb⟫_ℂ = ((n : ℂ) / n.factorial) * (⟪ap,bp⟫_ℂ * ⟪a,b⟫_ℂ ^ (n-1)) := by
  obtain ⟨ra,ram,hra,hram,har⟩ := amplifiedOccupation_additiveRoot_limit F KR W hW hGraph n hap
  obtain ⟨rb,rbm,hrb,hrbm,hbr⟩ := amplifiedOccupation_additiveRoot_limit F KR W hW hGraph n hbp
  refine ⟨ra,rb,hra,hrb,?_⟩
  apply tendsto_nhds_unique (har.inner (𝕜 := ℂ) hbr)
  have hp := (logBandProject_limit KR ap).inner (𝕜 := ℂ) (logBandProject_limit KR bp)
  have hv := (logBandProject_limit KR a).inner (𝕜 := ℂ) (logBandProject_limit KR b)
  apply ((hp.mul (hv.pow (n-1))).const_mul ((n : ℂ) / n.factorial)).congr
  intro m
  exact (amplifiedOccupation_boundedAdditive_pair F KR W hW hGraph n m
    (logBandProject_support KR m b) (logBandProject_root KR m hbp) (logBandProject_root KR m hap)
    (hrbm m) (hram m)).symm

set_option maxHeartbeats 1600000 in
/-- The squared norm of the exact amplified additive root on any finite
mixed coherent occupation is the additive one-leg quadratic form. -/
theorem amplifiedOccupation_additiveForm (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E))) (n : ℕ)
    {ι : Type*} [Fintype ι] (a p : ι → dialScreen)
    (hp : ∀ i, Graph (positiveMomentRoot KR) (a i) (p i)) (d : ι → ℂ) :
    ∃ r : H.E, Graph (amplifiedAdditiveRoot W n)
      (∑ i, d i • screenExpOccupation F n (a i)) r ∧
      ‖r‖ ^ 2 = coherentOccupationForm n a p d := by
  have hExist (i : ι) : ∃ r : H.E, Graph (amplifiedAdditiveRoot W n)
      (screenExpOccupation F n (a i)) r := by
    obtain ⟨r,s,hr,hs,h⟩ := amplifiedOccupation_additiveRoot_pair F KR W hW hGraph n (hp i) (hp i)
    exact ⟨r,hr⟩
  choose r hr using hExist
  have hGram : Matrix.gram ℂ r = coherentOccupationFormMatrix n a p := by
    ext i j
    obtain ⟨ri,rj,hi,hj,he⟩ := amplifiedOccupation_additiveRoot_pair F KR W hW hGraph n (hp i) (hp j)
    rw [Matrix.gram_apply, coherentOccupationFormMatrix_apply,
      graphUnique (hr i) hi, graphUnique (hr j) hj, he]
  let G := (amplifiedAdditiveRoot W n).graph
  have hsum : (∑ i, d i • (screenExpOccupation F n (a i), r i)) ∈ G :=
    G.sum_mem (fun i _ => G.smul_mem _ (graphMem.mp (hr i)))
  have he : (∑ i, d i • (screenExpOccupation F n (a i), r i)) =
      (∑ i, d i • screenExpOccupation F n (a i), ∑ i, d i • r i) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  rw [he] at hsum
  refine ⟨∑ i, d i • r i, graphMem.mpr hsum, ?_⟩
  rw [coherentOccupationForm, ← hGram, Matrix.star_dotProduct_gram_mulVec,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

end QG.Scalar.Laboratory.Enlargement
