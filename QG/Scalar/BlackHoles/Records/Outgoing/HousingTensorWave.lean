import QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
import QG.Scalar.Scattering.PhaseSpace.Spectator
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The canonical permutation formula has continuous L² representatives
in each sector and spin, on both inputs of the physical Fock split. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Boson Recognition Witness
open QG.Canonical.BH.Driven QG.Scalar.Fields

open private productClass productClass_ae productClass_inner
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

private abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private abbrev ProductShellL2 (a b : ℕ) :=
  Lp ℂ 2 ((volume : Measure (Shell a)).prod (volume : Measure (Shell b)))

private def shellProductLM (a b : ℕ) : ShellL2 a →ₗ[ℂ] ShellL2 b →ₗ[ℂ] ProductShellL2 a b where
  toFun f :=
    { toFun := productClass f
      map_add' := fun g h => by
        apply Lp.ext
        filter_upwards [productClass_ae f (g+h), productClass_ae f g, productClass_ae f h,
          Lp.coeFn_add (productClass f g) (productClass f h),
          (Measure.quasiMeasurePreserving_snd
            (μ := volume) (ν := volume)).ae (Lp.coeFn_add g h)] with p h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply, h₁, h₂, h₃, h₄, h₅, mul_add]
      map_smul' := fun k g => by
        apply Lp.ext
        filter_upwards [productClass_ae f (k • g), productClass_ae f g,
          Lp.coeFn_smul k (productClass f g),
          (Measure.quasiMeasurePreserving_snd
            (μ := volume) (ν := volume)).ae (Lp.coeFn_smul k g)] with p h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, RingHom.id_apply, h₁, h₂, h₃, h₄, smul_eq_mul]
        ring }
  map_add' f g := by
    ext h : 1
    apply Lp.ext
    filter_upwards [productClass_ae (f+g) h, productClass_ae f h, productClass_ae g h,
      Lp.coeFn_add (productClass f h) (productClass g h),
      (Measure.quasiMeasurePreserving_fst
        (μ := volume) (ν := volume)).ae (Lp.coeFn_add f g)] with p h₁ h₂ h₃ h₄ h₅
    change productClass (f+g) h p = (productClass f h + productClass g h) p
    simp only [Pi.add_apply, h₁, h₂, h₃, h₄, h₅, add_mul]
  map_smul' k f := by
    ext h : 1
    apply Lp.ext
    filter_upwards [productClass_ae (k • f) h, productClass_ae f h,
      Lp.coeFn_smul k (productClass f h),
      (Measure.quasiMeasurePreserving_fst
        (μ := volume) (ν := volume)).ae (Lp.coeFn_smul k f)] with p h₁ h₂ h₃ h₄
    change productClass (k • f) h p = (k • productClass f h) p
    simp only [Pi.smul_apply, h₁, h₂, h₃, h₄, smul_eq_mul, mul_assoc]

private theorem shellProduct_norm (a b : ℕ) (f : ShellL2 a) (g : ShellL2 b) :
    ‖shellProductLM a b f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖productClass f g‖ ^ 2 = (‖f‖ * ‖g‖)^2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), productClass_inner, mul_pow,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact RCLike.ofReal_re _

private def shellProduct (a b : ℕ) : ShellL2 a →L[ℂ] ShellL2 b →L[ℂ] ProductShellL2 a b :=
  (shellProductLM a b).mkContinuous₂ 1 fun f g => by rw [shellProduct_norm, one_mul]

private def shellParts {a b n : ℕ} (h : a+b=n) (π : Equiv.Perm (Fin n))
    (k : Shell n) : Shell a × Shell b :=
  (k ∘ π ∘ Fin.cast h ∘ Fin.castAdd b, k ∘ π ∘ Fin.cast h ∘ Fin.natAdd a)

private theorem shellParts_preserving {a b n : ℕ} (h : a+b=n) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (shellParts h π) volume
      ((volume : Measure (Shell a)).prod (volume : Measure (Shell b))) := by
  subst n
  let e : Shell a × Shell b ≃ᵐ Shell (a+b) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Space3)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => Space3) finSumFinEquiv)
  have he : MeasurePreserving e
      ((volume : Measure (Shell a)).prod (volume : Measure (Shell b))) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (a+b) => Space3) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => Space3))
  convert he.symm.comp (shell_perm_preserving π) using 1
  funext k
  apply Prod.ext
  · funext i
    simp [shellParts, e, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    rfl
  · funext i
    simp [shellParts, e, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    rfl

variable {c : Constants} (x : Realized c)

open private outsideHilbert housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

private def waveCoordinate (i : WaveIndex) : x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure i) :=
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  (S.coordinate i).mkContinuous 1 fun v => by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((S.coordinate_sum v).tsum_eq ▸
        (S.coordinate_sum v).summable.le_tsum i (fun j _ => sq_nonneg _))

private theorem waveCoordinate_ae (i : WaveIndex) (v : x.H.E) :
    waveCoordinate x i v =ᵐ[waveMeasure i] fun k => x.F.wave i.1 v k i.2 :=
  (⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Sectors x.H).coordinate_ae i v

private def tensorWaveTerm {a b n : ℕ} (h : a+b=n) (π : Equiv.Perm (Fin n)) (σ : Spins n) :
    x.H.E →L[ℂ] x.H.E →L[ℂ] ShellL2 n :=
  let A := waveCoordinate x ⟨a, σ ∘ π ∘ Fin.cast h ∘ Fin.castAdd b⟩
  let B := waveCoordinate x ⟨b, σ ∘ π ∘ Fin.cast h ∘ Fin.natAdd a⟩
  let P := (Lp.compMeasurePreservingₗᵢ ℂ _ (shellParts_preserving h π)).toContinuousLinearMap
  LinearMap.mkContinuous₂
    { toFun := fun v => (P.comp (shellProduct a b (A v))).comp B
      map_add' := fun u v => by ext w : 1; simp
      map_smul' := fun k v => by ext w : 1; simp }
    (‖A‖ * ‖B‖) (fun u v => by
      change ‖P (productClass (A u) (B v))‖ ≤ _
      rw [show ‖P (productClass (A u) (B v))‖ = ‖productClass (A u) (B v)‖ from
        (Lp.compMeasurePreservingₗᵢ ℂ _ (shellParts_preserving h π)).norm_map _]
      change ‖shellProductLM a b (A u) (B v)‖ ≤ _
      rw [shellProduct_norm]
      refine (mul_le_mul (A.le_opNorm u) (B.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring)

private theorem tensorWaveTerm_ae {a b n : ℕ} (h : a+b=n) (π : Equiv.Perm (Fin n))
    (σ : Spins n) (v w : x.H.E) :
    tensorWaveTerm x h π σ v w =ᵐ[volume] fun k =>
      x.F.wave a v (k ∘ π ∘ Fin.cast h ∘ Fin.castAdd b)
        (σ ∘ π ∘ Fin.cast h ∘ Fin.castAdd b) *
      x.F.wave b w (k ∘ π ∘ Fin.cast h ∘ Fin.natAdd a)
        (σ ∘ π ∘ Fin.cast h ∘ Fin.natAdd a) := by
  let i : WaveIndex := ⟨a, σ ∘ π ∘ Fin.cast h ∘ Fin.castAdd b⟩
  let j : WaveIndex := ⟨b, σ ∘ π ∘ Fin.cast h ∘ Fin.natAdd a⟩
  let P := shellParts_preserving h π
  have h₁ := Lp.coeFn_compMeasurePreserving (productClass (waveCoordinate x i v)
    (waveCoordinate x j w)) P
  have h₂ := P.quasiMeasurePreserving.ae <|
    productClass_ae (waveCoordinate x i v) (waveCoordinate x j w)
  have h₃ := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell a))) (ν := (volume : Measure (Shell b)))).ae
      (waveCoordinate_ae x i v)
  have h₄ := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Shell a))) (ν := (volume : Measure (Shell b)))).ae
      (waveCoordinate_ae x j w)
  filter_upwards [h₁, h₂, P.quasiMeasurePreserving.ae h₃, P.quasiMeasurePreserving.ae h₄]
    with k hk₁ hk₂ hk₃ hk₄
  exact hk₁.trans (hk₂.trans (congrArg₂ (· * ·) hk₃ hk₄))

private theorem tensorCount_sum_le (n : ℕ) (m : Fin (n+1)) :
    m.val + (n-m.val) = n :=
  Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)

/-- In each spin entry the literal permutation average gives a
continuous bilinear map on the original pair of field inputs. -/
def tensorWaveL2 (n : ℕ) (σ : Spins n) : x.H.E →L[ℂ] x.H.E →L[ℂ] ShellL2 n :=
  ∑ m : Fin (n+1), ∑ π : Equiv.Perm (Fin n),
    ((Real.sqrt (n.choose m.val) : ℂ) / n.factorial) •
      tensorWaveTerm x (tensorCount_sum_le n m) π σ

theorem tensorWaveL2_ae (n : ℕ) (σ : Spins n) (v w : x.H.E) :
    tensorWaveL2 x n σ v w =ᵐ[volume] fun k => tensorWave v w n k σ := by
  classical
  let F (m : Fin (n+1)) (π : Equiv.Perm (Fin n)) : ShellL2 n :=
    ((Real.sqrt (n.choose m.val) : ℂ) / n.factorial) •
      tensorWaveTerm x (tensorCount_sum_le n m) π σ v w
  have h0 := Lp.coeFn_finsetSum Finset.univ (fun m => ∑ π, F m π)
  have h1 (m : Fin (n+1)) := Lp.coeFn_finsetSum Finset.univ (F m)
  have h2 (m : Fin (n+1)) (π : Equiv.Perm (Fin n)) :=
    (Lp.coeFn_smul ((Real.sqrt (n.choose m.val) : ℂ) / n.factorial)
      (tensorWaveTerm x (tensorCount_sum_le n m) π σ v w)).trans
      ((tensorWaveTerm_ae x (tensorCount_sum_le n m) π σ v w).const_smul _)
  simp only [tensorWaveL2, sum_apply, smul_apply]
  change ⇑(∑ m, ∑ π, F m π) =ᵐ[volume] _
  filter_upwards [h0, ae_all_iff.mpr h1, ae_all_iff.mpr fun m => ae_all_iff.mpr (h2 m)]
    with k hk hkm hkπ
  simp only [hk, Finset.sum_apply, hkm, tensorWave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun π _ => ?_
  exact hkπ m π

/-- The canonical wave identity extends from the total coherent
families to every pair in the two physical frequency subspaces. -/
theorem housingFrequencySplit_wave_of_coherent (R : ℝ)
    (hc : ∀ f g n,
      x.F.wave n ((housingFrequencySplit x R).pair
        (housingHighCoherent x R f) (housingLowCoherent x R g)) =ᵐ[volume]
      tensorWave (housingHighCoherent x R f : x.H.E)
        (housingLowCoherent x R g : x.H.E) n)
    (a : (housingHighFock x R).E) (b : (housingLowFock x R).E) (n : ℕ) :
    x.F.wave n ((housingFrequencySplit x R).pair a b) =ᵐ[volume]
      tensorWave (a : x.H.E) (b : x.H.E) n := by
  let J := housingFrequencySplit x R
  apply (ae_all_iff.mpr fun σ : Spins n => ?_).mono
  · intro k hk
    exact funext hk
  let A := waveCoordinate x ⟨n, σ⟩
  let T := tensorWaveL2 x n σ
  have hcoh (f g : ValidAmp) :
      A (J.pair (housingHighCoherent x R f) (housingLowCoherent x R g)) =
        T (housingHighCoherent x R f : x.H.E) (housingLowCoherent x R g : x.H.E) := by
    apply Lp.ext
    have hw : (fun k => x.F.wave n (J.pair (housingHighCoherent x R f)
        (housingLowCoherent x R g)) k σ) =ᵐ[volume]
        fun k => tensorWave (housingHighCoherent x R f : x.H.E)
          (housingLowCoherent x R g : x.H.E) n k σ :=
      (hc f g n).mono fun _ hk => congrFun hk σ
    exact (waveCoordinate_ae x ⟨n, σ⟩ _).trans
      (hw.trans (tensorWaveL2_ae x n σ _ _).symm)
  have ha (v : (housingHighFock x R).E) (g : ValidAmp) :
      A (J.pair v (housingLowCoherent x R g)) = T v (housingLowCoherent x R g : x.H.E) := by
    let b₀ := housingLowCoherent x R g
    have he : A.comp (pairWith J b₀) =
        (T.flip (b₀ : x.H.E)).comp (sharpOffBand (housingSectors x) (housingFrequencyBand (c := c) R)).subtypeL := by
      apply onTotal (housingHighCoherent_total x R)
      exact fun f => hcoh f g
    exact DFunLike.congr_fun he v
  have hb : A.comp (pairWith (swapLegs J) a) =
      (T a).comp (sharpOffBand (housingSectors x) (housingFrequencyBand (c := c) R)ᶜ).subtypeL := by
    apply onTotal (housingLowCoherent_total x R)
    exact ha a
  have he : A (J.pair a b) = T (a : x.H.E) (b : x.H.E) :=
    DFunLike.congr_fun hb b
  exact (waveCoordinate_ae x ⟨n, σ⟩ _).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun u : ShellL2 n => (u : Shell n → ℂ)) he)).trans
      (tensorWaveL2_ae x n σ (a : x.H.E) (b : x.H.E)))

end QG.Scalar.Records
