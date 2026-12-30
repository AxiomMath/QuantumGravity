import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountMixedRegulator
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountPropagation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberColour

/-! The signed full-shell wait on joint energy and occupation graphs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open Canonical.CellRegion Canonical.RadialDelay
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

variable {H : Hilbert} {E N X : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}

private theorem trial_wait_graph_inverse_contraction {S : Spectrum H} (hS : S.nonnegative)
    (m : ℕ) (v : H.E) : ‖graphInverse S m v‖ ≤ ‖v‖ :=
  ((graphInverse S m).le_of_opNorm_le
    (inversePowerAt hS (Nat.cast_nonneg m)).2 v).trans_eq (one_mul _)

/-- Two-sided homogeneous energy comparison supplies the duration-uniform
shifted energy bound used in the count induction. -/
theorem trial_wait_energy_from_homogeneous (hE : E.nonnegative) (p : ℕ)
    {C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hForward : ∀ v w, Graph (E.mult (fun e => ((|e|^p : ℝ) : ℂ))) v w →
      ∃ y, Graph (X.mult (fun e => ((|e|^p : ℝ) : ℂ))) v y ∧ ‖y‖ ≤ C₁*‖w‖)
    (hReverse : ∀ v w, Graph (X.mult (fun e => ((|e|^p : ℝ) : ℂ))) v w →
      ∃ y, Graph (E.mult (fun e => ((|e|^p : ℝ) : ℂ))) v y ∧ ‖y‖ ≤ C₂*‖w‖) :
    ∀ t z, ∃ y, (movingOrderedFreeGroup X).U t (graphInverse E p z) = graphInverse E p y ∧
      ‖y‖ ≤ (2^p*(1+C₂*C₁))*‖z‖ := by
  intro t z
  let U := (movingOrderedFreeGroup X).U t
  let v := graphInverse E p z
  let f (e : ℝ) : ℂ := ((|e|^p : ℝ) : ℂ)
  have hf : Measurable f := by unfold f; fun_prop
  have hv := (graphInverse_iff hE p v z).mpr rfl
  have hDom₁ : ∀ᵐ e ∂E.law v, ‖f e‖ ≤ 1 * ‖powerSymbol p e‖ := by
    filter_upwards [positiveAE hE v] with e he
    change ‖((|e|^p : ℝ) : ℂ)‖ ≤ 1 * ‖powerSymbol p e‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), powerSymbol,
      Complex.norm_real, Real.rpow_natCast, Real.norm_of_nonneg (by positivity), abs_of_nonneg he,one_mul]
    exact pow_le_pow_left₀ he (by linarith) _
  obtain ⟨w,hw,hwN⟩ := graphOfDomination hf (powerMeas p) hv zero_le_one hDom₁
  obtain ⟨x,hx,hxN⟩ := hForward _ _ hw
  have hx' : Graph (X.mult f) (U v) (U x) := boundedPreserves hf (waveBB t) hx
  obtain ⟨u,hu,huN⟩ := hReverse _ _ hx'
  have hId : Graph (E.mult (1 : ℝ → ℂ)) (U v) (U v) := by
    simpa only [boundedOne] using graphBounded E bbOne (U v)
  have hDom₂ : ∀ᵐ e ∂E.law (U v), ‖powerSymbol p e‖ ≤ (2 : ℝ)^p * ‖((1 : ℝ → ℂ)+f) e‖ := by
    filter_upwards [positiveAE hE (U v)] with e he
    simp only [powerSymbol, Real.rpow_natCast, Pi.add_apply, Pi.one_apply, f,
      abs_of_nonneg he, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1+e)^p)]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    rcases le_total e 1 with he₁ | he₁
    · exact (pow_le_pow_left₀ (by positivity) (show 1+e ≤ 2 by linarith) p).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg he _)))
    · calc
        _ ≤ (2*e)^p := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^p * e^p := mul_pow _ _ _
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  obtain ⟨y,hy,hyN⟩ := graphOfDomination (powerMeas p) (bbOne.1.add hf)
    (graphAdd bbOne.1 hf hId hu) (by positivity) hDom₂
  refine ⟨y, (graphInverse_iff hE p _ y).mp hy, hyN.trans ?_⟩
  have huPrice : ‖u‖ ≤ C₂*C₁*‖z‖ := by
    rw [U.norm_map] at huN
    exact huN.trans (mul_le_mul_of_nonneg_left (hxN.trans (mul_le_mul_of_nonneg_left
      (hwN.trans_eq (one_mul _)) h₁)) h₂) |>.trans_eq (mul_assoc _ _ _).symm
  calc
    _ ≤ (2 : ℝ)^p*(‖U v‖+‖u‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 : ℝ)^p*(‖z‖+(C₂*C₁)*‖z‖) := by
      rw [U.norm_map]
      exact mul_le_mul_of_nonneg_left (add_le_add (trial_wait_graph_inverse_contraction hE p z)
        huPrice) (by positivity)
    _ = _ := by ring

/-- Both signs of the full wait obey the joint graph estimate. Each
occupation order adds two energy powers and one power of the time bound
when the free energy graph constants are uniform over signed times. -/
theorem trial_full_signed_count_wait (hE : E.nonnegative) (hN : N.nonnegative)
    (D : TrialShellBounds E A a ζ) (hζ : ζ < 1) (hX : X.operator = D.operator)
    (hEN : ∀ p m, Commute (graphInverse E p) (graphInverse N m))
    (hBE : ∀ (m L p : ℕ), Commute (N.bounded (trialCountPowerClip L m)) (graphInverse E p))
    (hBP : ∀ (m L i : ℕ), Commute (N.bounded (trialCountPowerClip L m)) (E.P (trialShell a i)))
    (K : ℕ → ℕ → ℕ → ℝ) (hK : ∀ m p, Summable (K m p))
    (hNorm : ∀ (m p L i : ℕ), let B := N.bounded (trialCountPowerClip L (m+1))
      ‖trialShellEnergyWeight E a i p * ((B*A i-A i*B)*graphInverse N m) *
        graphInverse E (p+2)‖ ≤ K m p i)
    {T : ℝ} (hT : 0 ≤ T) (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (hEnergy : ∀ p t, |t| ≤ T → ∀ z, ∃ y,
      (movingOrderedFreeGroup X).U t (graphInverse E p z) = graphInverse E p y ∧
      ‖y‖ ≤ F p * ‖z‖) :
    ∀ m p t, |t| ≤ T → ∀ z, ∃ y,
      (movingOrderedFreeGroup X).U t ((graphInverse E (p+2*m) * graphInverse N m) z) =
        (graphInverse E p * graphInverse N m) y ∧
      ‖y‖ ≤ trialCountWaitPrice F (fun m p => ∑' j, K m p j) T m p * ‖z‖ := by
  let G := movingOrderedFreeGroup X
  let J := graphInverse E
  let W := graphInverse N
  let B (m L : ℕ) := N.bounded (trialCountPowerClip L m)
  have hStone : Stone X G.U := movingOrderedFreeGroup_stone X
  choose C hReg hCont hAction using fun m L => trial_full_regulator_action hE D hζ hX
    G hStone (B m L) (hBE m L 1)
  have hW₀ : W 0 = 1 := by
    ext v : 1
    exact ((graphInverse_iff hN 0 v v).mp
      (by simpa only [Nat.cast_zero] using (powerZero N v v).mpr rfl)).symm
  have hSelf (p m : ℕ) : IsSelfAdjoint (J p * W m) := by
    change star (J p * W m) = _
    rw [star_mul, (graphInverse_self hN m).star_eq, (graphInverse_self hE p).star_eq,
      (hEN p m).eq]
  have hDense (p m : ℕ) : DenseRange (J p * W m) :=
    (graphInverse_dense hE p).comp (graphInverse_dense hN m) (J p).continuous
  have hM (m p : ℕ) : 0 ≤ ∑' j, K m p j :=
    tsum_nonneg fun j => (norm_nonneg _).trans (hNorm m p 0 j)
  have hStep (m r : ℕ) (z : H.E) :
      ∃ y, (J r * W (m+1)) z = (J r * W m) y ∧ ‖y‖ ≤ ‖z‖ := by
    refine ⟨W 1 z, ?_, trial_wait_graph_inverse_contraction hN 1 z⟩
    change J r (W (m+1) z) = J r (W m (W 1 z))
    rw [graphInverse_add hN]
  have hDom (m p : ℕ) (z : H.E) :
      ∃ x, Graph X.operator ((J (p+2*(m+1)) * W (m+1)) z) x := by
    let u := (J (p+2*(m+1)) * W (m+1)) z
    have hu : u = J 1 (J (p+2*m+1) (W (m+1) z)) := by
      change J (p+2*(m+1)) (W (m+1) z) = _
      rw [show p+2*(m+1) = 1+(p+2*m+1) by omega, graphInverse_add hE]
    have he : u ∈ E.operator.domain := by
      rw [← powerOneDomain, hu]
      have hb := (graphInverse_iff hE 1 _ (J (p+2*m+1) (W (m+1) z))).mpr rfl
      exact (by simpa only [Nat.cast_one] using hb.choose)
    have hx : u ∈ X.operator.domain := by rw [hX]; exact he
    exact ⟨X.operator ⟨u,hx⟩, ⟨hx,rfl⟩⟩
  have hInitial (m p L : ℕ) (z : H.E) : ∃ y,
      B m L ((J (p+2*m) * W m) z) = J p y ∧ ‖y‖ ≤ ‖z‖ := by
    refine ⟨J (2*m) ((W m * B m L) z), ?_, ?_⟩
    · have hNB : Commute (W m) (B m L) := by
        ext v : 1
        let g := distinguishedGraphInverseSymbol m
        let f := trialCountPowerClip L m
        have hg := distinguishedGraphInverseSymbol_borel m
        have hf : IsBoundedBorel f := trialCountPowerClip_borel (by positivity) m
        change N.bounded g (N.bounded f v) = N.bounded f (N.bounded g v)
        rw [boundedMul N hg hf, boundedMul N hf hg, mul_comm]
      have he : B m L * (J (p+2*m) * W m) = J (p+2*m) * (W m * B m L) := by
        rw [← mul_assoc,(hBE m L _).eq,mul_assoc, ← hNB.eq]
      change (B m L * (J (p+2*m) * W m)) z = _
      rw [he]
      exact graphInverse_add hE p (2*m) ((W m * B m L) z)
    · exact (trial_wait_graph_inverse_contraction hE _ _).trans
        (((W m * B m L).le_of_opNorm_le ((trialCountPowerClip_normalized N hN m).1 L) z).trans_eq
          (one_mul _))
  refine trial_signed_count_graph G hStone J W hW₀ hEN hSelf hDense B C hT F _ hF hM
    hEnergy hStep hDom hReg hCont hInitial (fun m => (trialCountPowerClip_normalized N hN m).2)
    (fun m p L => ?_)
  exact trial_full_regulator_mixed hE D (B (m+1) L) (W m) (hBP (m+1) L)
    (C (m+1) L) (hAction (m+1) L) p (hEN _ _).symm (K m p) (hK m p) (hNorm m p L)

/-- The full Stone wait built from signed Fock rows propagates the
physical energy and occupation powers. The row price and sublinear
dyadic occupation width supply the mixed commutator estimate. -/
theorem trial_full_signed_row_wait (S : Sectors H) {h a aN ζ : ℝ} (hh : 0 < h)
    (W : Windows) (haN : 0 < aN) (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    {ι : Type*} (s : ℕ → Finset ι) (T : ℕ → ι → Op H) (d : ℕ → ι → ℤ)
    (hT : ∀ i k, k ∈ s i → ∀ b, (S.fock h).number.P (Iic (b+(d i k : ℝ))) * T i k =
      T i k * (S.fock h).number.P (Iic b))
    (hN : ∀ i k, k ∈ s i → T i k * (S.fock h).number.P (Ici (trialOccupationFloor W aN i)) = T i k)
    (hE : ∀ i k, k ∈ s i → T i k * (S.fock h).energy.P (trialShell a i) = T i k)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hWidth : ∀ i k, k ∈ s i → |(d i k : ℝ)| ≤ δ i)
    {q K D₀ : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2) (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ D₀*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, ∑ k ∈ s i, ‖T i k‖ ≤ K*scale i)
    (D : TrialShellBounds (S.fock h).energy (fun i => ∑ k ∈ s i, T i k) a ζ) (hζ : ζ < 1)
    (hX : X.operator = D.operator) (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (hEnergy : ∀ p t z, ∃ y,
      (movingOrderedFreeGroup X).U t (graphInverse (S.fock h).energy p z) =
        graphInverse (S.fock h).energy p y ∧ ‖y‖ ≤ F p * ‖z‖) :
    let E := (S.fock h).energy
    let N := (S.fock h).number
    ∃ M : ℕ → ℕ → ℝ, (∀ m p, 0 ≤ M m p) ∧
      ∀ m p t z, ∃ y,
      (movingOrderedFreeGroup X).U t ((graphInverse E (p+2*m) * graphInverse N m) z) =
        (graphInverse E p * graphInverse N m) y ∧
      ‖y‖ ≤ trialCountWaitPrice F M |t| m p * ‖z‖ := by
  intro E N
  have hComm {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
      Commute (N.bounded f) (E.bounded g) :=
    ContinuousLinearMap.ext fun v => wickVertexDyadic_energyShell_commute S h ShellObservable.number hf hg v
  have hEN (p m : ℕ) : Commute (graphInverse E p) (graphInverse N m) :=
    (hComm (distinguishedGraphInverseSymbol_borel m) (distinguishedGraphInverseSymbol_borel p)).symm
  have hBE (m L p : ℕ) : Commute (N.bounded (trialCountPowerClip L m)) (graphInverse E p) :=
    hComm (trialCountPowerClip_borel (by positivity) m) (distinguishedGraphInverseSymbol_borel p)
  have hBP (m L i : ℕ) : Commute (N.bounded (trialCountPowerClip L m)) (E.P (trialShell a i)) := by
    have hm : MeasurableSet (trialShell a i) := measurableSet_Icc
    rw [← boundedInd E hm]
    exact hComm (trialCountPowerClip_borel (by positivity) m) (indBB hm)
  have hNP (m i : ℕ) : Commute (graphInverse N m) (E.P (trialShell a i)) := by
    have hm : MeasurableSet (trialShell a i) := measurableSet_Icc
    rw [← boundedInd E hm]
    exact hComm (distinguishedGraphInverseSymbol_borel m) (indBB hm)
  choose K' hK hBound using fun m p => trial_summable_clipped_mixed S h W haN D.scale_pos hStage
    s T d hT hN hE (fun L m i => hBP m L i) hNP δ hδ hWidth hq hq₂ hGrow hPrice m p
  refine ⟨fun m p => ∑' j, K' m p j, fun m p => tsum_nonneg fun j =>
    (norm_nonneg _).trans (hBound m p 0 j), fun m p t z => ?_⟩
  exact trial_full_signed_count_wait (S.energyScale hh).nonnegative
    (wickVertexDyadic_number_nonnegative S h) D hζ hX hEN hBE hBP K' hK hBound
    (abs_nonneg t) F hF (fun p τ _ z => hEnergy p τ z) m p t le_rfl z

end QG.Scalar.Fields
