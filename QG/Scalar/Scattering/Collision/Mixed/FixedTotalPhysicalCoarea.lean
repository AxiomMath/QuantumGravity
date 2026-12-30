import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
import QG.Scalar.Scattering.LowerClock.LiftIntegrability

/-! Exact total disintegration of the physical product measure with shared
spectators. The spectator variables have their invariant null-leg density. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The invariant measure of all labelled spectator momenta. -/
def spectatorMomentumMeasure (n : ℕ) : Measure (Shell n) :=
  volume.withDensity (fun p => ENNReal.ofReal (onShell p))

private theorem measurable_onShell (n : ℕ) :
    Measurable (fun p : Shell n => ENNReal.ofReal (onShell p)) := by
  unfold onShell legMeasure
  fun_prop

instance (n : ℕ) : SFinite (spectatorMomentumMeasure n) := by
  unfold spectatorMomentumMeasure
  infer_instance

private theorem lintegral_spectatorMomentumMeasure_snoc (n : ℕ)
    {F : Shell (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂spectatorMomentumMeasure (n+1)) =
      ∫⁻ k, ∫⁻ p, F (Fin.snoc p k) ∂spectatorMomentumMeasure n ∂occupationLegMeasure := by
  let W (p : Shell n) := ENNReal.ofReal (onShell p)
  let W₁ (k : Space3) := ENNReal.ofReal (legMeasure k)
  let G (z : Shell n × Space3) := F (Fin.snoc z.1 z.2)
  let H (q : Shell (n+1)) := ENNReal.ofReal (onShell q) * F q
  let μ := (volume : Measure (Shell n)).prod (volume : Measure Space3)
  have hG : Measurable G := hF.comp (measurable_shell_snoc n)
  have hH : Measurable H := (measurable_onShell (n+1)).mul hF
  have hW : Measurable W := measurable_onShell n
  have hW₁ : Measurable W₁ := measurable_occupationLegWeight
  have hProd : Measurable (fun z : Shell n × Space3 => W₁ z.2 * (W z.1 * G z)) :=
    (hW₁.comp measurable_snd).mul ((hW.comp measurable_fst).mul hG)
  calc
    _ = ∫⁻ q, H q := lintegral_withDensity_eq_lintegral_mul volume (measurable_onShell (n+1)) hF
    _ = ∫⁻ z, H (Fin.snoc z.1 z.2) ∂μ := ((shell_snoc_volume_preserving n).lintegral_comp hH).symm
    _ = ∫⁻ z, W₁ z.2 * (W z.1 * G z) ∂μ := by
      apply lintegral_congr
      intro ⟨p,k⟩
      have h : 0 ≤ onShell p := Finset.prod_nonneg fun _ _ => by unfold legMeasure; positivity
      change ENNReal.ofReal (onShell (Fin.snoc p k)) * G (p,k) = W₁ k * (W p * G (p,k))
      rw [onShell_shell_snoc, ENNReal.ofReal_mul h]
      exact (mul_assoc (W p) (W₁ k) (G (p,k))).trans (mul_left_comm _ _ _)
    _ = ∫⁻ k : Space3, ∫⁻ p : Shell n, W₁ k * (W p * G (p,k)) := lintegral_prod_symm' _ hProd
    _ = ∫⁻ k : Space3, W₁ k * (∫⁻ p, G (p,k) ∂spectatorMomentumMeasure n) := by
      refine lintegral_congr fun k => ?_
      have hGk : Measurable (fun p : Shell n => G (p,k)) := hG.comp measurable_prodMk_right
      exact (lintegral_const_mul _ (hW.mul hGk)).trans
        (congrArg (W₁ k * ·) (lintegral_withDensity_eq_lintegral_mul volume hW hGk).symm)
    _ = _ := (lintegral_withDensity_eq_lintegral_mul volume hW₁ hG.lintegral_prod_left).symm

private def appendMomentum {V : Type*} (a n : ℕ)
    (p : Fin (2+a) → V) (k : Fin n → V) : Fin (2+(a+n)) → V :=
  Fin.append p k ∘ Fin.cast (Nat.add_assoc 2 a n).symm

private theorem appendMomentum_snoc {V : Type*} (a n : ℕ)
    (p : Fin (2+a) → V) (k : Fin n → V) (s : V) :
    appendMomentum a (n+1) p (Fin.snoc k s) = Fin.snoc (appendMomentum a n p k) s := by
  funext j
  simp only [appendMomentum, Function.comp_apply]
  rw [Fin.append_snoc]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hcast : Fin.cast (Nat.add_assoc 2 a (n+1)).symm (Fin.last (2+(a+n))) =
        Fin.last ((2+a)+n) := Fin.ext (Nat.add_assoc 2 a n).symm
    have hl := (congrArg (Fin.snoc (Fin.append p k) s) hcast).trans (Fin.snoc_last _ _)
    exact hl.trans (@Fin.snoc_last (2+(a+n)) (fun _ => V)
      s (Fin.append p k ∘ Fin.cast (Nat.add_assoc 2 a n).symm)).symm
  · have hcast : Fin.cast (Nat.add_assoc 2 a (n+1)).symm i.castSucc =
        (Fin.cast (Nat.add_assoc 2 a n).symm i).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

private theorem appendMomentum_zero {V : Type*} (a : ℕ) (p : Fin (2+a) → V) (k : Fin 0 → V) :
    appendMomentum a 0 p k = p := by
  have hk : k = Fin.elim0 := Subsingleton.elim _ _
  subst k
  simp [appendMomentum]

/-- Append the same physical spectator momenta to the incoming and outgoing
active shells. -/
def appendSharedSpectators (a b n : ℕ)
    (z : (Shell (2+a) × Shell (2+b)) × Shell n) : SpectatorShells a b n :=
  (appendMomentum a n z.1.1 z.2, appendMomentum b n z.1.2 z.2)

private theorem measurable_appendMomentum {X : Type*} [MeasurableSpace X]
    (a n : ℕ) {p : X → Shell (2+a)} {k : X → Shell n}
    (hp : Measurable p) (hk : Measurable k) : Measurable (fun z => appendMomentum a n (p z) (k z)) := by
  apply Measurable.of_eval
  intro i
  exact Fin.addCases (motive := fun j => Measurable (fun z => Fin.append (p z) (k z) j))
    (fun j => by rw [show (fun z => Fin.append (p z) (k z) (j.castAdd n)) = (fun z => p z j)
                  from funext (fun z => Fin.append_left (p z) (k z) j)]
                 exact (measurable_pi_apply j).comp hp)
    (fun j => by rw [show (fun z => Fin.append (p z) (k z) (j.natAdd (2+a))) = (fun z => k z j)
                  from funext (fun z => Fin.append_right (p z) (k z) j)]
                 exact (measurable_pi_apply j).comp hk)
    (Fin.cast (Nat.add_assoc 2 a n).symm i)

theorem measurable_appendSharedSpectators (a b n : ℕ) :
    Measurable (appendSharedSpectators a b n) := by
  exact (measurable_appendMomentum a n measurable_fst.fst measurable_snd).prodMk
    (measurable_appendMomentum b n measurable_fst.snd measurable_snd)

private theorem appendSharedSpectators_snoc (a b n : ℕ)
    (z : Shell (2+a) × Shell (2+b)) (p : Shell n) (k : Space3) :
    appendSharedSpectators a b (n+1) (z, Fin.snoc p k) =
      snocSharedSpectator a b n (appendSharedSpectators a b n (z,p)) k := by
  simp only [appendSharedSpectators, snocSharedSpectator, appendMomentum_snoc]

/-- The pushforward of the active conserving measure and independent
invariant spectator measure is the integral obtained by fixing the full
four-total in both configurations. -/
theorem lintegral_appendSharedSpectators {c : Constants} {x : Realized c}
    (p : Packets x) (a b n : ℕ) {F : SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, ∫⁻ z, F (appendSharedSpectators a b n (z,k)) ∂p.measure (2+a) (2+b)
      ∂spectatorMomentumMeasure n) =
      conservingNormalization * (∫⁻ P : Four, ∫⁻ z, F z ∂fixedTotalSpectatorMeasure a b n P) := by
  let : SigmaFinite (p.measure (2+a) (2+b)) := conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  simp_rw [lintegral_fixedTotalSpectatorMeasure a b n _ hF]
  rw [← lintegral_spectatorLiftIntegral p a b n hF]
  induction n with
  | zero =>
    have h0 : spectatorMomentumMeasure 0 = Measure.dirac (0 : Shell 0) := by
      rw [spectatorMomentumMeasure]
      have hh : (fun p : Shell 0 => ENNReal.ofReal (onShell p)) = 1 := by
        funext q
        simp [onShell]
      rw [hh, withDensity_one]
      exact Measure.volume_pi_eq_dirac _
    rw [h0, lintegral_dirac']
    · simp only [appendSharedSpectators, appendMomentum_zero, Prod.mk.eta, spectatorLiftIntegral]
    · exact (hF.comp ((measurable_appendSharedSpectators a b 0).comp measurable_swap)).lintegral_prod_right'
  | succ n ih =>
    have hm : Measurable (fun k => ∫⁻ z, F (appendSharedSpectators a b (n+1) (z,k))
        ∂p.measure (2+a) (2+b)) :=
      (hF.comp ((measurable_appendSharedSpectators a b (n+1)).comp measurable_swap)).lintegral_prod_right'
    rw [lintegral_spectatorMomentumMeasure_snoc n hm, spectatorLiftIntegral]
    refine lintegral_congr fun k => ?_
    simp only [appendSharedSpectators_snoc]
    have hFk : Measurable (fun z => F (snocSharedSpectator a b n z k)) :=
      hF.comp ((measurable_snocSharedSpectator a b n).comp (measurable_id.prodMk measurable_const))
    exact ih hFk

/-- The product of the active conserving measure and the invariant shared
spectator measure, pushed forward to the full shells. -/
def physicalSpectatorMeasure {c : Constants} {x : Realized c} (p : Packets x)
    (a b n : ℕ) : Measure (SpectatorShells a b n) :=
  ((p.measure (2+a) (2+b)).prod (spectatorMomentumMeasure n)).map (appendSharedSpectators a b n)

theorem physicalSpectatorMeasure_eq {c : Constants} {x : Realized c} (p : Packets x) (a b n : ℕ) :
    physicalSpectatorMeasure p a b n = conservingNormalization •
      (volume : Measure Four).bind (fixedTotalSpectatorMeasure a b n) := by
  let : SigmaFinite (p.measure (2+a) (2+b)) := conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  refine Measure.ext fun B hB => ?_
  let F : SpectatorShells a b n → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  have hA := measurable_appendSharedSpectators a b n
  calc
    physicalSpectatorMeasure p a b n B = ∫⁻ z, F z ∂physicalSpectatorMeasure p a b n :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ k, ∫⁻ z, F (appendSharedSpectators a b n (z,k)) ∂p.measure (2+a) (2+b)
        ∂spectatorMomentumMeasure n := by
      rw [physicalSpectatorMeasure, lintegral_map hF hA]
      exact lintegral_prod_symm' _ (hF.comp hA)
    _ = conservingNormalization * (∫⁻ P : Four, ∫⁻ z, F z ∂fixedTotalSpectatorMeasure a b n P) :=
      lintegral_appendSharedSpectators p a b n hF
    _ = _ := by
      simp_rw [show ∀ P, (∫⁻ z, F z ∂fixedTotalSpectatorMeasure a b n P) =
        fixedTotalSpectatorMeasure a b n P B from fun _ => lintegral_indicator_one hB]
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.bind_apply hB (measurable_fixedTotalSpectatorMeasure a b n).aemeasurable]

end QG.Scalar.Scattering
