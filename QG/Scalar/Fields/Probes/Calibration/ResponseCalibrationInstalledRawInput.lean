import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledSpectators

/-! The installed endpoint wave in the raw removal convention. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal

private def installedRawOrder (s n q : ℕ) :
    Fin ((s+n)+q) ≃ Fin (n+(s+q)) :=
  (finSumFinEquiv : Fin (s+n) ⊕ Fin q ≃ Fin ((s+n)+q)).symm.trans
    (((finSumFinEquiv : Fin s ⊕ Fin n ≃ Fin (s+n)).symm.sumCongr (Equiv.refl _)).trans
      (((Equiv.sumComm (Fin s) (Fin n)).sumCongr (Equiv.refl _)).trans
        ((Equiv.sumAssoc (Fin n) (Fin s) (Fin q)).trans
          (((Equiv.refl (Fin n)).sumCongr
            (finSumFinEquiv : Fin s ⊕ Fin q ≃ Fin (s+q))).trans finSumFinEquiv))))

private theorem installedRawOrder_append {s n q : ℕ} {X : Type*}
    (a : Fin s → X) (u : Fin n → X) (z : Fin q → X) :
    Fin.append (Fin.append a u) z = Fin.append u (Fin.append a z) ∘ installedRawOrder s n q := by
  funext t
  refine Fin.addCases (fun l => ?_) (fun r => ?_) t
  · refine Fin.addCases (fun l => ?_) (fun r => ?_) l
    · simp [installedRawOrder, Function.comp_def, finSumFinEquiv_apply_left,
        Fin.append_left, Fin.append_right]
    · simp [installedRawOrder, Function.comp_def, Fin.append_left, Fin.append_right]
  · simp [installedRawOrder, Function.comp_def, finSumFinEquiv_apply_right, Fin.append_right]

private theorem installedWave_cast {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (v : H.E) {n m : ℕ} (h : n = m) (k : Shell m) (a : Spins m) :
    F.wave n v (k ∘ finCongr h) (a ∘ finCongr h) = F.wave m v k a := by
  subst m
  rfl

/-- The active cut factors into the cut on the survivor list and the cut
on the active legs. -/
theorem installedInput_cut {V : Set Space3} {s q n : ℕ} (z : Spectator s q × Shell n) :
    Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+n) ↔
      z.1 ∈ installedSpectatorCut V s q ∧ z.2 ∈ trialLegSet V n := by
  change (∀ t, Fin.append z.1.1.2 z.2 t ∈ V) ↔
    (∀ t, z.1.1.2 t ∈ V) ∧ (∀ t, z.2 t ∈ V)
  constructor
  · intro h
    exact ⟨fun t => by simpa only [Fin.append_left] using h (t.castAdd n),
      fun t => by simpa only [Fin.append_right] using h (t.natAdd s)⟩
  · rintro ⟨ha, hu⟩ t
    exact Fin.addCases (fun i => by simpa only [Fin.append_left] using ha i)
      (fun i => by simpa only [Fin.append_right] using hu i) t

/-- The exact labelled input and raw removal amplitudes differ by the
count-normalization factors on the same original occupation. The equality
uses Bose symmetry only on the wave and transports the spins with the momenta. -/
theorem installedInputWave_raw {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s q n : ℕ) (v : H.E) :
    ∀ᵐ z : Spectator s q × Shell n ∂(spectatorMeasure V s q).prod volume, ∀ a : Spins n,
      (Real.sqrt (((n+(s+q)).factorial : ℝ) / (s+q).factorial) : ℂ) *
          inputWave F V v z a =
        if z.1 ∈ installedSpectatorCut V s q ∧ z.2 ∈ trialLegSet V n then
          (Real.sqrt (((s+n+q).choose (s+n)) : ℝ) : ℂ) *
            raw (F.wave (n+(s+q)) v) (z.2,a) (installedSpectatorJoin s q z.1)
        else 0 := by
  have hNat : s+n+q = n+(s+q) := by omega
  let ρ := installedRawOrder s n q
  let σ : Equiv.Perm (Fin (s+n+q)) := (finCongr hNat).trans ρ.symm
  have hBose := shellTuple_pull_ae hV s q n ((F.valid (s+n+q) v).2.1 σ)
  filter_upwards [hBose] with z hz a
  unfold inputWave
  by_cases h : Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+n)
  · have ho := (installedInput_cut z).mp h
    rw [ite_eq_left h, ite_eq_left ho, installedSpectatorJoin_apply, raw]
    let k := (Removal.join (z.2,a) (Removal.join (z.1.1.2,z.1.2) z.1.1.1)).1
    let b := (Removal.join (z.2,a) (Removal.join (z.1.1.2,z.1.2) z.1.1.1)).2
    have hk : shellTuple z = k ∘ ρ := installedRawOrder_append _ _ _
    have hb : spinTuple z.1 a = b ∘ ρ := installedRawOrder_append _ _ _
    have hρ (t : Fin (s+n+q)) : ρ (σ t) = finCongr hNat t := by
      change ρ (ρ.symm (finCongr hNat t)) = _
      exact ρ.apply_symm_apply _
    have hk' : shellTuple z ∘ σ = k ∘ finCongr hNat := by
      rw [hk]
      funext t
      exact congrArg k (hρ t)
    have hb' : spinTuple z.1 a ∘ σ = b ∘ finCongr hNat := by
      rw [hb]
      funext t
      exact congrArg b (hρ t)
    have hw := hz h (spinTuple z.1 a)
    rw [hk', hb', installedWave_cast F v hNat] at hw
    change _ * (_ * F.wave (s+n+q) v (shellTuple z) (spinTuple z.1 a)) =
      _ * (_ * F.wave (n+(s+q)) v k b)
    rw [← hw, mul_left_comm]
  · rw [ite_eq_right h, ite_eq_right (mt (installedInput_cut z).mpr h), mul_zero]

private def installedRawSpectatorPerm (n : ℕ) {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin n)).sumCongr e).trans finSumFinEquiv)

private theorem installedRawSpectatorPerm_append {n m : ℕ} {X : Type*}
    (e : Equiv.Perm (Fin m)) (a : Fin n → X) (x : Fin m → X) :
    Fin.append a (x ∘ e) = Fin.append a x ∘ installedRawSpectatorPerm n e := by
  funext t
  refine Fin.addCases (fun l => ?_) (fun r => ?_) t
  · simp [installedRawSpectatorPerm, finSumFinEquiv_apply_left, Fin.append_left]
  · simp [installedRawSpectatorPerm, finSumFinEquiv_apply_right, Fin.append_right]

/-- Permuting the survivor modes in the raw list leaves the original
endpoint wave invariant almost everywhere in the product mode measure. -/
theorem installedRaw_spectator_perm {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (n m : ℕ) (e : Equiv.Perm (Fin m)) (v : H.E) :
    ∀ᵐ z : Modes n × Modes m ∂(dm n).prod (dm m),
      raw (F.wave (n+m) v) z.1 (z.2.1 ∘ e,z.2.2 ∘ e) =
        raw (F.wave (n+m) v) z.1 z.2 := by
  let σ := installedRawSpectatorPerm n e
  have hPull := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins (n+m))))).comp
    (join_preserving n m).quasiMeasurePreserving
  filter_upwards [hPull.ae ((F.valid (n+m) v).2.1 σ)] with z hz
  have h := hz (Removal.join z.1 z.2).2
  change F.wave (n+m) v ((Removal.join z.1 z.2).1 ∘ σ) ((Removal.join z.1 z.2).2 ∘ σ) =
    F.wave (n+m) v (Removal.join z.1 z.2).1 (Removal.join z.1 z.2).2 at h
  unfold raw
  simp only [Removal.join, installedRawSpectatorPerm_append]
  exact congrArg (_ * ·) h

end QG.Scalar.Scattering.ParticleCalibration
