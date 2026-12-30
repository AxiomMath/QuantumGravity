import QG.Canonical.Scattering

/-! Concatenation preserves shell volume, so spectator sectors respect almost-everywhere equality. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

/-- Appending two finite tuples preserves the product of their volume measures. -/
theorem fin_append_volume_preserving {V : Type} [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (r n : ℕ) :
    MeasurePreserving
      (fun p : (Fin r → V) × (Fin n → V) => Fin.append p.1 p.2) volume volume := by
  let e : ((Fin r → V) × (Fin n → V)) ≃ᵐ (Fin (r + n) → V) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin n => V)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => V) finSumFinEquiv)
  have hpres : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (r + n) => V) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin n => V))
  have he : ⇑e = fun p => Fin.append p.1 p.2 := by
    funext p i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin n ≃ Fin (r + n)).surjective i
    change MeasurableEquiv.piCongrLeft (fun _ => V) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin n => V)).symm p)
      (finSumFinEquiv j) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases j <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rwa [he] at hpres

private theorem ae_wave_append_dilate (c : Constants) {r n : ℕ}
    {f g : Sector (r + n)} (h : f =ᵐ[volume] g) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell r ∂volume,
      f (Fin.append (c.hbar⁻¹ • p) k) = g (Fin.append (c.hbar⁻¹ • p) k) := by
  have hprod : ∀ᵐ z : Shell r × Shell n ∂(volume : Measure (Shell r)).prod volume,
      f (Fin.append z.1 z.2) = g (Fin.append z.1 z.2) :=
    (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae h
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  exact (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hprod)).mono fun _ hk =>
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
      (inv_ne_zero c.quantum.ne')).ae hk

/-- Almost-everywhere equality of input waves gives almost-everywhere equality of the spectators. -/
theorem spectator_ae_eq {c : Constants} {x : Realized c} {r n : ℕ} (v v' : x.H.E)
    (h : x.F.wave (r + n) v =ᵐ[volume] x.F.wave (r + n) v') (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x v k i =ᵐ[volume] spectator (r := r) x v' k i :=
  (ae_wave_append_dilate c h).mono fun _ hk => hk.mono fun p hp => by
    funext j
    exact congrArg (fun f : Spins (r + n) → ℂ => (jac c p : ℂ) * f (Fin.append j i)) hp

/-- A zero wave gives zero spectator sectors for almost every spectator momentum. -/
theorem spectator_ae_zero {c : Constants} {x : Realized c} {r n : ℕ} (v : x.H.E)
    (h : x.F.wave (r + n) v =ᵐ[volume] 0) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x v k i =ᵐ[volume] 0 :=
  (ae_wave_append_dilate c h).mono fun k hk => hk.mono fun p hp => by
    funext j
    change (jac c p : ℂ) * x.F.wave (r + n) v (Fin.append (c.hbar⁻¹ • p) k) (Fin.append j i) = 0
    rw [hp]
    exact mul_zero _

end QG.Scalar.Scattering
