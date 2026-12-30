import QG.Scalar.Scattering.Clustering.ClusterReplace
import QG.Scalar.Scattering.Clustering.FieldOffset
import QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

/-! Good shifted offsets and exact replacement at arbitrary incoming pair slots. -/

noncomputable section

open Function Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel

open private clusterReplace_future_ae from QG.Scalar.Scattering.Clustering.ClusterReplace
open private lowerClock_slotLeft lowerClock_slot_coords_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn

private theorem fieldPairMomentum_quasi {c : Constants} {x : Realized c} {a b n : ℕ}
    (p : Packets x) (σ : Equiv.Perm (Fin (2+a))) :
    QuasiMeasurePreserving
      (fun z : Shell n × (Shell (2+a) × Shell (2+b)) =>
        Fin.append (z.2.1 ∘ σ) (c.hbar • z.1))
      ((volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))) volume := by
  let ν : Measure (Shell n) := volume
  let η : Measure (Shell (2+a)) := volume
  let A (w : Shell (2+a) × Shell n) := Fin.append w.1 w.2
  let F (w : Shell n × Shell (2+a)) := ((c.hbar • w.2) ∘ σ, c.hbar • w.1)
  have hs : MeasurePreserving (Prod.swap : Shell n × Shell (2+a) → Shell (2+a) × Shell n)
      (lowerClock_cartesianMeasure a n) (η.prod ν) := Measure.measurePreserving_swap
  have hL : QuasiMeasurePreserving (fun w : Shell (2+a) => (c.hbar • w) ∘ σ) η η :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_smul η c.quantum.ne')
  have hR : QuasiMeasurePreserving (fun w : Shell n => c.hbar • w) ν ν :=
    quasiMeasurePreserving_smul ν c.quantum.ne'
  have hF : QuasiMeasurePreserving F (lowerClock_cartesianMeasure a n) (η.prod ν) :=
    (QuasiMeasurePreserving.prodMap hL hR).comp hs.quasiMeasurePreserving
  have hA : MeasurePreserving A (η.prod ν) volume := fin_append_volume_preserving (V := Space3) (2+a) n
  have hQ := (hA.quasiMeasurePreserving.comp hF).comp (lowerClock_slot_coords_quasi p a b n).1
  have hSame : (A ∘ F) ∘ lowerClock_slotLeft (m := a) (l := b) (n := n) c =
      fun z : Shell n × (Shell (2+a) × Shell (2+b)) =>
        Fin.append (z.2.1 ∘ σ) (c.hbar • z.1) := by
    funext z
    simp only [Function.comp_apply, A, F, lowerClock_slotLeft, smul_inv_smul₀ c.quantum.ne']
  exact hSame ▸ hQ

private theorem fieldReplacePair_else {a : ℕ} (w : Shell (2+a)) (t : Angle) (k : Fin (2+a))
    (h₀ : k ≠ (0 : Fin 2).castAdd a) (h₁ : k ≠ (1 : Fin 2).castAdd a) :
    replacePair w t k = w k := by
  refine Fin.addCases (fun j hj₀ hj₁ => ?_) (fun j _ _ => ?_) k h₀ h₁
  · fin_cases j
    · exact (hj₀ rfl).elim
    · exact (hj₁ rfl).elim
  · simp only [replacePair, Fin.append_right]

/-- After one fixed ordering of the incoming slots, the offsets are good
almost everywhere on the conserving measure with spectator volume. Each
rest direction then replaces exactly the two selected incoming legs. -/
theorem fieldPairSwap_ae {c : Constants} {x : Realized c} {a b n : ℕ}
    (p : Packets x) (i j : Fin (2+a)) (B C : Finset (Fin (2+a+n)))
    (hi : i.castAdd n ∈ B) (hj : j.castAdd n ∈ C) (hBC : Disjoint B C) (hB : 2 ≤ B.card)
    (G : Set (Four × Space3 × Space3)) (hm : MeasurableSet G)
    (hG : ∀ P ∈ futureCone, ∀ b : Space3, ∀ᵐ a : Space3 ∂volume, (P,a,b) ∈ G) :
    ∃ σ : Equiv.Perm (Fin (2+a)),
      ∀ᵐ z ∂(volume : Measure (Shell n)).prod (p.measure (2+a) (2+b)),
        let P := total (activePair z.2.1)
        let q := Fin.append (z.2.1 ∘ σ) (c.hbar • z.1)
        P ∈ futureCone ∧
        (P, ∑ k ∈ B.erase (i.castAdd n), q k, ∑ k ∈ C.erase (j.castAdd n), q k) ∈ G ∧
        ∀ t : Angle,
          let u := Fin.append (replacePair z.2.1 t ∘ σ) (c.hbar • z.1)
          u (i.castAdd n) = boostedRestPair P t 0 ∧
          u (j.castAdd n) = boostedRestPair P t 1 ∧
          ∀ k, k ≠ i.castAdd n → k ≠ j.castAdd n → u k = q k := by
  let X := Shell n × (Shell (2+a) × Shell (2+b))
  let μ : Measure X := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
  let : SigmaFinite (p.measure (2+a) (2+b)) :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hBC (h ▸ hi) hj
  let i₀ := (0 : Fin 2).castAdd a
  let i₁ := (1 : Fin 2).castAdd a
  have h01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; contradiction
  let ρ := Equiv.swap i i₀
  let σ := ρ.trans (Equiv.swap (ρ j) i₁)
  have hρi : ρ i = i₀ := Equiv.swap_apply_left _ _
  have hρj : i₀ ≠ ρ j := fun h => hij (ρ.injective (hρi.trans h))
  have hσi : σ i = i₀ := by
    change Equiv.swap (ρ j) i₁ (ρ i) = i₀
    rw [hρi, Equiv.swap_apply_of_ne_of_ne hρj h01]
  have hσj : σ j = i₁ := Equiv.swap_apply_left _ _
  refine ⟨σ, ?_⟩
  let q (z : X) : Shell (2+a+n) := Fin.append (z.2.1 ∘ σ) (c.hbar • z.1)
  have hPair (z : X) : ![q z (i.castAdd n), q z (j.castAdd n)] = activePair z.2.1 := by
    funext k
    fin_cases k <;> simp only [q, Fin.append_left, Function.comp_apply, hσi, hσj,
      activePair, i₀, i₁] <;> rfl
  have hOffset := (fieldPairMomentum_quasi p (b := b) (n := n) σ).ae
    (fieldOffset_ae (i.castAdd n) (j.castAdd n) B C hi hj hBC hB G hm hG)
  have hFuture : ∀ᵐ z ∂μ, total (activePair z.2.1) ∈ futureCone :=
    Measure.quasiMeasurePreserving_snd.ae (clusterReplace_future_ae (a := a) (b := b) p)
  filter_upwards [hFuture, hOffset] with z hz hOff
  let P := total (activePair z.2.1)
  change total ![q z (i.castAdd n), q z (j.castAdd n)] ∈ futureCone →
    (total ![q z (i.castAdd n), q z (j.castAdd n)],
      ∑ k ∈ B.erase (i.castAdd n), q z k, ∑ k ∈ C.erase (j.castAdd n), q z k) ∈ G at hOff
  rw [hPair] at hOff
  refine ⟨hz, hOff hz, fun t => ?_⟩
  let u := Fin.append (replacePair z.2.1 t ∘ σ) (c.hbar • z.1)
  change u (i.castAdd n) = boostedRestPair P t 0 ∧
    u (j.castAdd n) = boostedRestPair P t 1 ∧
    ∀ k, k ≠ i.castAdd n → k ≠ j.castAdd n → u k = q z k
  refine ⟨?_, ?_, fun k => Fin.addCases (fun l hlᵢ hlⱼ => ?_) (fun l _ _ => ?_) k⟩
  · simp only [u, P, Fin.append_left, Function.comp_apply, hσi, i₀, replacePair]
  · simp only [u, P, Fin.append_left, Function.comp_apply, hσj, i₁, replacePair]
  · have h₀ : σ l ≠ i₀ := fun h => hlᵢ (congrArg (Fin.castAdd n) (σ.injective (h.trans hσi.symm)))
    have h₁ : σ l ≠ i₁ := fun h => hlⱼ (congrArg (Fin.castAdd n) (σ.injective (h.trans hσj.symm)))
    simp only [u, q, Fin.append_left, Function.comp_apply, fieldReplacePair_else z.2.1 t (σ l) h₀ h₁]
  · simp only [u, q, Fin.append_right]

end QG.Scalar.Scattering
