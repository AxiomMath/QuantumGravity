import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure

/-! Exact additive spectral transfer on the original contact plane. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countOneMode countOneMode_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private wickShellPairChart wickShellPairChart_preserving wickShellFibreChart_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure

/-- The outgoing additive value on the two removed momenta minus the
incoming value at their total momentum. -/
def relativeEntry_wickShellTransfer (a : Space3 → ℝ) (p : Space3 × RegularPairFibre) : ℝ :=
  a ((regularPairChart p).1 0) + a ((regularPairChart p).1 1) - a p.1

theorem relativeEntry_wickShellTransfer_measurable {a : Space3 → ℝ} (ha : Measurable a) :
    Measurable (relativeEntry_wickShellTransfer a) := by
  unfold relativeEntry_wickShellTransfer
  fun_prop

private theorem wickShell_wave_sub (t l r : ℝ) : conj (wave (-t) l) * wave (-t) r = wave t (l-r) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  congr 1
  ring

private theorem wickShell_sum_join {d m : ℕ} (a : Space3 → ℝ) (q : Modes d) (x : Modes m) :
    ∑ i, a ((join q x).1 i) = (∑ i, a (q.1 i)) + ∑ i, a (x.1 i) := by
  simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem wickShell_rawPhase {H : Hilbert} (S : Sectors H) {A : Spectrum H}
    {a : Space3 → ℝ} {t : ℝ} {v : H.E} {d m : ℕ}
    (hAct : ∀ᵐ q ∂volume, S.wave (d+m) (A.bounded (wave t) v) q =
      wave t (∑ i, a (q i)) • S.wave (d+m) v q) :
    ∀ᵐ p : Modes d × Modes m ∂(dm d).prod (dm m),
      raw (S.wave (d+m) (A.bounded (wave t) v)) p.1 p.2 =
        wave t ((∑ i, a (p.1.1 i)) + ∑ i, a (p.2.1 i)) * raw (S.wave (d+m) v) p.1 p.2 := by
  filter_upwards [(join_preserving d m).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (d+m))))
      (ν := (Measure.count : Measure (Spins (d+m))))).ae hAct)] with p hp
  change S.wave (d+m) (A.bounded (wave t) v) (join p.1 p.2).1 =
    wave t (∑ i, a ((join p.1 p.2).1 i)) • S.wave (d+m) v (join p.1 p.2).1 at hp
  rw [raw, raw, hp, Pi.smul_apply, smul_eq_mul, wickShell_sum_join]
  ring

private theorem wickShell_singleChart_preserving (m : ℕ) :
    MeasurePreserving (fun p : (Modes m × Space3) × Spins 1 =>
      (countOneMode (p.1.2,p.2),p.1.1)) (((dm m).prod volume).prod Measure.count)
        ((dm 1).prod (dm m)) :=
  Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (dm m)).prod countOneMode_preserving).comp
      (measurePreserving_prodAssoc (dm m) (volume : Measure Space3) (Measure.count : Measure (Spins 1))))

private theorem wickShell_singlePhase {H : Hilbert} (S : Sectors H) {A : Spectrum H}
    {a : Space3 → ℝ} {t : ℝ} {v : H.E} {m : ℕ} (f : Amp)
    (hAct : ∀ᵐ q ∂volume, S.wave (1+m) (A.bounded (wave t) v) q =
      wave t (∑ i, a (q i)) • S.wave (1+m) v q) :
    ∀ᵐ p : Modes m × Space3 ∂(dm m).prod volume,
      relativeEntry_wickSingleProfile f (S.wave (1+m) (A.bounded (wave t) v)) p =
        wave t (a p.2 + ∑ i, a (p.1.1 i)) *
          relativeEntry_wickSingleProfile f (S.wave (1+m) v) p := by
  have h := Measure.ae_ae_of_ae_prod
    ((wickShell_singleChart_preserving m).quasiMeasurePreserving.ae (wickShell_rawPhase S hAct))
  filter_upwards [h] with p hp
  rw [relativeEntry_wickSingleProfile, relativeEntry_wickSingleProfile, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs := Measure.ae_count_iff.mp hp s
  change raw (S.wave (1+m) (A.bounded (wave t) v)) ((fun _ => p.2),s) p.1 =
    wave t ((∑ i : Fin 1, a p.2) + ∑ i, a (p.1.1 i)) *
      raw (S.wave (1+m) v) ((fun _ => p.2),s) p.1 at hs
  rw [hs, Fin.sum_univ_one]
  ring

set_option maxHeartbeats 1200000 in
/-- Applying the same backward additive spectral phase to both vectors
multiplies the contact kernel by the forward phase of the transfer. This
identity holds almost everywhere on the full plane and spectator measure. -/
theorem relativeEntry_wickShellKernel_phase {H : Hilbert} (S : Sectors H)
    {A : Spectrum H} {a : Space3 → ℝ} (t : ℝ) (m : ℕ) (f g h : Amp) (u v : H.E)
    (hAct : ∀ n v, ∀ᵐ q ∂volume, S.wave n (A.bounded (wave (-t)) v) q =
      wave (-t) (∑ i, a (q i)) • S.wave n v q) :
    let U := A.bounded (wave (-t)) u
    let V := A.bounded (wave (-t)) v
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      relativeEntry_wickShellKernel f g h (S.wave (2+m) U) (S.wave (1+m) V) p =
        relativeEntry_wickShellKernel f g h (S.wave (2+m) u) (S.wave (1+m) v) p *
          wave t (relativeEntry_wickShellTransfer a p.2) := by
  intro U V
  have hLeft := (wickShellPairChart_preserving m).quasiMeasurePreserving.ae
    (wickShell_rawPhase S (d := 2) (m := m) (hAct (2+m) u))
  have hRight := ((Measure.quasiMeasurePreserving_fst (μ := (dm m).prod volume)
      (ν := regularPairFibreMeasure)).comp (wickShellFibreChart_preserving m).quasiMeasurePreserving).ae
    (wickShell_singlePhase S h (hAct (1+m) v))
  filter_upwards [hLeft, hRight] with p hp hr
  let l := a ((regularPairChart p.2).1 0) + a ((regularPairChart p.2).1 1)
  let r := a p.2.1
  let s := ∑ i, a (p.1.1 i)
  have hp' : raw (S.wave (2+m) U) (regularPairChart p.2) p.1 =
    wave (-t) (l+s) * raw (S.wave (2+m) u) (regularPairChart p.2) p.1 := by
    change raw (S.wave (2+m) U) (regularPairChart p.2) p.1 =
      wave (-t) ((∑ i, a ((regularPairChart p.2).1 i)) + ∑ i, a (p.1.1 i)) *
        raw (S.wave (2+m) u) (regularPairChart p.2) p.1 at hp
    simpa only [Fin.sum_univ_two, l, s] using hp
  have hr' : relativeEntry_wickSingleProfile h (S.wave (1+m) V) (p.1,p.2.1) =
    wave (-t) (r+s) * relativeEntry_wickSingleProfile h (S.wave (1+m) v) (p.1,p.2.1) := hr
  rw [relativeEntry_wickShellKernel, relativeEntry_wickShellKernel, hp', hr']
  have hδ : relativeEntry_wickShellTransfer a p.2 = (l+s) - (r+s) := by
    dsimp [relativeEntry_wickShellTransfer, l, r]
    ring
  rw [hδ, ← wickShell_wave_sub]
  simp only [map_mul]
  ring

end QG.Scalar.Fields
