import QG.Scalar.Measurements.Laboratory.ScalarInsertion
import QG.Scalar.Laboratory.Communication.Apertures.PacketRadial
import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing

/-! Joint scalar insertions in the actual selected laboratory subspace. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

open private dimensionless_low_energy low_wave_cuts from QG.Scalar.Laboratory.Communication.Apertures.PacketRadial
open private QG.Scalar.Laboratory.insertionFactor from QG.Scalar.Laboratory.Controls.LabFrameInsertion

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {j : ℕ}

private def scalarInsertionWaves (g : Forty → ℂ) (j : ℕ) (z : x.H.E) (n : ℕ) : Sector n :=
  if h : 40 ≤ n ∧ n ≤ j^2 + 40 then
    (Nat.add_sub_of_le h.1) ▸ scalarInsertionSector g (x.F.wave (n - 40) z)
  else 0

private theorem scalarInsertionWaves_add (g : Forty → ℂ) (z : x.H.E)
    {m : ℕ} (hm : m ≤ j^2) :
    scalarInsertionWaves g j z (40 + m) = scalarInsertionSector g (x.F.wave m z) := by
  have h : 40 ≤ 40 + m ∧ 40 + m ≤ j^2 + 40 := by omega
  rw [scalarInsertionWaves, dite_eq_left h]
  let W (l : ℕ) : Sector (40 + l) := scalarInsertionSector g (x.F.wave l z)
  have hTransport (l : ℕ) (hl : l = m) (he : 40 + l = 40 + m) : he ▸ W l = W m := by
    subst l
    rfl
  exact hTransport _ (Nat.add_sub_cancel_left 40 m) _

private theorem scalarInsertionWaves_valid (g : Forty → ℂ) (z : x.H.E)
    (hg : MemLp g 2 volume) (n : ℕ) : SymmetricSector (scalarInsertionWaves g j z n) := by
  by_cases h : 40 ≤ n ∧ n ≤ j^2 + 40
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [scalarInsertionWaves_add g z (by omega)]
    exact scalarInsertionSector_valid hg (x.F.valid m z)
  · rw [scalarInsertionWaves, dite_eq_right h]
    exact ⟨fun _ => MemLp.zero', fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ fun k _ l => screen_zero (k l)⟩

/-- The actual selected carrier realizes any square-integrable joint
scalar supported on the marked high bands with momentum radius mass/2,
attached to the original low-energy and low-count sector column. -/
theorem exists_selectedScalarInsertion (D : Labels x j) (hj : 2 ≤ j)
    (g : Forty → ℂ) (hg : MemLp g 2 volume)
    (hs : ∀ p, g p ≠ 0 → highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2)
    (z : x.H.E) (hEnergy : x.F.energy.P (Iic (c.mass / 2)) z = z)
    (hCount : x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) z = z) :
    ∃ v : x.H.E, D.U v = v ∧ D.momentum v =ᵐ[volume] fun p => g p • z := by
  let W := scalarInsertionWaves g j z
  have hSum : Summable (fun n => (sectorInner (W n) (W n)).re) := by
    apply summable_of_ne_finset_zero (s := Finset.range (j^2 + 41))
    intro n hn
    have h : ¬ (40 ≤ n ∧ n ≤ j^2 + 40) := by simp only [Finset.mem_range] at hn; omega
    change (sectorInner (scalarInsertionWaves g j z n) (scalarInsertionWaves g j z n)).re = 0
    rw [scalarInsertionWaves, dite_eq_right h]
    simp [sectorInner]
  obtain ⟨v, hv⟩ := x.F.full W (scalarInsertionWaves_valid g z hg) hSum
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hSplit (m : ℕ) : ∀ᵐ p : Forty ∂volume,
      splitHigh x j (D.U v) p m =ᵐ[volume] g p • x.F.wave m z := by
    have hWave := Measure.ae_ae_of_ae_prod
      ((Scattering.fin_append_volume_preserving (V := Space3) 40 m).quasiMeasurePreserving.ae (hv (40 + m)))
    have hSel := Measure.ae_ae_of_ae_prod
      ((Scattering.fin_append_volume_preserving (V := Space3) 40 m).quasiMeasurePreserving.ae
        (D.selects (40 + m) v))
    filter_upwards [hWave, hSel] with p hWave hSel
    by_cases hp : highSupport c j p
    · filter_upwards [hWave, hSel, low_wave_cuts hEnergy hCount m,
        scalarInsertionSector_marked hj (fun p h => (hs p h).1) (x.F.valid m z) p hp]
        with k hWave hSel hLow hMarked
      funext a
      let aHigh := Fin.append (fun _ : Fin 40 => sc) a
      simp only [splitHigh, ite_eq_left hp, Pi.smul_apply, smul_eq_mul]
      rw [hSel aHigh, hWave]
      by_cases hM : multiplier c j (Fin.append p k) aHigh
      · have hLowSel := (QG.Scalar.Laboratory.multiplier_append_iff_of_highSupport hj hp k a).mp hM
        rw [ite_eq_left hM]
        change (QG.Scalar.Laboratory.insertionFactor m : ℂ) * scalarInsertionWaves g j z (40 + m)
          (Fin.append p k) aHigh = _
        rw [scalarInsertionWaves_add g z hLowSel.2.2.1]
        exact hMarked hLowSel.1 a
      · have hZero : g p * x.F.wave m z k a = 0 := by
          by_contra hn
          obtain ⟨hg, hz⟩ := mul_ne_zero_iff.mp hn
          obtain ⟨he, hc⟩ := hLow a hz
          obtain ⟨hEdge, hTotal⟩ := dimensionless_low_energy (by linarith only [hMass]) k he
          have hMom : ‖(freeTotal c.hbar (Fin.append p k)).2‖ ≤ c.mass := by
            have hAppend : (freeTotal c.hbar (Fin.append p k)).2 =
                (freeTotal c.hbar p).2 + (freeTotal c.hbar k).2 := by
              simp only [freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
            rw [hAppend]
            have hLowMom := (freeTotal_mem_cone c.quantum.le k).trans he
            exact (norm_add_le _ _).trans (by linarith only [(hs p hg).2, hLowMom])
          exact hM ((QG.Scalar.Laboratory.multiplier_append_iff_of_highSupport hj hp k a).mpr ⟨hEdge, hTotal, hc, hMom⟩)
        rw [ite_eq_right hM, mul_zero, hZero]
    · have hgZero : g p = 0 := by by_contra hn; exact hp (hs p hn).1
      exact ae_of_all _ fun k => by
        funext a
        simp [splitHigh, hp, hgZero]
  have hIdem := labels_idempotent D v
  refine ⟨D.U v, hIdem, ?_⟩
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hRead (m : ℕ) : ∀ᵐ p : Forty ∂volume,
      x.F.wave m (D.momentum (D.U v) p) =ᵐ[volume] x.F.wave m (g p • z) := by
    filter_upwards [(D.reads (D.U v)).2.2 m, hSplit m] with p hD hSplit
    rw [hIdem] at hD
    exact hD.trans (hSplit.trans (S.wave_smul m (g p) z).symm)
  exact (ae_all_iff.mpr hRead).mono fun p hp => S.ext hp

end QG.Scalar.Measurements.Laboratory
