import QG.Scalar.Measurements.Stations.Writing.StationFlagAction

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel.Shares QG.Canonical

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
variable {D : StationBatteryData Group Slot} {key : Group → Key}
  {I J : Finset ι} {i j : Group}

omit [Fintype ι] [Fintype Key] [Fintype Slot] in
/-- Disjoint retuned programs commute and preserve the other program's tests. -/
theorem stationProgramTag_independent (hk : Function.Injective key)
    (hij : i ≠ j) (hIJ : Disjoint I J) (out out' : Slot) (a b : ι → ℕ)
    (p : StationBatteryTag ι Key Group Slot) :
    let f := stationProgramTag I key i (D.nominal i) out a
    let g := stationProgramTag J key j (D.nominal j) out' b
    let energy := stationEquipmentLevel (ι := ι) D key
    f (g p) = g (f p) ∧ maskReplace a (g p).1.1 I = maskReplace a p.1.1 I ∧
      (∑ z ∈ I, (g p).1.1 z) = (∑ z ∈ I, p.1.1 z) ∧
      energy (f (g p)) - energy (g p) = energy (f p) - energy p := by
  intro f g energy
  have hKey : key i ≠ key j := fun h => hij (hk h)
  have hDisjoint {z : ι} (hz : z ∈ I) : z ∉ J := Finset.disjoint_left.mp hIJ hz
  have hOcc (z : ι) (hz : z ∈ I) : (g p).1.1 z = p.1.1 z := by
    simp [g, stationProgramTag, stationExchangeTag, maskReplace, hDisjoint hz]
  let level (q : StationBatteryTag ι Key Group Slot) (k : Group) :=
    D.level k (q.1.2 (key k)) (q.2 k)
  have hDelta (q : StationBatteryTag ι Key Group Slot) :
      energy (f q) - energy q = level (f q) i - level q i := by
    change (∑ k, level (f q) k) - (∑ k, level q k) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single i
    · intro k _ hki
      have hkey : key k ≠ key i := fun h => hki (hk h)
      simp [level, f, stationProgramTag, stationExchangeTag, FlagStock.flip,
        hkey, stationSlotSwap_apply, hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨?_, ?_, Finset.sum_congr rfl hOcc, ?_⟩
  · apply Prod.ext
    · apply Prod.ext
      · funext z
        by_cases hz : z ∈ I
        · simp [f, g, stationProgramTag, stationExchangeTag, maskReplace, hz, hDisjoint hz]
        · by_cases hz' : z ∈ J <;>
            simp [f, g, stationProgramTag, stationExchangeTag, maskReplace, hz, hz']
      · funext k
        by_cases hki : k = key i
        · subst k
          simp [f, g, stationProgramTag, stationExchangeTag, FlagStock.flip, hKey]
        · by_cases hkj : k = key j
          · subst k
            simp [f, g, stationProgramTag, stationExchangeTag, FlagStock.flip, hki]
          · simp [f, g, stationProgramTag, stationExchangeTag, FlagStock.flip, hki, hkj]
    · funext k
      by_cases hki : k = i
      · subst k
        simp [f, g, stationProgramTag, stationSlotSwap_apply, hij]
      · by_cases hkj : k = j
        · subst k
          simp [f, g, stationProgramTag, stationSlotSwap_apply, hki]
        · simp [f, g, stationProgramTag, stationSlotSwap_apply, hki, hkj]
  · funext z
    by_cases hz : z ∈ I
    · simpa [maskReplace, hz] using hOcc z hz
    · simp [maskReplace, hz]
  · rw [hDelta (g p), hDelta p]
    simp [level, f, g, stationProgramTag, stationExchangeTag, FlagStock.flip,
      stationSlotSwap_apply, hKey, hij]

end QG.Scalar.Measurements.Stations
