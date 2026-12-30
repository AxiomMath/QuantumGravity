import QG.Scalar.Measurements.Stations.QuantumFields.StationExchange

/-! The same sharp and cut construction at the writer and receiver ports. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}

private theorem flagUpdate_eq {κ : Type} (d e : DecidableEq κ) (y : κ → Bool) (key : κ) :
    @Function.update κ (fun _ => Bool) d y key (!y key) =
      @Function.update κ (fun _ => Bool) e y key (!y key) := by
  funext j
  by_cases h : j = key
  · subst j
    simp only [Function.update_self]
  · exact (@Function.update_of_ne κ (fun _ => Bool) d j key h (!y key) y).trans
      (@Function.update_of_ne κ (fun _ => Bool) e j key h (!y key) y).symm

/-- The sharp writer exchange and its number-cut generator on the same columns. -/
theorem exists_writerExchange (lab : Apparatus x) (T : OscFrame w k.Ports)
    (R : Columns lab.equipment (RegisterIndex k)) (I : Finset k.Ports)
    (key : Key k) (cap : ℕ) :
    ∃ (U : Unitary lab.H lab.H) (V : Op lab.H),
      StationFlags.Sharp lab T R I key U ∧ exchangeCut lab T R I key cap V := by
  obtain ⟨U, hU⟩ := exists_stationSharp lab T R I key
  obtain ⟨V, hself, hnorm, hV⟩ := exists_stationExchangeCut lab T R I key U hU cap
  refine ⟨U, V, hU, hself, hnorm, fun a b y v u => ?_⟩
  have hflag : @Function.update (Key k) (fun _ => Bool)
      (fun a b => Classical.propDecidable (a = b)) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  simpa only [hU a b y v u, hflag] using hV a b y v u

/-- The sharp receiver exchange and its number-cut generator on the full
row ports, including the columns outside the selected row. -/
theorem exists_readerExchange (A : StationRows.Layout k) (lab : Apparatus x)
    (T : OscFrame w A.Ports) (R : Columns lab.equipment (StationRows.RegisterIndex A))
    (I : Finset A.Ports) (key : A.Keys) (cap : ℕ) :
    ∃ (U : Unitary lab.H lab.H) (V : Op lab.H),
      StationFlags.Sharp lab T R I key U ∧ StationRows.exchangeCut A lab T R I key cap V := by
  obtain ⟨U, hU⟩ := exists_stationSharp lab T R I key
  obtain ⟨V, hself, hnorm, hV⟩ := exists_stationExchangeCut lab T R I key U hU cap
  refine ⟨U, V, hU, hself, hnorm, fun a b y v u => ?_⟩
  have hflag : @Function.update A.Keys (fun _ => Bool)
      (fun a b => Classical.propDecidable (a = b)) y key (!y key) =
      Function.update y key (!y key) := flagUpdate_eq _ _ y key
  simpa only [hU a b y v u, hflag] using hV a b y v u

end QG.Scalar.Measurements.Stations
