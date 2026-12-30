import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Strong subsequential compactness of the diagonal battery waits. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral QG.Boson
open QG.Scalar.Measurements.Stations
open private StationBatteryExchange.equipmentWait from
  QG.Scalar.Measurements.Stations.Writing.StationProgramWait
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

theorem flight_battery_limit {ι Key Group Slot : Type} [Fintype ι] [Fintype Key]
    [Fintype Group] [Fintype Slot] {c : Constants} (x : Realized c)
    (key : Group → Key) (D : ℕ → StationBatteryData Group Slot)
    {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (a t : ℕ → ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x (D 0) key (hl 0)
    let W := fun n => stationCopyBattery
      (stationBatteryApparatus (ι := ι) x (D n) key (hl n)) (l n) (a n) (t n)
    ∃ U : Unitary lab.H lab.H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ v, Tendsto (fun n => W (σ n) v) atTop (𝓝 (U v)) := by
  classical
  intro lab W
  let Tag := StationBatteryTag ι Key Group Slot
  -- Equipment levels use the flags and slots, independently of the occupations.
  let Pattern := (Key → Bool) × (Group → Slot)
  have : Fintype Pattern := inferInstanceAs (Fintype ((Key → Bool) × (Group → Slot)))
  let pattern (p : Tag) : Pattern := (p.1.2, p.2)
  let phase (n : ℕ) (q : Pattern) :=
    cis (-(t n-a n) * stationEquipmentLevel (ι := ι) (D n) key ((0, q.1), q.2))
  let circleTables : Set (Pattern → ℂ) := {f | ∀ q, f q ∈ Metric.sphere 0 1}
  have hCompact : IsCompact circleTables :=
    isCompact_pi_infinite fun _ => isCompact_sphere (0 : ℂ) 1
  have hCircle (n : ℕ) : phase n ∈ circleTables := by
    intro q
    change dist (phase n q) 0 = 1
    rw [dist_zero_right]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨z, hz, σ, hσ, hLimit⟩ := hCompact.tendsto_subseq hCircle
  let basis := stationEquipmentBasis ι Key Group Slot
  -- At unit time and scale, these levels give the limiting phases.
  let level (p : Tag) : ℝ := -(z (pattern p)).arg
  let S := stationBasisSpectrum c basis 1 level
  let V := Oscillator.waitUnitary c.hbar S 1
  have hV (p : Tag) : V (basis p) = z (pattern p) • basis p := by
    have hNorm : ‖z (pattern p)‖ = 1 := by
      rw [← dist_zero_right]
      exact hz (pattern p)
    have hArg : cis (z (pattern p)).arg = z (pattern p) := by
      rw [cis, mul_comm Complex.I]
      simpa only [hNorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (z (pattern p))
    change S.bounded (forward c.hbar 1) (basis p) = _
    rw [(basisDiagonal basis (fun i => c.hbar / 1 * level i)).boundedAt (forwardBB c.hbar 1) p,
      stationLevelPhase, show -(1 : ℝ) * level p / 1 = (z (pattern p)).arg by simp [level], hArg]
  let U := stationPrefixIdleLift (Records.swapLegs lab.split) V
  let column (p : x.H.E × Tag) := lab.split.pair p.1 (basis p.2)
  have hU (v : x.H.E) (p : Tag) : U (column (v,p)) = z (pattern p) • column (v,p) := by
    let T := pairWith (Records.swapLegs lab.split) v
    calc
      U (column (v,p)) = T (V (basis p)) :=
        QG.Scalar.Integration.splitUnitary_pair (Records.swapLegs lab.split) V
          (LinearIsometryEquiv.refl ℂ x.H.E) (basis p) v
      _ = T (z (pattern p) • basis p) := congrArg T (hV p)
      _ = _ := T.map_smul _ _
  have hW (n : ℕ) (v : x.H.E) (p : Tag) :
      W n (column (v,p)) = phase n (pattern p) • column (v,p) :=
    StationBatteryExchange.equipmentWait (D := D n) (key := key) (hL := hl n) (t n) (a n) v p
  have hField : Total (fun v : x.H.E => v) := by rw [totalSpan]; simp
  have hBasis : Total (fun p : Tag => basis p) :=
    basisTotal (H := StationEquipment ι Key Group Slot) basis
  have hTotal : Total column :=
    pair_total_of_total (H := x.H) (K := StationEquipment ι Key Group Slot) (L := lab.H)
      (u := fun v => v) (v := fun p : Tag => basis p) lab.split hField hBasis
  have hColumn (p : x.H.E × Tag) :
      Tendsto (fun n => W (σ n) (column p)) atTop (𝓝 (U (column p))) := by
    obtain ⟨v, p⟩ := p
    have hScalar : Tendsto (fun n => phase (σ n) (pattern p)) atTop (𝓝 (z (pattern p))) :=
      tendsto_pi_nhds.mp hLimit (pattern p)
    have hWeighted : Tendsto (fun n => W (σ n) (column (v,p))) atTop
        (𝓝 (z (pattern p) • column (v,p))) :=
      (hScalar.smul (tendsto_const_nhds (x := column (v,p)))).congr
        fun n => (hW (σ n) v p).symm
    exact (congrArg (fun y => Tendsto (fun n => W (σ n) (column (v,p))) atTop (𝓝 y))
      (hU v p)).mpr hWeighted
  have hStrong (v : lab.H.E) : Tendsto (fun n => W (σ n) v) atTop (𝓝 (U v)) :=
    unitary_tendsto_of_total (H := lab.H) (x := column) hTotal (fun n => W (σ n)) U hColumn v
  exact ⟨U, σ, hσ, hStrong⟩

end QG.Scalar.Fields
