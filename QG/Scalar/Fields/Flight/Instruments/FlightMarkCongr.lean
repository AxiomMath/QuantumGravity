import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotColumnGauge
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! Congruence of selected occupation operators under matching returned Weyl lines. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.StationFlags QG.Scalar.Measurements.Stations
open Canonical.InstalledSupply (ladderAt)
open scoped InnerProductSpace
open QG.Scalar.Laboratory (labColumnTotal)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotColumns_of_stone)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {w : Field x} {ι σ τ : Type}
    [Fintype ι] [Countable σ] [Countable τ] {e : (ι → ℕ) ≃ σ × τ}

omit [Fintype ι] in
private theorem markFactor_pull {T T' : Columns x.H (ι → ℕ)}
    {J : Unitary x.H x.H} {I : Unitary T.rem T'.rem}
    (hI : ∀ n v, J (T.V n v) = T'.V n (I v))
    (G : StationColumnFactor T e) (G' : StationColumnFactor T' e)
    (X : Op (StationCountRegister σ)) :
    pullOp J (G'.split.left.pull X) = G.split.left.pull X := by
  apply onTotal (labColumnTotal T)
  rintro ⟨m, v⟩
  apply eqByTotal (labColumnTotal T)
  rintro ⟨n, u⟩
  change ⟪T.V n u, J.symm (G'.split.left.pull X (J (T.V m v)))⟫_ℂ =
    ⟪T.V n u, G.split.left.pull X (T.V m v)⟫_ℂ
  calc
    _ = ⟪J (T.V n u), G'.split.left.pull X (J (T.V m v))⟫_ℂ := by
      simpa only [J.apply_symm_apply] using
        (J.inner_map_map (T.V n u) (J.symm (G'.split.left.pull X (J (T.V m v))))).symm
    _ = _ := by
      rw [hI n u, hI m v, ← G'.column n (I u), ← G'.column m (I v), G'.split.first,
        G'.split.inner, G'.restSplit.inner, I.inner_map_map,
        ← G.column n u, ← G.column m v, G.split.first, G.split.inner, G.restSplit.inner]

/-- Any ordinary number frame on the incident list gives the same operator
on its selected occupations. In particular one can choose it before the
measurement date and the physical frame. -/
theorem flight_mark_pull {T : OscFrame w ι} {g : AxisIndex ι → Amp}
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    {U : Unitary x.H x.H}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    {Z : Columns x.H (ι → ℕ)}
    (hZ : ∀ i, ladderAt Z (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (g (i,false))) (w.freeΦ (g (i,true))) i)
    (G : StationColumnFactor T.toColumns e) (G' : StationColumnFactor Z e)
    (X : Op (StationCountRegister σ)) :
    pullOp U (G.split.left.pull X) = G'.split.left.pull X := by
  have hBack (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
      x.F.D (t • g j) (U.symm v) = U.symm (w.W (t • axis T j) v) := by
    apply U.injective
    rw [← hU,U.apply_symm_apply,U.apply_symm_apply]
  obtain ⟨I,hI⟩ := pilotColumns_of_stone T Z U.symm
    (fun i => w.freeΦ (g (i,false))) (fun i => w.freeΦ (g (i,true)))
    (fun i => stone_law (w.physical _ (T.skew.1 i).1) (w.ordinary _ (hg.1 i).1)
      U.symm (hBack (i,false)))
    (fun i => stone_law (w.physical _ (T.skew.1 i).2) (w.ordinary _ (hg.1 i).2)
      U.symm (hBack (i,true))) hZ
  have h (n : ι → ℕ) (v : Z.rem.E) : U (Z.V n v) = T.V n (I.symm v) := by
    apply U.symm.injective
    rw [U.symm_apply_apply,hI,I.apply_symm_apply]
  exact markFactor_pull h G' G X

theorem flight_mark_congr {T T' : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U V : Unitary x.H x.H}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hV : ∀ j (t : ℝ) v, w.W (t • axis T' j) (V v) = V (x.F.D (t • g j) v))
    (G : StationColumnFactor T.toColumns e) (G' : StationColumnFactor T'.toColumns e)
    (X : Op (StationCountRegister σ)) :
    pullOp U (G.split.left.pull X) = pullOp V (G'.split.left.pull X) := by
  let J := U.symm.trans V
  have hJ (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
      w.W (t • axis T' j) (J v) = J (w.W (t • axis T j) v) := by
    change w.W (t • axis T' j) (V (U.symm v)) = V (U.symm (w.W (t • axis T j) v))
    have he := hU j t (U.symm v)
    rw [U.apply_symm_apply] at he
    rw [hV, he, U.symm_apply_apply]
  obtain ⟨I, hI⟩ := pilotColumns_of_stone T T'.toColumns J
    (fun i => w.Φ (T'.q i)) (fun i => w.Φ (T'.p i))
    (fun i => stone_law (w.physical _ (T.skew.1 i).1) (w.physical _ (T'.skew.1 i).1) J
      (fun t v => by simpa [Canonical.StationFlags.axis] using hJ (i, false) t v))
    (fun i => stone_law (w.physical _ (T.skew.1 i).2) (w.physical _ (T'.skew.1 i).2) J
      (fun t v => by simpa [Canonical.StationFlags.axis] using hJ (i, true) t v))
    T'.numbers
  have hMark := markFactor_pull hI G G' X
  apply ContinuousLinearMap.ext
  intro p
  change U.symm (G.split.left.pull X (U p)) = V.symm (G'.split.left.pull X (V p))
  have hAt := DFunLike.congr_fun hMark (U p)
  change J.symm (G'.split.left.pull X (J (U p))) = G.split.left.pull X (U p) at hAt
  have hIn : J (U p) = V p := V.congr_arg (U.symm_apply_apply p)
  rw [hIn] at hAt
  rw [← hAt]
  exact U.symm_apply_apply _

end QG.Scalar.Fields
