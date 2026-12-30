import QG.Scalar.Measurements.Stations.Cells.StationCellCombination
import QG.Scalar.Measurements.Stations.Cells.StationCellJoined
import QG.Scalar.Measurements.Stations.Cells.StationCellPatch

/-! Joined radial estimates on the actual affine cell list. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {n : ℕ} {ρ : Type} {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint} {G b y r B : ℝ} {u θ : ℝ × ℝ} {I : Band}
  (T : StationCellChoice M U G b u y r) (F : StationCellBasis n)

def StationCellChoice.row (θ : ℝ × ℝ) (J : Cell) (a : Bool → ℝ) (x : ℝ) : ℝ :=
  let p := stationCellCoord b θ J
  a false * T.placed F false p x + a true * T.placed F true p x

def StationCellChoice.radial {ι : Type} [Fintype ι] (θ : ℝ × ℝ)
    (cell : ι → Cell) (a : ι → Bool → ℝ) (x : ℝ) : ℝ :=
  ∑ i, T.row F θ (cell i) (a i) x

private theorem stationCellRow_smooth (hI : StationCellPatch b y r I)
    (hθ : θ ∈ Metric.closedBall u r) {J : Cell} (hJ : J.range ⊆ I.range)
    (hm : J.lower + J.upper = 2*J.center) (hB : 7*b/8 < B) (a : Bool → ℝ) :
    ContDiff ℝ ∞ (T.row F θ J a) ∧ tsupport (T.row F θ J a) ⊆ Ioo J.lower J.upper := by
  have h := (hI.pair T F hθ hJ hm hB).1
  let p := stationCellCoord b θ J
  refine ⟨(contDiff_const.mul (h false).1).add (contDiff_const.mul (h true).1),?_⟩
  exact (tsupport_add (fun x => a false * T.placed F false p x)
    (fun x => a true * T.placed F true p x)).trans
      (union_subset (tsupport_mul_subset_right.trans (h false).2.1)
        (tsupport_mul_subset_right.trans (h true).2.1))

private theorem stationCellRow_energy (hI : StationCellPatch b y r I)
    {J : Cell} (hJ : J.range ⊆ I.range)
    (hm : J.lower + J.upper = 2*J.center) (hB : 7*b/8 < B) (a : Bool → ℝ) :
    let p := stationCellCoord b θ J
    let f := fun x => a false*T.profile F false p x + a true*T.profile F true p x
    (∫ t in (0 : ℝ)..B, (deriv (T.row F θ J a) t)^2) =
      (J.upper-J.lower)⁻¹ * ∫ t : ℝ, (deriv f t)^2 := by
  intro p f
  have h (s : Bool) := stationCellMix_smooth F.test F.smooth (T.weight s p)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (h false).1).add (contDiff_const.mul (h true).1)
  have hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3) :=
    (tsupport_add (fun x => a false * T.profile F false p x)
      (fun x => a true * T.profile F true p x)).trans
        (union_subset (tsupport_mul_subset_right.trans (h false).2)
          (tsupport_mul_subset_right.trans (h true).2))
  have hd := J.ordered.1.trans J.ordered.2
  have hl : 0 < J.lower := (sub_pos.mpr I.inside.2).trans
    (hJ (left_mem_Icc.mpr hd.le)).1
  have hu : J.upper < B := (hJ (right_mem_Icc.mpr hd.le)).2.trans_le (hI.top.trans hB.le)
  have he : T.row F θ J a = stationCellScale J.center (J.upper-J.lower) f := by
    change stationCellScale (b*p.2.1) (b*p.2.2) f = _
    rw [show b*p.2.1 = J.center from mul_div_cancel₀ _ hI.positive.ne',
      show b*p.2.2 = J.upper-J.lower from mul_div_cancel₀ _ hI.positive.ne']
  rw [he]
  exact stationCellScale_energy (sub_pos.mpr hd) (by linarith only [hd,hm,hl])
    (by linarith only [hd,hm,hu]) hf hs

/-- The physical affine derivative mass is comparable to the squared
coefficient norm divided by the common width. The same constants work
for every matrix, retained sublist, parameter and face endpoint. -/
theorem StationCellBasis.radial_estimates :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ρ : Type} {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
        {U : Set StationCellPoint} {G b y r B w : ℝ} {u θ : ℝ × ℝ} {I : Band}
        (T : StationCellChoice M U G b u y r), StationCellPatch b y r I →
        θ ∈ Metric.closedBall u r → 7*b/8 < B → 0 < w →
        ∀ {ι : Type} [Fintype ι] (cell : ι → Cell),
          (∀ i, (cell i).range ⊆ I.range) →
          (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
          (∀ i, (cell i).upper - (cell i).lower = w) →
          (∀ i j, i ≠ j → Disjoint (cell i).range (cell j).range) →
          ∀ a a' : ι → Bool → ℝ,
            let f := T.radial F θ cell a
            let g := T.radial F θ cell a'
            let q := ∑ i, ((a i false)^2 + (a i true)^2)
            c/w*q ≤ (∫ x in (0:ℝ)..B, (deriv f x)^2) ∧
            (∫ x in (0:ℝ)..B, (deriv f x)^2) ≤ C/w*q ∧
            -(∫ x in (0:ℝ)..B, f x * deriv g x - deriv f x * g x) =
              ∑ i, (a i false*a' i true - a i true*a' i false) := by
  obtain ⟨c,hc,C,hC,hMass⟩ := stationCellCombination_energy F.test F.smooth F.skew
  refine ⟨c,hc,C,hC,?_⟩
  intro ρ M U G b y r B w u θ I T hI hθ hB hw ι _ cell hIn hMid hWidth hSep a a' f g q
  have hs (d : ι → Bool → ℝ) (i : ι) :=
    stationCellRow_smooth T F hI hθ (hIn i) (hMid i) hB (d i)
  have hd (d d' : ι → Bool → ℝ) (i j : ι) (hij : i ≠ j) :=
    (hSep i j hij).mono ((hs d i).2.trans Ioo_subset_Icc_self)
      ((hs d' j).2.trans Ioo_subset_Icc_self)
  have hPair := stationCellJoined_skew B (fun i => (hs a i).1) (fun i => (hs a' i).1) (hd a a')
  have hEnergy := stationCellJoined_energy B (fun i => (hs a i).1) (hd a a)
  have hRow (i : ι) :
      let m := (a i false)^2 + (a i true)^2
      let e := ∫ x in (0:ℝ)..B, (deriv (T.row F θ (cell i) (a i)) x)^2
      c/w*m ≤ e ∧ e ≤ C/w*m := by
    dsimp only
    rw [stationCellRow_energy T F (θ := θ) hI (hIn i) (hMid i) hB (a i),hWidth i]
    have h := hMass _ (T.unit _ (hI.coord hθ (hIn i))) (a i false) (a i true)
    rw [div_eq_inv_mul,div_eq_inv_mul,mul_assoc,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hw.le),
      mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hw.le)⟩
  refine ⟨?_,?_,hPair.trans ?_⟩
  · change c/w * (∑ i, ((a i false)^2 + (a i true)^2)) ≤ _
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => (hRow i).1).trans_eq hEnergy.symm
  · change _ ≤ C/w * (∑ i, ((a i false)^2 + (a i true)^2))
    rw [Finset.mul_sum]
    exact hEnergy.trans_le (Finset.sum_le_sum fun i _ => (hRow i).2)
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hSmooth,hSkew⟩ := hI.pair T F hθ (hIn i) (hMid i) hB
    exact stationCellCombination_skew (hSmooth false).1 (hSmooth true).1 hSkew
      (a i false) (a i true) (a' i false) (a' i true)

end QG.Scalar.Measurements.Stations
