import QG.ScalarModel.WickField

noncomputable section
open Filter MeasureTheory

namespace QG.Boson
open ScalarModel

def planeTriple (p : Space3 × Space3) : Shell 3 := ![p.1, p.2, -p.1 - p.2]

private theorem plane_swap :
    MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
  Measure.measurePreserving_swap

private theorem plane_flip :
    MeasurePreserving (fun p : Space3 × Space3 => (p.1, -p.1 - p.2)) volume volume := by
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hprod : MeasurePreserving (fun p : Space3 × Space3 => (p.1, -p.2)) volume volume :=
    (MeasurePreserving.id volume).prod hneg
  convert hprod.comp (measurePreserving_prod_add (volume : Measure Space3) volume) using 1
  ext p <;> simp [neg_add_eq_sub]

private theorem plane_cycle :
    MeasurePreserving (fun p : Space3 × Space3 => (p.2, -p.1 - p.2)) volume volume := by
  convert plane_flip.comp plane_swap using 1
  ext p <;> simp [sub_eq_add_neg, add_comm]

theorem plane_pair (i j : Fin 3) (h : i ≠ j) :
    MeasurePreserving (fun p => (planeTriple p i, planeTriple p j)) volume volume := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact MeasurePreserving.id _
  · exact plane_flip
  · exact plane_swap
  · exact (h rfl).elim
  · exact plane_cycle
  · exact plane_swap.comp plane_flip
  · exact plane_swap.comp plane_cycle
  · exact (h rfl).elim

theorem plane_permute (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (fun p => (planeTriple p (σ 0), planeTriple p (σ 1))) volume volume :=
  plane_pair _ _ (fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h))

theorem plane_leg_quasiMeasurePreserving (i : Fin 3) :
    Measure.QuasiMeasurePreserving (fun p => planeTriple p i) volume volume := by
  fin_cases i
  · exact Measure.quasiMeasurePreserving_fst
  · exact Measure.quasiMeasurePreserving_snd
  · exact Measure.quasiMeasurePreserving_snd.comp plane_flip.quasiMeasurePreserving

theorem plane_leg_congr {E : Type*} {f g : Space3 → E}
    (h : f =ᵐ[volume] g) (i : Fin 3) :
    (fun p => f (planeTriple p i)) =ᵐ[volume] fun p => g (planeTriple p i) :=
  (plane_leg_quasiMeasurePreserving i).ae_eq_comp h

def spinTriple (a b d : Component) (K : Shell 3 → ℂ) (f g h : Amp)
    (p : Space3 × Space3) : ℂ :=
  K (planeTriple p) * f p.1 a * g p.2 b * h (-p.1 - p.2) d

theorem spinTriple_congr (a b d : Component) (K : Shell 3 → ℂ) {f f' g g' h h' : Amp}
    (hf : (fun k => f k a) =ᵐ[volume] fun k => f' k a)
    (hg : (fun k => g k b) =ᵐ[volume] fun k => g' k b)
    (hh : (fun k => h k d) =ᵐ[volume] fun k => h' k d) :
    spinTriple a b d K f g h =ᵐ[volume] spinTriple a b d K f' g' h' := by
  filter_upwards [plane_leg_congr hf 0, plane_leg_congr hg 1, plane_leg_congr hh 2]
    with p hp hq hr
  change f p.1 a = f' p.1 a at hp
  change g p.2 b = g' p.2 b at hq
  change h (-p.1 - p.2) d = h' (-p.1 - p.2) d at hr
  rw [spinTriple, spinTriple, hp, hq, hr]

end QG.Boson
