import QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
import QG.Boson.Removal.Normal
import QG.Boson.Removal.Linear

/-! The common spectator inner product in the Cartesian gap contact. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Removal Fields

open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private wickShellPairChart wickShellPairChart_preserving wickShellFibreChart_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure
open private countContact_join_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private dm_zero_probability from QG.Boson.Removal.Linear
open private exponentialIntegral from QG.Boson.Removal.Normal

private theorem datedGap_pair_raw_ae {m : ℕ} {u v : Sector (2+m)} (h : u =ᵐ[volume] v) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      raw u (regularPairChart p.2) p.1 = raw v (regularPairChart p.2) p.1 := by
  have hJoined : ∀ᵐ p : Modes 2 × Modes m ∂(dm 2).prod (dm m),
      raw u p.1 p.2 = raw v p.1 p.2 := by
    filter_upwards [ae_join h] with p hp
    exact congrArg (_ * ·) hp
  exact (wickShellPairChart_preserving m).quasiMeasurePreserving.ae hJoined

private theorem datedGap_single_raw_ae {m : ℕ} {u v : Sector (1+m)} (h : u =ᵐ[volume] v) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m, ∀ d : Spins 1,
      raw u ((fun _ => p.2.1), d) p.1 = raw v ((fun _ => p.2.1), d) p.1 := by
  have hMode : ∀ᵐ q : Modes (1+m) ∂dm (1+m), u q.1 = v q.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hInput : ∀ᵐ p : (Modes m × Space3) × Spins 1 ∂((dm m).prod volume).prod Measure.count,
      raw u ((fun _ => p.1.2), p.2) p.1.1 = raw v ((fun _ => p.1.2), p.2) p.1.1 := by
    filter_upwards [(countContact_join_preserving m).quasiMeasurePreserving.ae hMode] with p hp
    exact congrArg (_ * ·) (congrFun hp (join ((fun _ => p.1.2), p.2) p.1.1).2)
  have hForall : ∀ᵐ p : Modes m × Space3 ∂(dm m).prod volume, ∀ d : Spins 1,
      raw u ((fun _ => p.2), d) p.1 = raw v ((fun _ => p.2), d) p.1 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hInput] with p hp
    exact Measure.ae_count_iff.mp hp
  exact ((Measure.quasiMeasurePreserving_fst (μ := (dm m).prod volume)
    (ν := regularPairFibreMeasure)).comp
    (wickShellFibreChart_preserving m).quasiMeasurePreserving).ae hForall

private theorem datedGap_contact_congr {m : ℕ} (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (ℓ s : ℝ) {u u' : Sector (2+m)} {v v' : Sector (1+m)}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    cartesianShellContact c R ρ ℓ s u v =ᵐ[relativeEntry_wickShellMeasure m]
      cartesianShellContact c R ρ ℓ s u' v' := by
  filter_upwards [datedGap_pair_raw_ae hu, datedGap_single_raw_ae hv] with p hp hq
  simp only [cartesianShellContact, wickVertexCubeKernelWave, hp, hq]

private theorem datedGap_exponential_zero (f : Amp) (e : Modes 0) :
    exponentialSector f 0 e.1 e.2 = 1 := by
  simp [exponentialSector]

private theorem datedGap_raw_empty {d : ℕ} (f : Amp) (a : Modes d) (e : Modes 0) :
    raw (n := 0) (exponentialSector f (d + 0)) a e = modeProd f a := by
  simpa only [datedGap_exponential_zero, mul_one] using raw_exponential f a e

private theorem datedGap_contact_exponential {m : ℕ} (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (ℓ s : ℝ) (f g : Amp) (e : Modes 0) (p : RegularWickShellCoordinates m) :
    cartesianShellContact c R ρ ℓ s (exponentialSector f (2+m)) (exponentialSector g (1+m)) p =
      (conj (exponentialSector f m p.1.1 p.1.2) * exponentialSector g m p.1.1 p.1.2) *
        cartesianShellContact (m := 0) c R ρ ℓ s
          (exponentialSector f 2) (exponentialSector g 1) (e, p.2) := by
  simp only [cartesianShellContact, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [wickVertexContactMomenta, wickVertexCubeKernelSpin, wickVertexCubeKernelWave,
    raw_exponential (n := m), datedGap_raw_empty (d := 2), datedGap_raw_empty (d := 1), map_mul]
  ring

/-- With exponential-sector inputs, the spectator coordinates contribute
exactly their inner product. The remaining integral is the contact with no
spectators, using the same cutoff and spin sum. -/
theorem datedGap_spectator (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    (m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (A : Sector (2+m)) (B : Sector (1+m)) (a : Sector 2) (b : Sector 1)
    (hA : A =ᵐ[volume] exponentialSector f (2+m))
    (hB : B =ᵐ[volume] exponentialSector g (1+m))
    (ha : a =ᵐ[volume] exponentialSector f 2) (hb : b =ᵐ[volume] exponentialSector g 1) :
    (∫ p, cartesianShellContact c R ρ ℓ s A B p ∂relativeEntry_wickShellMeasure m) =
      sectorInner (exponentialSector f m) (exponentialSector g m) *
        ∫ p, cartesianShellContact (m := 0) c R ρ ℓ s a b p ∂relativeEntry_wickShellMeasure 0 := by
  let e : Modes 0 := (Fin.elim0, Fin.elim0)
  let U (q : Modes m) := conj (exponentialSector f m q.1 q.2) * exponentialSector g m q.1 q.2
  let V (q : Space3 × RegularPairFibre) :=
    cartesianShellContact (m := 0) c R ρ ℓ s (exponentialSector f 2) (exponentialSector g 1) (e, q)
  have hBase : (∫ q, V q ∂volume.prod regularPairFibreMeasure) =
      ∫ p, cartesianShellContact (m := 0) c R ρ ℓ s a b p ∂relativeEntry_wickShellMeasure 0 := by
    let _ := dm_zero_probability
    calc
      _ = ∫ p : RegularWickShellCoordinates 0, V p.2 ∂relativeEntry_wickShellMeasure 0 := by
        rw [relativeEntry_wickShellMeasure, integral_fun_snd, probReal_univ, one_smul]
      _ = _ := by
        have hFixed : (fun p : RegularWickShellCoordinates 0 => V p.2) =ᵐ[relativeEntry_wickShellMeasure 0]
            cartesianShellContact (m := 0) c R ρ ℓ s (exponentialSector f 2) (exponentialSector g 1) := by
          apply ae_of_all
          intro p
          simpa only [V, datedGap_exponential_zero, map_one, one_mul] using
            (datedGap_contact_exponential c R ρ ℓ s f g e p).symm
        exact integral_congr_ae (hFixed.trans (datedGap_contact_congr c R ρ ℓ s ha hb).symm)
  calc
    _ = ∫ p : RegularWickShellCoordinates m, U p.1 * V p.2 ∂relativeEntry_wickShellMeasure m := by
      apply integral_congr_ae
      exact (datedGap_contact_congr c R ρ ℓ s hA hB).trans
        (Eventually.of_forall (datedGap_contact_exponential c R ρ ℓ s f g e))
    _ = (∫ q, U q ∂dm m) * (∫ q, V q ∂volume.prod regularPairFibreMeasure) :=
      integral_prod_mul U V
    _ = _ := by
      rw [hBase, show (∫ q, U q ∂dm m) =
        sectorInner (exponentialSector f m) (exponentialSector g m) from exponentialIntegral hf hg]

/-- A zero wave on either side makes the Cartesian gap contact vanish. -/
theorem datedGap_spectator_zero (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    {m : ℕ} (A : Sector (2+m)) (B : Sector (1+m))
    (h : A =ᵐ[volume] 0 ∨ B =ᵐ[volume] 0) :
    (∫ p, cartesianShellContact c R ρ ℓ s A B p ∂relativeEntry_wickShellMeasure m) = 0 := by
  suffices hZero : cartesianShellContact c R ρ ℓ s A B =ᵐ[relativeEntry_wickShellMeasure m] 0 by
    rw [integral_congr_ae hZero]
    exact integral_zero _ _
  have hRaw {d : ℕ} (a : Modes d) (q : Modes m) : raw 0 a q = 0 := by
    simp [raw]
  rcases h with hA | hB
  · refine (datedGap_contact_congr c R ρ ℓ s hA EventuallyEq.rfl).trans (ae_of_all _ fun p => ?_)
    simp [cartesianShellContact, wickVertexCubeKernelWave, hRaw]
  · refine (datedGap_contact_congr c R ρ ℓ s EventuallyEq.rfl hB).trans (ae_of_all _ fun p => ?_)
    simp [cartesianShellContact, wickVertexCubeKernelWave, hRaw]

end QG.Scalar.Scattering
