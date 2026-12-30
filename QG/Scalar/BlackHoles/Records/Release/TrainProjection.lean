import QG.Canonical.BlackHoles.Driven
import QG.Scalar.Geometry.Normalization.RecenterShear
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The white projection of the frozen train uses its original dated axes. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.BH.Driven QG.ScalarModel.Null QG.Boson
open QG.Canonical.BH.Driven QG.Canonical.TrainTransfer

namespace QG.Scalar.Records.RetainedTrain

open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear

variable {c : Constants} {x : Realized c} {n : ℕ}

/-- Both quadratures of the original complex packet. -/
def quadrature (packet : Fin n → Amp) (j : Fin n × Bool) : Amp :=
  if j.2 then Complex.I • packet j.1 else packet j.1

private theorem quadrature_valid {packet : Fin n → Amp}
    (hv : ∀ i, Amplitude (packet i)) (j : Fin n × Bool) :
    Amplitude (quadrature packet j) := by
  unfold quadrature
  split
  · exact amplitude_smul _ (hv j.1)
  · exact hv j.1

/-- The literal finite real subspace, allowing dependencies among the shifts. -/
def trainWhiteSpan (packet : Fin n → Amp) : Submodule ℝ realFrameSpace :=
  Submodule.span ℝ (Set.range (fun j => shift (quadrature packet j)))

instance trainWhiteSpan_finite (packet : Fin n → Amp) : FiniteDimensional ℝ (trainWhiteSpan packet) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance trainWhiteSpan_hasProjection (packet : Fin n → Amp) :
    (trainWhiteSpan packet).HasOrthogonalProjection := by
  let : CompleteSpace (trainWhiteSpan packet) :=
    (trainWhiteSpan packet).closed_of_finiteDimensional.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Finite rank counts both real quadratures. -/
theorem trainWhiteSpan_rank (packet : Fin n → Amp) :
    Module.finrank ℝ (trainWhiteSpan packet) ≤ 2 * n := by
  have hr := finrank_range_le_card (R := ℝ)
    (fun j : Fin n × Bool => (Boson.shift (quadrature packet j) : realFrameSpace))
  change Module.finrank ℝ (trainWhiteSpan packet) ≤ Fintype.card (Fin n × Bool) at hr
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using hr

/-- Real Hilbert orthogonal projection on the frozen list of quadratures. -/
def trainProjection (packet : Fin n → Amp) : realFrameSpace →L[ℝ] realFrameSpace :=
  (trainWhiteSpan packet).starProjection

private theorem whiteAxis_rep {packet : Fin n → Amp} (hv : ∀ i, Amplitude (packet i))
    (j : Fin n × Bool) :
    frameRep (-shift (quadrature packet j)) =ᵐ[volume] whiteAxis (quadrature packet j) := by
  change frameRep (-Boson.shift (quadrature packet j) : realFrameSpace) =ᵐ[volume] _
  rw [← neg_one_smul ℝ (Boson.shift (quadrature packet j))]
  refine (frameRep_real_smul _ _).trans ?_
  refine ((shift_rep (quadrature_valid hv j)).const_smul (-1 : ℝ)).trans ?_
  exact EventuallyEq.of_eq (by rw [neg_one_smul, ← negative_whiteAxis, neg_neg])

private theorem frameRep_sum {ι : Type} (E : Finset ι) (d : ι → ℝ)
    (u : ι → realFrameSpace) :
    frameRep (∑ j ∈ E, d j • u j : realFrameSpace) =ᵐ[volume]
      ∑ j ∈ E, d j • frameRep (u j) := by
  induction E using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Submodule.coe_zero] using realFrame_rep_zero
  | @insert j E hj ih =>
    simp only [Finset.sum_insert hj]
    exact (frameRep_add _ _).trans ((frameRep_real_smul _ _).add ih)

private theorem realFrame_eq {u v : realFrameSpace} (h : frameRep u =ᵐ[volume] frameRep v) :
    u = v := Subtype.ext (frameRep_ext h)

/-- The reset's frozen map represents the Hilbert orthogonal projection on
every real representative. -/
theorem resetProject_rep {packet : Fin n → Amp} (hv : ∀ i, Amplitude (packet i))
    (reset : Reset x packet) (u : realFrameSpace) {v : Amp} (hvRep : frameRep u =ᵐ[volume] v)
    (hvReal : RealSection v) :
    frameRep (trainProjection packet u) =ᵐ[volume] reset.project v := by
  obtain ⟨hr, ⟨d, hd⟩, ho⟩ := reset.projected v hvReal
  let q := realFrameOfAmp (reset.project v) hr
  let a := fun j : Fin n × Bool => -shift (quadrature packet j)
  have ha (j) : frameRep (a j) =ᵐ[volume] whiteAxis (quadrature packet j) :=
    whiteAxis_rep hv j
  have hq : frameRep q =ᵐ[volume] reset.project v := realFrameOfAmp_rep _ _
  have hqSum : q = ∑ j, d j • a j := by
    apply realFrame_eq
    refine (hq.trans hd).trans (EventuallyEq.symm ((frameRep_sum Finset.univ d a).trans ?_))
    have hall := eventually_all.mpr ha
    filter_upwards [hall] with k hk
    simp only [Finset.sum_apply, Pi.smul_apply, hk, quadrature]
  have hqMem : q ∈ trainWhiteSpan packet := by
    rw [hqSum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.neg_mem _
      (Submodule.subset_span (Set.mem_range_self j)))
  have hres (j) : ⟪a j, u - q⟫_ℝ = 0 := by
    have hpair : pairAmp (frameRep (a j)) (frameRep (u - q : realFrameSpace)) = 0 :=
      (realFrame_pair_congr (ha j) ((frameRep_sub _ _).trans (hvRep.sub hq))).trans (ho j)
    rw [realFrame_pair_rep, Complex.ofReal_eq_zero] at hpair
    exact hpair
  have horth : u - q ∈ (trainWhiteSpan packet)ᗮ := by
    intro w hw
    change w ∈ Submodule.span ℝ (Set.range (fun j => shift (quadrature packet j))) at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have hneg := hres j
      change ⟪-shift (quadrature packet j), u - q⟫_ℝ = 0 at hneg
      simpa using hneg
    | zero => simp
    | add y z _ _ hy hz => simp [inner_add_left, hy, hz]
    | smul t y _ hy =>
      change ⟪(t • y : realFrameSpace), u - q⟫_ℝ = 0
      exact (real_inner_smul_left y (u - q) t).trans (by rw [hy, mul_zero])
  change frameRep ((trainWhiteSpan packet).starProjection u) =ᵐ[volume] reset.project v
  rw [(trainWhiteSpan packet).eq_starProjection_of_mem_orthogonal hqMem horth]
  exact hq

variable {field : ScalarModel.Field x} {J₀ : ℝ} {F : Barrier} {f : Factors x}
variable {B : QG.Canonical.BH.System field f J₀ F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ}

/-- The reset is fed the inherited wave itself, with validity from the
axis assigned to the same lattice row in the mounted list. -/
theorem oldTrain_wave_valid (Q : Plan M A i h d ε C δ) (j : Fin Q.oldTrain.tape.n) :
    Amplitude (Q.oldTrain.wave j) := by
  rw [← (Q.oldList.sameLattice j).1]
  exact (Q.oldList.band (Q.oldList.fromLattice j)).1.1

end QG.Scalar.Records.RetainedTrain
