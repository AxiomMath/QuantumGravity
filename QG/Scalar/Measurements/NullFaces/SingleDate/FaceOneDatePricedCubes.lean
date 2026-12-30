import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrdinaryDyad

/-! Transport the exact ordinary dyad through the tagged cube enlargement
before selecting sites, then weaken the two multipliers on each cube. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

structure OneDateDyadWindow (G : OneDateOrdinaryGuard) where
  B : ℝ
  floorConstant : ℝ
  cU : ℝ
  cD : ℝ
  cap : ℝ
  t : ℝ
  good : Bool
  first : Bool
  aperture : 1 ≤ B
  positiveFloor : 0 < floorConstant
  cap_ge : 2 ≤ cap
  t_ge : 1 ≤ t
  first_label : first = true → t = 1
  goodPrice : cap ^ (5/3 : ℝ) ≤ G.κ ^ (8/3 : ℝ) * (floorConstant*cU)
  badPrice : cap ≤ floorConstant*cU
  quietCount : G.quiet ≤ floorConstant*cD
  boundedCount : G.bounded ^ (5/3 : ℝ) ≤
    G.κ ^ (8/3 : ℝ) * (floorConstant*cD*G.bounded ^ (-1/4 : ℝ))

namespace OneDateDyadWindow

variable {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G)

def price := OneDateOrdinaryGuard.inputPrice W.B W.floorConstant

def exception := OneDateOrdinaryGuard.inputException W.B W.floorConstant W.cD W.t

def ceiling := oneDatePassiveCeiling W.cU W.B W.t W.good

def cheapCutoff := oneDatePassiveCheapCutoff W.cD W.B W.t

def upperGood : Prop := W.good ∧ oneDateCrossover W.B < W.t

theorem measurable_price : Measurable W.price :=
  OneDateOrdinaryGuard.measurable_inputPrice _ _

theorem measurable_exception : Measurable W.exception :=
  OneDateOrdinaryGuard.measurable_inputException _ _ _ _

variable {F₀ : Hilbert} {hbar : ℝ} (F₀₀ : Fock F₀ hbar)

def dyad : Op F₀ := G.dyad F₀₀ W.good W.first W.cap W.t

theorem dyad_price_cut (v : F₀.E) :
    (faceStepEnergy F₀₀ W.measurable_price).P (Iic W.ceiling) (W.dyad F₀₀ v) =
      W.dyad F₀₀ v :=
  G.price_cut F₀₀ W.good W.first (by linarith [W.aperture]) W.positiveFloor W.cap_ge
    W.t_ge W.goodPrice W.badPrice v

theorem dyad_exception_cut (h : W.upperGood) (v : F₀.E) :
    (faceStepEnergy F₀₀ W.measurable_exception).P (Iic 32) (W.dyad F₀₀ v) =
      W.dyad F₀₀ v := by
  have hgood : W.good = true := h.1
  change (faceStepEnergy F₀₀ (OneDateOrdinaryGuard.measurable_inputException W.B W.floorConstant W.cD W.t)).P
    (Iic 32) (G.dyad F₀₀ W.good W.first W.cap W.t v) = G.dyad F₀₀ W.good W.first W.cap W.t v
  rw [hgood]
  exact G.exception_cut F₀₀ W.first W.aperture W.positiveFloor
    W.t_ge W.first_label W.quietCount W.boundedCount h.2 v

end OneDateDyadWindow

/-- On each cube the geometric dyadic floor is a lower bound for
the original normalized ordinary frequency at every momentum. -/
structure OneDateCubeFloor {ι : Type} (C : TaggedCubes ι) (b : Space3 → ℝ) where
  floor : ι → ℝ
  nonempty : ∀ Q, (C.cube Q).Nonempty
  lower : ∀ Q k, k ∈ C.cube Q → floor Q ≤ b k

namespace OneDateCubeFloor

variable {ι : Type} {C : TaggedCubes ι} {b : Space3 → ℝ} (P : OneDateCubeFloor C b)

def price (_P : OneDateCubeFloor C b) (Q : ι) : ℝ := sInf (b '' C.cube Q)

include P in
private theorem price_bddBelow (Q : ι) : BddBelow (b '' C.cube Q) := by
  refine ⟨P.floor Q, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact P.lower Q k hk

theorem price_le (Q : ι) (k : Space3) (hk : k ∈ C.cube Q) : P.price Q ≤ b k :=
  csInf_le (P.price_bddBelow Q) ⟨k, hk, rfl⟩

theorem floor_le_price (Q : ι) : P.floor Q ≤ P.price Q :=
  le_csInf ((P.nonempty Q).image _) (by
    rintro _ ⟨k, hk, rfl⟩
    exact P.lower Q k hk)

def exception (d : ℝ) (Q : ι) : ℝ :=
  OneDateOrdinaryGuard.exceptional d (P.floor Q)

theorem exception_le (d : ℝ) (Q : ι) (k : Space3) (hk : k ∈ C.cube Q) :
    P.exception d Q ≤ OneDateOrdinaryGuard.exceptional d (b k) :=
  OneDateOrdinaryGuard.exceptional_le _ _ _ _ le_rfl (P.lower Q k hk)

end OneDateCubeFloor

section Cuts

variable {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G)
  {ι : Type} {C : TaggedCubes ι} (P : OneDateCubeFloor C W.price)
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {F₀ : Hilbert} {hbar₀ : ℝ} (F₀₀ : Fock F₀ hbar₀)

theorem oneDateTagged_price_cut (v : F₀.E) :
    (C.cubeSpectrum P.price).P (Iic W.ceiling) (C.fockEmbed F₀₀ (W.dyad F₀₀ v)) =
      C.fockEmbed F₀₀ (W.dyad F₀₀ v) :=
  C.fockEmbed_cubeCut F₀₀ W.measurable_price P.price P.price_le W.ceiling _
    (W.dyad_price_cut F₀₀ v)

theorem oneDateTagged_exception_cut (h : W.upperGood) (v : F₀.E) :
    (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32) (C.fockEmbed F₀₀ (W.dyad F₀₀ v)) =
      C.fockEmbed F₀₀ (W.dyad F₀₀ v) :=
  C.fockEmbed_cubeCut F₀₀ W.measurable_exception (P.exception W.cheapCutoff)
    (P.exception_le W.cheapCutoff) 32 _ (W.dyad_exception_cut F₀₀ h v)

end Cuts
end QG.Scalar.Laboratory
