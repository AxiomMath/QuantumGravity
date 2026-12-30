import QG.Scalar.Laboratory.Dials.LabTriangleCalibration
import QG.Spectral.Transport
import QG.Recognition.Uniform

/-! Compatibility with the exact translation and boost in the installed lab action. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Recognition

private def sectors {H : Hilbert} {h : ℝ} (F : Fock H h) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem expVec_eq {H : Hilbert} {h : ℝ} (F : Fock H h) {f : Amp}
    (hf : Amplitude f) : F.expVec f = (sectors F).expVec f :=
  (sectors F).ext fun n =>
    (F.exponential f hf n).trans ((sectors F).exponential hf n).symm

private theorem boost_eq {H : Hilbert} {h : ℝ} (F : Fock H h) (A : Lorentz) :
    F.boost A = (sectors F).boost A := by
  apply unitaryOnTotal (sectors F).total
  rintro ⟨f,hf⟩
  change F.boost A ((sectors F).expVec f) = (sectors F).boost A ((sectors F).expVec f)
  rw [(sectors F).helicity A f hf, ← expVec_eq F hf, F.helicity A _ hf,
    expVec_eq F (transform_valid A hf)]

variable {c : Constants} (x : Realized c)

private def translation (a : Four) : Unitary x.H x.H :=
  (x.energyMap.symm.trans (x.C.V a)).trans x.energyMap

private theorem translation_apply (a : Four) (v : x.H.E) :
    translation x a v = x.F.charge.bounded (character c.hbar a) v := by
  change x.energyMap (x.C.V a (x.energyMap.symm v)) =
    x.F.charge.bounded (character c.hbar a) v
  rw [x.C.translates]
  have ht := QG.Spectral.transportBounded x.Q.charges (charBB c.hbar a) (x.energyMap.symm v)
  change x.energyMap (x.C.charge.bounded (character c.hbar a) (x.energyMap.symm v)) =
    x.F.charge.bounded (character c.hbar a) (x.energyMap (x.energyMap.symm v)) at ht
  simpa only [LinearIsometryEquiv.apply_symm_apply] using ht

private theorem translation_continuous (v : x.H.E) :
    Continuous (fun a => translation x a v) :=
  x.energyMap.continuous.comp (x.C.stronglyContinuous (x.energyMap.symm v))

private def movedUnitary (S : ℝ) (X : Forty) : Unitary x.H x.H :=
  (x.F.boost (triangle.pose X)).trans (translation x (0, (S * c.length) • X 0))

private theorem moved_eq (S : ℝ) (X : Forty) :
    moved x triangle S X = unitaryOp (movedUnitary x S X) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.bounded (character c.hbar (0, (S * c.length) • X 0))
    (x.F.boost (triangle.pose X) v) = translation x _ (x.F.boost (triangle.pose X) v)
  rw [translation_apply]

theorem moved_centres (S : ℝ) : moved x triangle S centres = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.bounded (character c.hbar (0, (S * c.length) • centres 0))
    (x.F.boost (triangle.pose centres) v) = v
  rw [pose_centres, boost_eq, Sectors.boost_identity, centres_zero, smul_zero]
  change x.F.charge.bounded (character c.hbar 0) v = v
  rw [charZero, boundedOne]

private theorem rotation_continuous (v : x.H.E) :
    Continuous (fun X : good => x.F.boost (triangle.pose X) v) := by
  simp only [boost_eq]
  apply (sectors x.F).boost_continuous
  exact continuousOn_iff_continuous_domRestrict.mp pose_matrix_continuousOn

private theorem movedUnitary_continuous (S : ℝ) (v : x.H.E) :
    Continuous (fun X : good => movedUnitary x S X v) := by
  let a (X : good) : Four := (0, (S * c.length) • (X : Forty) 0)
  have hp : Continuous (fun X : good => (X : Forty) 0) :=
    (continuous_apply (0 : Fin 40)).comp continuous_subtype_val
  have ha : Continuous a := continuous_const.prodMk (hp.const_smul (S * c.length))
  exact continuousAction (fun X => translation x (a X))
    (fun v => (translation_continuous x v).comp ha) (rotation_continuous x v)

theorem moved_continuousOn (S : ℝ) (v : x.H.E) :
    ContinuousOn (fun X => moved x triangle S X v) good := by
  simp only [moved_eq]
  exact continuousOn_iff_continuous_domRestrict.mpr (movedUnitary_continuous x S v)

theorem moved_continuousAt_centres (S : ℝ) (v : x.H.E) :
    ContinuousAt (fun X => moved x triangle S X v) centres :=
  (moved_continuousOn x S v).continuousAt (good_open.mem_nhds centres_good)

private theorem movedUnitary_symm_continuous (S : ℝ) (v : x.H.E) :
    Continuous (fun X : good => (movedUnitary x S X).symm v) := by
  refine continuous_iff_continuousAt.mpr fun X => ?_
  let w := (movedUnitary x S X).symm v
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (movedUnitary_continuous x S w).continuousAt (x := X)
  have h0 : Tendsto (fun Y : good => dist (movedUnitary x S Y w) v) (𝓝 X) (𝓝 0) := by
    simpa only [w, LinearIsometryEquiv.apply_symm_apply, dist_self] using
      h.tendsto.dist (tendsto_const_nhds (x := v))
  refine h0.congr fun Y => ?_
  rw [dist_comm ((movedUnitary x S Y).symm v)]
  have hY := (movedUnitary x S Y).isometry.dist_eq w ((movedUnitary x S Y).symm v)
  rwa [LinearIsometryEquiv.apply_symm_apply] at hY

theorem moved_adjoint_continuousOn (S : ℝ) (v : x.H.E) :
    ContinuousOn (fun X => (moved x triangle S X).adjoint v) good := by
  simp only [moved_eq]
  have h (X : Forty) := (movedUnitary x S X).adjoint_eq_symm
  change ∀ X ∈ good, ContinuousWithinAt
    (fun Y => (unitaryOp (movedUnitary x S Y)).adjoint v) good X
  have he (Y : Forty) :
      (unitaryOp (movedUnitary x S Y)).adjoint v = (movedUnitary x S Y).symm v :=
    DFunLike.congr_fun (h Y) v
  simp only [he]
  exact continuousOn_iff_continuous_domRestrict.mpr (movedUnitary_symm_continuous x S v)

theorem moved_conjugate_continuousOn (S : ℝ) (D : Op x.H) (v : x.H.E) :
    ContinuousOn (fun X => (moved x triangle S X * D * (moved x triangle S X).adjoint) v) good := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hadj (Y : Forty) :
      (moved x triangle S Y).adjoint v = (movedUnitary x S Y).symm v := by
    rw [moved_eq]
    exact DFunLike.congr_fun (movedUnitary x S Y).adjoint_eq_symm v
  change Continuous (fun Y : good => moved x triangle S Y (D ((moved x triangle S Y).adjoint v)))
  have he : (fun Y : good => moved x triangle S Y (D ((moved x triangle S Y).adjoint v))) =
      fun Y : good => movedUnitary x S Y (D ((movedUnitary x S Y).symm v)) := by
    funext Y
    rw [hadj, moved_eq]
    rfl
  rw [he]
  exact continuousAction (fun Y : good => movedUnitary x S Y)
    (movedUnitary_continuous x S) (D.continuous.comp (movedUnitary_symm_continuous x S v))

end QG.Scalar.Laboratory.LabTriangle
