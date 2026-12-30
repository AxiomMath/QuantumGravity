import QG.Geometry.Constraints.FieldSpaces

/-! Translation of the source equations on the weighted fields. -/

noncomputable section

namespace QG.Geometry
open ScalarModel

private def translateSlice {n d : ℕ} (x : Space3) (z : SobSlice n d) : SobSlice n d :=
  (fun i j => sobShift n d x (z.1 i j), sobShift n d x z.2)

/-- Translate every component of the completed free data. -/
def translateData {s : ℕ} (x : Space3) (z : FreeData s) : FreeData s :=
  (translateSlice x z.1, translateSlice x z.2)

/-- Translate the scalar and the three vector potentials. -/
def translatePotential {s : ℕ} (x : Space3) (u : Unknown s) : Unknown s :=
  (sobShift (s+3) 0 x u.1, fun i => sobShift (s+3) 0 x (u.2 i))

private theorem sobShift_zero_apply (n d : ℕ) (u : Sob n d) : sobShift n d 0 u = u := by
  refine (dense_tests n d).induction_on u (isClosed_eq (sobShift n d 0).continuous continuous_id) ?_
  intro f
  rw [sobShift_test]
  congr 1
  ext y
  simp

@[simp] theorem translateData_zero {s : ℕ} (z : FreeData s) : translateData 0 z = z := by
  cases z
  simp [translateData, translateSlice, sobShift_zero_apply]

@[simp] theorem translatePotential_zero {s : ℕ} (u : Unknown s) : translatePotential 0 u = u := by
  cases u
  simp [translatePotential, sobShift_zero_apply]

private theorem smooth_translateSlice (n d : ℕ) (z : Slice) (m : ℕ) :
    ContDiff ℝ m (fun x => translateSlice x (includeSlice n d z)) := by
  change ContDiff ℝ m (fun x =>
    (fun i j => sobShift n d x (includeTest n d (z.1.val i j)), sobShift n d x (includeTest n d z.2)))
  simp_rw [sobShift_test]
  exact (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    smooth_shiftTest n d (z.1.val i j) m).prodMk (smooth_shiftTest n d z.2 m)

set_option synthInstance.maxSize 512 in
theorem smooth_translateData (s : ℕ) (z : Label) (m : ℕ) :
    ContDiff ℝ m (fun x => translateData x (includeLabel s z)) :=
  (smooth_translateSlice (s+3) 0 z.1 m).prodMk (smooth_translateSlice (s+2) 1 z.2 m)

theorem continuous_translatePotential {s : ℕ} (u : Unknown s) :
    Continuous (fun x => translatePotential x u) :=
  (continuous_sobShift (s+3) 0 u.1).prodMk
    (continuous_pi fun i => continuous_sobShift (s+3) 0 (u.2 i))

private def shiftFun {A : Type*} (x : Space3) (f : Space3 → A) (y : Space3) : A := f (y + x)

/-- Evaluate the pointwise data at `y + x` in each component. -/
def Fields.shift (x : Space3) (z : Fields) : Fields :=
  ⟨fun i j => shiftFun x (z.q i j), shiftFun x z.phi,
    fun i j => shiftFun x (z.p i j), shiftFun x z.pi⟩

/-- Evaluate the pointwise potentials at `y + x` in each component. -/
def shiftPotentials (x : Space3) (w : Potentials) : Potentials :=
  ⟨shiftFun x w.u, fun i => shiftFun x (w.Y i)⟩

private theorem sobValue_translate (s d : ℕ) (u : Sob (s+1) d) (x : Space3) :
    sobValue s d (sobShift (s+1) d x u) = shiftFun x (sobValue s d u) :=
  funext (sobValue_shift s d u x)

theorem readData_translate {s : ℕ} (x : Space3) (z : FreeData s) :
    readData (translateData x z) = Fields.shift x (readData z) := by
  simp only [readData, translateData, translateSlice, Fields.shift, sobValue_translate]

theorem readPotential_translate {s : ℕ} (x : Space3) (u : Unknown s) :
    readPotential (translatePotential x u) = shiftPotentials x (readPotential u) := by
  simp only [readPotential, translatePotential, shiftPotentials, sobValue_translate]

private theorem partialD_shiftFun (x : Space3) (f : Function3) (i : Axis) :
    partialD (shiftFun x f) i = shiftFun x (partialD f i) := by
  funext y
  unfold partialD shiftFun
  rw [fderiv_comp_add_right]

private theorem grad2_shiftFun (x : Space3) (f : Function3) :
    grad2 (shiftFun x f) = shiftFun x (grad2 f) := by
  funext y
  simp only [grad2, partialD_shiftFun, shiftFun]

private theorem divergence_shiftFun (x : Space3) (Y : Vector3) :
    divergence (fun i => shiftFun x (Y i)) = shiftFun x (divergence Y) := by
  funext y
  simp only [divergence, partialD_shiftFun, shiftFun]

private theorem vectorLap_shiftFun (x : Space3) (Y : Vector3) (i : Axis) :
    vectorLap (fun j => shiftFun x (Y j)) i = shiftFun x (vectorLap Y i) := by
  funext y
  simp only [vectorLap, grad2_shiftFun, divergence_shiftFun, partialD_shiftFun, shiftFun]

private theorem metric_shift (x : Space3) (z : Fields) (c : Constants) (w : Potentials) :
    (Fields.shift x z).metric c (shiftPotentials x w) = shiftFun x (z.metric c w) := rfl

private theorem momentum_shift (x : Space3) (z : Fields) (c : Constants) (w : Potentials) :
    (Fields.shift x z).momentum c (shiftPotentials x w) = shiftFun x (z.momentum c w) := by
  funext y
  simp only [Fields.momentum, Fields.shift, shiftPotentials, partialD_shiftFun, shiftFun]

private theorem gamma3_shiftFun (x : Space3) (h : Metric3) (i j k : Axis) :
    (fun y => gamma3 (shiftFun x h) y i j k) = shiftFun x (fun y => gamma3 h y i j k) := by
  funext y
  have he (a b d : Axis) : partialD (fun z => shiftFun x h z a b) d y =
      partialD (fun z => h z a b) d (y+x) :=
    congrFun (partialD_shiftFun x (fun z => h z a b) d) y
  simp only [gamma3, he]
  rfl

private theorem ricci3_shiftFun (x : Space3) (h : Metric3) (i j : Axis) :
    (fun y => ricci3 (shiftFun x h) y i j) = shiftFun x (fun y => ricci3 h y i j) := by
  funext y
  have hg (a b c : Axis) : gamma3 (shiftFun x h) y a b c = gamma3 h (y+x) a b c :=
    congrFun (gamma3_shiftFun x h a b c) y
  simp only [ricci3, gamma3_shiftFun, partialD_shiftFun, hg, shiftFun]

private theorem flatGamma_shiftFun (x : Space3) (h : Metric3) (a i j : Axis) :
    flatGamma (shiftFun x h) a i j = shiftFun x (flatGamma h a i j) := by
  funext y
  have he (b c d : Axis) : partialD (fun z => shiftFun x h z b c) d y =
      partialD (fun z => h z b c) d (y+x) :=
    congrFun (partialD_shiftFun x (fun z => h z b c) d) y
  simp only [flatGamma, entryD, he]
  rfl

private theorem flatRicci_shiftFun (x : Space3) (h : Metric3) (i j : Axis) :
    flatRicci (shiftFun x h) i j = shiftFun x (flatRicci h i j) := by
  funext y
  simp only [flatRicci, flatGamma_shiftFun, partialD_shiftFun, shiftFun]

private theorem curvatureRemainder_shiftFun (x : Space3) (h : Metric3) :
    curvatureRemainder (shiftFun x h) = shiftFun x (curvatureRemainder h) := by
  funext y
  have hr (i j : Axis) : ricci3 (shiftFun x h) y i j = ricci3 h (y+x) i j :=
    congrFun (ricci3_shiftFun x h i j) y
  simp only [curvatureRemainder, curvatureVolume, scalar3, hr, flatRicci_shiftFun, shiftFun]

private theorem scalarSource_shift (x : Space3) (z : Fields) (c : Constants) (w : Potentials) :
    (Fields.shift x z).scalarSource c (shiftPotentials x w) = shiftFun x (z.scalarSource c w) := by
  funext y
  simp only [Fields.scalarSource, Fields.kinetic, metric_shift, momentum_shift,
    curvatureRemainder_shiftFun]
  simp only [Fields.shift, partialD_shiftFun]
  rfl

private theorem vectorSource_shift (x : Space3) (z : Fields) (c : Constants) (w : Potentials)
    (i : Axis) :
    (Fields.shift x z).vectorSource c (shiftPotentials x w) i = shiftFun x (z.vectorSource c w i) := by
  funext y
  have hg (a b d : Axis) : gamma3 (shiftFun x (z.metric c w)) y a b d =
      gamma3 (z.metric c w) (y+x) a b d :=
    congrFun (gamma3_shiftFun x (z.metric c w) a b d) y
  simp only [Fields.vectorSource, metric_shift, momentum_shift, hg]
  simp only [Fields.shift, partialD_shiftFun]
  rfl

theorem Equations.translate {c : Constants} {s : ℕ} {z : FreeData s} {u : Unknown s}
    (h : Equations c (readData z) (readPotential u)) (x : Space3) :
    Equations c (readData (translateData x z)) (readPotential (translatePotential x u)) := by
  rw [readData_translate, readPotential_translate]
  constructor
  · intro y
    rw [scalarSource_shift]
    change (readData z).scalarSource c (readPotential u) (y+x) =
      -grad2 (shiftFun x (readPotential u).u) y
    rw [grad2_shiftFun]
    exact h.1 (y+x)
  · intro i y
    rw [vectorSource_shift]
    change vectorLap (fun j => shiftFun x ((readPotential u).Y j)) i y =
      (readData z).vectorSource c (readPotential u) i (y+x)
    rw [vectorLap_shiftFun]
    exact h.2 i (y+x)

end QG.Geometry
