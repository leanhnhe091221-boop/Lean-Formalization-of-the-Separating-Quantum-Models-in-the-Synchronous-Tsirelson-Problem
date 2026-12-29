import SynchronousBinary.Tsirelson.FlowSectionChart

/-! Varying physical weights in Lemma 7.2. Scalar weights in a family
become coordinatewise real linear multipliers on the bounded product. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1100000

variable {ι : Type*}

/-- A bounded family of physical data. Both the parameters and the
auxiliary coefficient algebras are allowed to vary. -/
structure Varying (A : ι → Type*) [∀ j, NormedRing (A j)]
    [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)] where
  F : ∀ j, Frame (A j)
  K : ℝ
  hK : 0 ≤ K
  hw : ∀ j i, |(F j).w i| ≤ K
  hs : ∀ j i, ‖(F j).s i‖ ≤ K
  hE : ∀ j, ‖(F j).E‖ ≤ K
  hT : ∀ j i, ‖(F j).T i‖ ≤ K
  hU : ∀ j i, ‖(F j).U i‖ ≤ K

namespace Varying

section Operators
variable {X Y : ι → Type*} [∀ j, NormedAddCommGroup (X j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (X j)] [∀ j, NormedSpace ℝ (Y j)]

omit [∀ j, NormedSpace ℝ (X j)] in
theorem bounded {f : ∀ j, X j} {K : ℝ} (h : ∀ j, ‖f j‖ ≤ K) : Memℓp f ∞ :=
  memℓp_infty ⟨K, by rintro _ ⟨i,rfl⟩; exact h i⟩

def lift (L : ∀ j, X j →L[ℝ] Y j) {K : ℝ} (hK : 0 ≤ K) (h : ∀ j, ‖L j‖ ≤ K) :
    lp X ∞ →L[ℝ] lp Y ∞ :=
  let b (x : lp X ∞) (j : ι) : ‖L j (x j)‖ ≤ K * ‖x‖ :=
    ((L j).le_of_opNorm_le (h j) (x j)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) hK)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun j => L j (x j), bounded (b x)⟩
      map_add' := fun x y => lp.ext (funext fun j => map_add (L j) (x j) (y j))
      map_smul' := fun c x => lp.ext (funext fun j => map_smul (L j) c (x j)) }
    K (fun x => lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg _)) (b x))

end Operators

variable {A : ι → Type*} [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)]
  [∀ j, StarRing (A j)] (D : Varying A)

def W (i : Fin 4) : lp A ∞ →L[ℝ] lp A ∞ :=
  lift (X := A) (Y := A) (fun j => (D.F j).w i • ContinuousLinearMap.id ℝ (A j)) D.hK
    (fun j => by
      apply ContinuousLinearMap.opNorm_le_bound _ D.hK
      intro x
      change ‖(D.F j).w i • x‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (D.hw j i) (norm_nonneg _))

def E : lp A ∞ →L[ℝ] lp A ∞ :=
  lift (X := A) (Y := A) (fun j => (D.F j).E) D.hK D.hE

def T (i : Fin 4) : lp A ∞ →L[ℝ] lp A ∞ :=
  lift (X := A) (Y := A) (fun j => (D.F j).T i) D.hK (fun j => D.hT j i)

def U (i : Fin 4) : lp A ∞ →L[ℝ] lp A ∞ :=
  lift (X := A) (Y := A) (fun j => (D.F j).U i) D.hK (fun j => D.hU j i)

def s (i : Fin 4) : lp A ∞ := ⟨fun j => (D.F j).s i,bounded (fun j => D.hs j i)⟩

def P : lp A ∞ →L[ℝ] lp A ∞ := ContinuousLinearMap.id ℝ _ - D.E

theorem W_apply (i : Fin 4) (x : lp A ∞) (j : ι) : D.W i x j = (D.F j).w i • x j := rfl
theorem E_apply (x : lp A ∞) (j : ι) : D.E x j = (D.F j).E (x j) := rfl
theorem T_apply (i : Fin 4) (x : lp A ∞) (j : ι) : D.T i x j = (D.F j).T i (x j) := rfl
theorem U_apply (i : Fin 4) (x : lp A ∞) (j : ι) : D.U i x j = (D.F j).U i (x j) := rfl
theorem s_apply (i : Fin 4) (j : ι) : D.s i j = (D.F j).s i := rfl
theorem P_apply (x : lp A ∞) (j : ι) : D.P x j = (D.F j).P (x j) := rfl

variable [∀ j, NormOneClass (A j)]

private def ev (j : ι) : lp A ∞ →* A j where
  toFun x := x j
  map_one' := rfl
  map_mul' _ _ := rfl

omit [∀ j, StarRing (A j)] in
theorem regular_ev {x : lp A ∞} (h : Regular x) (j : ι) : Regular (x j) :=
  ⟨h.1.map (ev j), h.2.map (ev j)⟩

omit [∀ j, StarRing (A j)] in
theorem resolv_ev {x : lp A ∞} (h : Regular x) (j : ι) :
    resolv x j = resolv (x j) := by
  apply (regular_ev h j).1.mul_left_cancel
  refine Eq.trans ?_ (Ring.mul_inverse_cancel _ (regular_ev h j).1).symm
  exact congrArg (fun z : lp A ∞ => z j) (Ring.mul_inverse_cancel _ h.1)

omit [∀ j, StarRing (A j)] in
theorem rotate_ev {x : lp A ∞} (h : Regular x) (y : lp A ∞) (j : ι) :
    rotate x y j = rotate (x j) (y j) := by
  change (resolv x j + resolv x j - 1) * y j *
    (resolv (-x) j + resolv (-x) j - 1) = _
  rw [resolv_ev h, resolv_ev h.neg]
  rfl

omit [∀ j, StarRing (A j)] in
theorem twirl_ev {x : lp A ∞} (h : Regular x) (y : lp A ∞) (j : ι) :
    twirl x y j = twirl (x j) (y j) := by
  change resolv x j * y j * resolv (-x) j = _
  rw [resolv_ev h, resolv_ev h.neg]
  rfl

def Good (x : lp A ∞) : Prop := ∀ i, Regular (D.T i x)

theorem good_ev {x : lp A ∞} (h : D.Good x) (j : ι) : (D.F j).Good (x j) :=
  fun i => regular_ev (h i) j

@[simp] theorem good_zero : D.Good 0 := by intro i; simp

theorem good_nhds [∀ j, CompleteSpace (A j)] : ∀ᶠ x in 𝓝 (0:lp A ∞), D.Good x := by
  refine eventually_all.mpr fun i => ?_
  have ht : Tendsto (D.T i) (𝓝 0) (𝓝 0) := by simpa using (D.T i).continuous.tendsto 0
  exact ht.eventually regular_nhds

end Varying
end SynchronousBinary.Tsirelson.Response.Flow
