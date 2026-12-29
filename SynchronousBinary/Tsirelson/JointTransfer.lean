import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.StarAlgHom

import SynchronousBinary.Tsirelson.FactorImplications
/-! Joint tracial laws of countably many elements. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Joint

variable {A B : Type*} [CStarAlgebra A] [Ring B] [Algebra ℂ B]
    {G : Subgroup (unitary A)} (f : G → B)

open Filter MatrixAnalysis Weighted
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def graph : Submodule ℂ (A × B) :=
  Submodule.span ℂ (Set.range fun u : G => (u.val.val, f u))

theorem graph_unitary (u : G) : (u.val.val, f u) ∈ graph f :=
  Submodule.subset_span ⟨u, rfl⟩

theorem graph_mul (hm : ∀ u v, f (u*v) = f u * f v)
    {p q : A × B} (hp : p ∈ graph f) (hq : q ∈ graph f) : p * q ∈ graph f := by
  unfold graph at hp hq
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x * y ∈ graph f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    change ((u*v).val.val, f u * f v) ∈ graph f
    rw [← hm]
    exact graph_unitary _ _
  · intro y _; rw [zero_mul]; exact (graph f).zero_mem
  · intro x _; rw [mul_zero]; exact (graph f).zero_mem
  · intro x y z _ _ _ h k; rw [add_mul]; exact (graph f).add_mem h k
  · intro x y z _ _ _ h k; rw [mul_add]; exact (graph f).add_mem h k
  · intro c x y _ _ h; rw [smul_mul_assoc]; exact (graph f).smul_mem _ h
  · intro c x y _ _ h; rw [mul_smul_comm]; exact (graph f).smul_mem _ h

theorem graph_star [StarRing B] [StarModule ℂ B] (hs : ∀ u, f (u⁻¹) = star (f u))
    {p : A × B} (hp : p ∈ graph f) : star p ∈ graph f := by
  unfold graph at hp
  refine Submodule.span_induction (p := fun x _ => star x ∈ graph f) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, rfl⟩
    change ((u⁻¹).val.val, star (f u)) ∈ graph f
    rw [← hs]
    exact graph_unitary _ _
  · rw [star_zero]; exact (graph f).zero_mem
  · intro x y _ _ h k; rw [star_add]; exact (graph f).add_mem h k
  · intro c x _ h; rw [star_smul]; exact (graph f).smul_mem _ h

variable (τ : A →ₗ[ℂ] ℂ) (θ : B →ₗ[ℂ] ℂ)

theorem graph_trace (ht : ∀ u : G, θ (f u) = τ u.val.val)
    {p : A × B} (hp : p ∈ graph f) : θ p.2 = τ p.1 := by
  unfold graph at hp
  refine Submodule.span_induction (p := fun x _ => θ x.2 = τ x.1) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, rfl⟩; exact ht u
  · simp
  · intro x y _ _ h k; simp [h,k]
  · intro c x _ h; simp [h]


theorem span_contains {ι : Type*} [Countable ι] (X : ι → A) :
    ∃ G : Subgroup (unitary A), Countable G ∧
      (∃ z : G, (∀ u, z*u=u*z) ∧ (G.subtype z).val = Complex.I • (1 : A)) ∧
      ∀ {D : Type} [Ring D] [Algebra ℂ D] (g : G → D) (i : ι),
        ∃ y, (X i, y) ∈ graph g := by
  choose u c hx _ using fun i => CStarAlgebra.exists_sum_four_unitary (X i)
  let j : unitary A := ⟨Complex.I • (1 : A), by
    constructor <;> simp [star_smul,smul_smul]⟩
  let ρ : FreeGroup (Option (ι × Fin 4)) →* unitary A :=
    FreeGroup.lift fun x => x.elim j (fun l => u l.1 l.2)
  let H := ρ.range
  have hj : j ∈ H := ⟨FreeGroup.of none,FreeGroup.lift_apply_of⟩
  have hm (i : ι) (l : Fin 4) : u i l ∈ H :=
    ⟨FreeGroup.of (some (i,l)),FreeGroup.lift_apply_of⟩
  refine ⟨H,(Set.countable_range ρ).to_subtype,⟨⟨j,hj⟩,?_,rfl⟩,?_⟩
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    change (Complex.I • (1 : A)) * w.val.val = w.val.val * (Complex.I • (1 : A))
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  intro D _ _ g i
  let v (l : Fin 4) : H := ⟨u i l,hm i l⟩
  refine ⟨∑ l, c i l • g (v l),?_⟩
  have h : (∑ l, c i l • ((v l).val.val, g (v l))) ∈ graph g :=
    (graph g).sum_mem fun l _ => (graph g).smul_mem _ (graph_unitary g _)
  rw [hx i]
  simp only [Fin.sum_univ_four] at h ⊢
  exact h

theorem graph_words {ι : Type*} (hm : ∀ u v, f (u*v) = f u * f v)
    (h1 : f 1 = 1) (X : ι → A) (Y : ι → B) (h : ∀ i, (X i, Y i) ∈ graph f)
    (w : List ι) : ((w.map X).prod, (w.map Y).prod) ∈ graph f := by
  induction w with
  | nil =>
    have h' := graph_unitary f 1
    rw [h1] at h'
    exact h'
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    exact graph_mul f hm (h i) ih

variable [PartialOrder A] [StarOrderedRing A]

theorem all_words {ι : Type*} [Countable ι] (α : A →ₚ[ℂ] ℂ) (hα : α 1 = 1)
    (ha : TripleTest α) (X : ι → A) (hx : ∀ i, IsSelfAdjoint (X i)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : ι → MQ d),
      (∀ i, IsSelfAdjoint (Y i)) ∧
      ∀ w : List ι, utrace d hd (w.map Y).prod = α (w.map X).prod := by
  obtain ⟨H,hH,⟨z,hz,hj⟩,hspan⟩ := span_contains X
  obtain ⟨d,hd,W,hw⟩ :=
    triple_unitary_representation H.subtype z hz hj α.toLinearMap hα (map_star α) ha
  let g (u : H) : MQ d := (W u).val
  have hm (u v : H) : g (u*v) = g u * g v := congrArg Subtype.val (W.map_mul u v)
  have hs (u : H) : g u⁻¹ = star (g u) := congrArg Subtype.val (map_inv W u)
  have h1 : g 1 = 1 := congrArg Subtype.val W.map_one
  choose V hV using hspan g
  let Y (i : ι) : MQ d := ((2:ℂ)⁻¹) • (V i + star (V i))
  have hy (i : ι) : (X i,Y i) ∈ graph g := by
    have h := (graph g).smul_mem ((2:ℂ)⁻¹)
      ((graph g).add_mem (hV i) (graph_star g hs (hV i)))
    change (((2:ℂ)⁻¹) • (X i + star (X i)),Y i) ∈ graph g at h
    rwa [(hx i).star_eq,←two_smul ℂ,inv_smul_smul₀ (by norm_num)] at h
  refine ⟨d,hd,Y,?_,fun w => graph_trace g α.toLinearMap (utrace d hd) hw
    (graph_words g hm h1 X Y hy w)⟩
  intro i
  simp [IsSelfAdjoint,Y,star_smul,add_comm]

theorem objective_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (σ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hσ : σ 1 = 1) (ha : TripleTest σ) {n : ℕ} (w : Objective n) :
    ObjectiveTransfer M σ w := by
  intro X hx
  obtain ⟨d,hd,Y,hy,hw⟩ := all_words σ hσ ha X hx
  refine ⟨d,hd,Y,hy,?_,?_⟩
  · intro i k
    simpa using congrArg Complex.re (hw (List.replicate k i))
  · have he (i j : Fin n) : (utrace d hd (Y i * Y j)).re = (σ (X i * X j)).re := by
      simpa using congrArg Complex.re (hw [i,j])
    unfold value
    simp only [he,PositiveLinearMap.coe_toLinearMap,le_refl]

end SynchronousBinary.Tsirelson.Joint
