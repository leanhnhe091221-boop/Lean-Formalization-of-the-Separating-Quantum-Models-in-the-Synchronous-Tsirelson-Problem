import SynchronousBinary.Tsirelson.SplitAssemblyAlign
import SynchronousBinary.Tsirelson.SplitStability

/-! For the general splitting lemma one may work with any three
pairwise distinct lines. We fix the first as a coordinate axis, express
every other row in the first two, and use the third to control the
anticommutator. These formulae work without a choice of angles. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter
open Weighted (MQ utrace)
set_option maxHeartbeats 1200000

variable {ι : Type} {x y : ι → ℝ}

structure Axes (x y : ι → ℝ) where
  i : ι
  j : ι
  l : ι
  a : ι → ℝ
  b : ι → ℝ
  c : ℝ
  e : ℝ
  first : x i ^ 2 + y i ^ 2 = 1
  axis : c^2 + e^2 = 1
  transverse : e ≠ 0
  mixed : a l * b l ≠ 0
  circle : a l ^ 2 + b l ^ 2 + 2 * a l * b l * c = 1
  basisX : ∀ k, x k = a k * x i + b k * x j
  basisY : ∀ k, y k = a k * y i + b k * y j
  dot : c = x i * x j + y i * y j
  det : e = x i * y j - y i * x j

theorem axes_exist (hl : ThreeLines x y) (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1) :
    Nonempty (Axes x y) := by
  obtain ⟨i,j,l,hij,hjl,hli⟩ := hl
  let c := x i * x j + y i * y j
  let e := x i * y j - y i * x j
  let a := fun k => (x k * y j - y k * x j) / e
  let b := fun k => (x i * y k - y i * x k) / e
  have he : e ≠ 0 := hij
  have hx (k) : x k = a k * x i + b k * x j := by
    unfold a b
    field_simp
    unfold e
    ring
  have hy (k) : y k = a k * y i + b k * y j := by
    unfold a b
    field_simp
    unfold e
    ring
  refine ⟨⟨i,j,l,a,b,c,e,hn i,?_,he,?_,?_,hx,hy,rfl,rfl⟩⟩
  · unfold c e
    linear_combination (x j ^ 2 + y j ^ 2) * hn i + hn j
  · exact mul_ne_zero (div_ne_zero (by intro hz; apply hjl; linarith) he)
      (div_ne_zero (by intro hz; apply hli; linarith) he)
  · have hh := hn l
    rw [hx l,hy l] at hh
    unfold c
    linear_combination hh - (a l)^2 * hn i - (b l)^2 * hn j

section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    {U V : A}

omit [StarRing A] [StarModule ℝ A] in
theorem direction_square (hu : U*U = 1) (hv : V*V = 1) (p q : ℝ) :
    (p • U + q • V)*(p • U + q • V) =
      (p^2+q^2) • (1:A) + (p*q) • (U*V+V*U) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hu,hv]
  module

theorem Axes.restore (f : Axes x y)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hu2 : U*U = 1) (hv2 : V*V = 1) (hanti : U*V = -(V*U)) :
    ∃ W Z : A, IsSelfAdjoint W ∧ IsSelfAdjoint Z ∧ W*W = 1 ∧ Z*Z = 1 ∧ W*Z = -(Z*W) ∧
      ∀ k, x k • W + y k • Z = f.a k • U + f.b k • (f.c • U + f.e • V) := by
  have sq (a b : ℝ) (hn : a^2+b^2=1) :
      (a • U + b • V)*(a • U + b • V) = 1 := by
    rw [direction_square hu2 hv2,hn,one_smul,hanti,neg_add_cancel,smul_zero,add_zero]
  have sa (a b : ℝ) : IsSelfAdjoint (a • U + b • V) := by
    change star _ = _
    simp [star_smul,hu.star_eq,hv.star_eq]
  let W := x f.i • U + (-y f.i) • V
  let Z := y f.i • U + x f.i • V
  refine ⟨W,Z,sa _ _,sa _ _,sq _ _ (by rw [neg_sq,f.first]),sq _ _ (by rw [add_comm,f.first]),?_,?_⟩
  · simp only [W,Z,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hu2,hv2,hanti]
    module
  intro k
  have h₁ : x k * x f.i + y k * y f.i = f.a k + f.b k * f.c := by
    rw [f.basisX k,f.basisY k,f.dot]
    linear_combination f.a k * f.first
  have h₂ : -x k * y f.i + y k * x f.i = f.b k * f.e := by
    rw [f.basisX k,f.basisY k,f.det]
    ring
  calc
    _ = (x k * x f.i + y k * y f.i) • U + (-x k * y f.i + y k * x f.i) • V := by
      unfold W Z
      module
    _ = _ := by rw [h₁,h₂]; module

end

end SynchronousBinary.Tsirelson.Split
