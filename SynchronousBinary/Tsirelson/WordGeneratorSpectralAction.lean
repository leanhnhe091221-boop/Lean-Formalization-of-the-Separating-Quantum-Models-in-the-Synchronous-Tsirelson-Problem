import SynchronousBinary.Tsirelson.WordGeneratorSpectral
import SynchronousBinary.Tsirelson.WordGeneratorBaseScale

/-! Arithmetic on the graph of an automorphism of a real subfield.
Both coordinates are viewed as real numbers. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {L : Subfield ℝ} (σ : L ≃ₐ[ℚ] L)
def Carries (x y : ℝ) : Prop := ∃ a : L, (a : ℝ) = x ∧ (σ a : ℝ) = y

variable {ι : Type*}
def CarriesMat (X Y : Matrix ι ι ℝ) : Prop := ∀ i j, Carries σ (X i j) (Y i j)

namespace Carries

lemma zero : Carries σ 0 0 := ⟨0,rfl,by simp⟩
lemma one : Carries σ 1 1 := ⟨1,rfl,by simp⟩
lemma nat (n : ℕ) : Carries σ (n:ℝ) (n:ℝ) := ⟨n,by simp,by simp⟩
lemma two : Carries σ 2 2 := by simpa using nat σ 2
lemma rat (t : ℚ) : Carries σ (t:ℝ) (t:ℝ) := ⟨t,by simp,by simp⟩

variable {σ} {x y z w : ℝ}

lemma fixed (h : ∃ a : L, (a : ℝ) = x ∧ σ a = a) : Carries σ x x := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨a,rfl,by rw [ha]⟩

lemma neg (h : Carries σ x y) : Carries σ (-x) (-y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨-a,rfl,by rw [map_neg]; rfl⟩
lemma inv (h : Carries σ x y) : Carries σ x⁻¹ y⁻¹ := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a⁻¹,rfl,by rw [map_inv₀]; rfl⟩
lemma add (h : Carries σ x y) (g : Carries σ z w) : Carries σ (x+z) (y+w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a+b,rfl,by rw [map_add]; rfl⟩
lemma sub (h : Carries σ x y) (g : Carries σ z w) : Carries σ (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg
lemma mul (h : Carries σ x y) (g : Carries σ z w) : Carries σ (x*z) (y*w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a*b,rfl,by rw [map_mul]; rfl⟩
lemma div (h : Carries σ x y) (g : Carries σ z w) : Carries σ (x/z) (y/w) := by
  simpa only [div_eq_mul_inv] using h.mul g.inv
lemma sq (h : Carries σ x y) : Carries σ (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

lemma ite (p : Prop) [Decidable p] (h : Carries σ x y) (g : Carries σ z w) :
    Carries σ (if p then x else z) (if p then y else w) := by
  split <;> assumption

lemma sum {f g : ι → ℝ} (s : Finset ι) (h : ∀ i, Carries σ (f i) (g i)) :
    Carries σ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero σ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih
end Carries

namespace CarriesMat
variable {X Y Z W : Matrix ι ι ℝ}

lemma zero : CarriesMat σ (0 : Matrix ι ι ℝ) 0 := fun _ _ => Carries.zero σ

lemma one [DecidableEq ι] : CarriesMat σ (1 : Matrix ι ι ℝ) 1 := by
  intro i j
  rw [Matrix.one_apply]
  exact Carries.ite _ (Carries.one σ) (Carries.zero σ)

lemma unit [DecidableEq ι] (i j : ι) : CarriesMat σ (single i j 1) (single i j 1) := by
  intro k l
  rw [Matrix.single_apply]
  exact Carries.ite _ (Carries.one σ) (Carries.zero σ)

variable {σ}

lemma diagonal [DecidableEq ι] {x y : ι → ℝ} (h : ∀ i, Carries σ (x i) (y i)) :
    CarriesMat σ (Matrix.diagonal x) (Matrix.diagonal y) := by
  intro i j
  rw [diagonal_apply,diagonal_apply]
  exact Carries.ite _ (h i) (Carries.zero σ)

lemma add (h : CarriesMat σ X Y) (g : CarriesMat σ Z W) :
    CarriesMat σ (X + Z) (Y + W) := fun i j => (h i j).add (g i j)
lemma sub (h : CarriesMat σ X Y) (g : CarriesMat σ Z W) :
    CarriesMat σ (X - Z) (Y - W) := fun i j => (h i j).sub (g i j)
lemma smul {x y : ℝ} (h : Carries σ x y) (g : CarriesMat σ X Y) :
    CarriesMat σ (x • X) (y • Y) := fun i j => h.mul (g i j)

variable [Fintype ι]
lemma mul (h : CarriesMat σ X Y) (g : CarriesMat σ Z W) :
    CarriesMat σ (X * Z) (Y * W) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Carries.sum _ fun k => (h i k).mul (g k j)

lemma trace (h : CarriesMat σ X Y) : Carries σ X.trace Y.trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact Carries.sum _ fun k => h k k

lemma bracket [DecidableEq ι] (h : CarriesMat σ X Y) (g : CarriesMat σ Z W) :
    CarriesMat σ (Response.bracket X Z) (Response.bracket Y W) :=
  (h.mul g).sub (g.mul h)
end CarriesMat
end SynchronousBinary.Tsirelson.Word.Rotation
