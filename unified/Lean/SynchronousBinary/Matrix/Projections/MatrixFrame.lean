import SynchronousBinary.Shared.Projections.ProjectionCornerDefinitions
import Mathlib.Tactic.NoncommRing

/-! Explicit reconstruction and multiplication of coordinates in a complete
family of partial-isometry columns. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
variable {A I : Type*} [Ring A] [StarRing A] [Fintype I] [DecidableEq I]

lemma reconstruct (W : I → A) (hsum : (∑ i, W i*star (W i))=1) (a : A) :
    (∑ i, ∑ j, W i*(star (W i)*a*W j)*star (W j))=a := by
  calc
    _=(∑ i, W i*star (W i))*a*(∑ j, W j*star (W j)) := by
      symm
      rw [Finset.sum_mul,Finset.sum_mul]
      simp only [Finset.mul_sum,mul_assoc]
    _=a := by rw [hsum,one_mul,mul_one]

lemma coordinate_mul (W : I → A) (hsum : (∑ i, W i*star (W i))=1)
    (a b : A) (i j : I) :
    star (W i)*(a*b)*W j=∑ k, (star (W i)*a*W k)*(star (W k)*b*W j) := by
  calc
    _=star (W i)*a*(∑ k, W k*star (W k))*b*W j := by simp only [hsum,mul_one,mul_assoc]
    _=_ := by simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]

lemma extract (L : A) (W : I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (c : I → I → A) (hleft : ∀ i j, L*c i j=c i j) (hright : ∀ i j, c i j*L=c i j)
    (i j : I) :
    star (W i)*(∑ k, ∑ l, W k*c k l*star (W l))*W j=c i j := by
  classical
  calc
    _=∑ k, ∑ l, (star (W i)*W k)*c k l*(star (W l)*W j) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    _=c i j := by simp [hgram,hleft,hright]

lemma trace_coordinates (τ : A →+ ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (W : I → A) (hsum : (∑ i, W i*star (W i))=1) (a : A) :
    τ a=∑ i, τ (star (W i)*a*W i) := by
  calc
    τ a=τ (a*(∑ i, W i*star (W i))) := by rw [hsum,mul_one]
    _=∑ i, τ (a*(W i*star (W i))) := by rw [Finset.mul_sum,map_sum]
    _=_ := Finset.sum_congr rfl (fun i _ => by rw [←mul_assoc,htr,mul_assoc])

end SynchronousBinary.MatrixFrame
