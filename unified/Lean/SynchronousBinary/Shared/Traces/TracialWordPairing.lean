import SynchronousBinary.Shared.Traces.TracialWordDefinitions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic

/-! The genuine pre-Hilbert space associated with a positive word state. -/
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

theorem pairing_add_left (f : List ι → ℂ) (p q r : WordPolynomial ι) :
    pairing f (p+q) r=pairing f p r+pairing f q r := by
  unfold pairing
  apply Finsupp.sum_add_index'
  · intro u
    simp
  · intro u a b
    simp [star_add,add_mul,Finsupp.sum_add]

theorem pairing_smul_left (f : List ι → ℂ) (p q : WordPolynomial ι) (c : ℂ) :
    pairing f (c • p) q=star c*pairing f p q := by
  unfold pairing
  rw [Finsupp.sum_smul_index (by intro u; simp)]
  simp [Finsupp.sum,star_mul,Finset.mul_sum,mul_left_comm,mul_comm]

theorem pairing_star_symm (f : List ι → ℂ) (hf : IsTracialWordState f)
    (p q : WordPolynomial ι) : star (pairing f q p)=pairing f p q := by
  simp only [pairing,Finsupp.sum,star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [← hf.reverse]
  simp only [List.reverse_append,List.reverse_reverse]
  ring

/-- A type synonym carries the seminorm induced by the state, rather than a
coefficient norm on formal polynomials. No zero-norm definiteness is assumed. -/
def PreHilbert (f : List ι → ℂ) (_hf : IsTracialWordState f) := WordPolynomial ι

instance (f : List ι → ℂ) (hf : IsTracialWordState f) : AddCommGroup (PreHilbert f hf) :=
  inferInstanceAs (AddCommGroup (WordPolynomial ι))
instance (f : List ι → ℂ) (hf : IsTracialWordState f) : Module ℂ (PreHilbert f hf) :=
  inferInstanceAs (Module ℂ (WordPolynomial ι))

def toPreHilbert (f : List ι → ℂ) (hf : IsTracialWordState f) :
    WordPolynomial ι ≃ₗ[ℂ] PreHilbert f hf := LinearEquiv.refl ℂ _

abbrev innerCore (f : List ι → ℂ) (hf : IsTracialWordState f) :
    PreInnerProductSpace.Core ℂ (PreHilbert f hf) where
  inner p q := pairing f p q
  conj_inner_symm p q := pairing_star_symm f hf p q
  re_inner_nonneg p := hf.positive p
  add_left p q r := pairing_add_left f p q r
  smul_left p q c := pairing_smul_left f p q c

instance (f : List ι → ℂ) (hf : IsTracialWordState f) : SeminormedAddCommGroup (PreHilbert f hf) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := innerCore f hf)
instance (f : List ι → ℂ) (hf : IsTracialWordState f) : InnerProductSpace ℂ (PreHilbert f hf) :=
  InnerProductSpace.ofCore (innerCore f hf)

abbrev Hilbert (f : List ι → ℂ) (hf : IsTracialWordState f) :=
  UniformSpace.Completion (PreHilbert f hf)

end SynchronousBinary.TracialWords
