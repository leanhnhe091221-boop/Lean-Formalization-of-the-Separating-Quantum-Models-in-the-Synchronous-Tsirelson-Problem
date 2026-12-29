import SynchronousBinary.Tsirelson.ArithmeticMeromorphic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Roots

/-! Monic factors of a split polynomial and the germs of their coefficients.
Labels are retained even when the root list has repetitions. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {ι : Type*}

def rootBlock (s : Finset ι) (z : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (z i))

theorem rootBlock.monic (s : Finset ι) (z : ι → ℂ) :
    (rootBlock s z).Monic := monic_prod_X_sub_C _ _

theorem rootBlock.degree (s : Finset ι) (z : ι → ℂ) :
    (rootBlock s z).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootBlock]
  | @insert i s hi ih =>
    simp only [rootBlock,Finset.prod_insert hi,Finset.card_insert_of_notMem hi] at ih ⊢
    rw [(monic_X_sub_C _).natDegree_mul (monic_prod_X_sub_C _ _),natDegree_X_sub_C,ih,add_comm]

theorem rootBlock.insert [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∉ s) (z : ι → ℂ) :
    rootBlock (Insert.insert i s) z = (X - C (z i)) * rootBlock s z :=
  Finset.prod_insert hi

/-- Each monic factorization corresponds to a partition of the root labels.
The product identity still holds for every new assignment of root values. -/
theorem rootBlock.split (s : Finset ι) (z : ι → ℂ) (f g : ℂ[X])
    (hf : f.Monic) (hg : g.Monic) (he : f * g = rootBlock s z) :
    ∃ a b : Finset ι, a ⊆ s ∧ b ⊆ s ∧ f = rootBlock a z ∧ g = rootBlock b z ∧
      ∀ x : ι → ℂ, rootBlock a x * rootBlock b x = rootBlock s x := by
  classical
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    have h : f*g = 1 := by simpa [rootBlock] using he
    exact ⟨∅,∅,Finset.Subset.refl _,Finset.Subset.refl _,by
      simpa [rootBlock] using hf.eq_one_of_isUnit (.of_mul_eq_one _ h),by
      simpa [rootBlock] using hg.eq_one_of_isUnit (.of_mul_eq_one _ ((mul_comm _ _).trans h)),
      by simp [rootBlock]⟩
  | @insert i s hi ih =>
    rw [rootBlock.insert s i hi] at he
    have hw := (prime_X_sub_C (z i)).dvd_or_dvd (show X - C (z i) ∣ f*g from ⟨_,he⟩)
    rcases hw with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · rw [mul_assoc] at he
      have hm := monic_X_sub_C (z i)
      obtain ⟨a,b,ha,hb,hf',hg',h⟩ := ih p g (hm.of_mul_monic_left hf) hg
        (mul_left_cancel₀ hm.ne_zero he)
      have hia : i ∉ a := fun h => hi (ha h)
      refine ⟨Insert.insert i a,b,Finset.insert_subset_insert i ha,
        hb.trans (Finset.subset_insert _ _),?_,hg',?_⟩
      · rw [rootBlock.insert _ _ hia,hf']
      intro x
      rw [rootBlock.insert _ _ hia,rootBlock.insert s i hi,mul_assoc,h]
    · have hm := monic_X_sub_C (z i)
      rw [mul_left_comm] at he
      obtain ⟨a,b,ha,hb,hf',hg',h⟩ := ih f p hf (hm.of_mul_monic_left hg)
        (mul_left_cancel₀ hm.ne_zero he)
      have hib : i ∉ b := fun h => hi (hb h)
      refine ⟨a,Insert.insert i b,ha.trans (Finset.subset_insert _ _),
        Finset.insert_subset_insert i hb,hf',?_,?_⟩
      · rw [rootBlock.insert _ _ hib,hg']
      intro x
      rw [rootBlock.insert _ _ hib,rootBlock.insert s i hi,mul_left_comm,h]

private theorem rootBlock.germ (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicAt (f i) 0) (j : ℕ) :
    MeromorphicAt (fun z => (rootBlock s (fun i => f i z)).coeff j) 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [rootBlock,Finset.prod_empty]
    exact MeromorphicAt.const _ _
  | @insert i s hi ih =>
    simp only [rootBlock.insert s i hi,sub_mul,coeff_sub,coeff_C_mul]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero]
      exact (MeromorphicAt.const _ _).sub ((hf i).mul (ih 0))
    | succ j =>
      simp only [coeff_X_mul]
      exact (ih j).sub ((hf i).mul (ih (j+1)))

theorem rootBlock.meromorphic [Fintype ι] (s : Finset ι) (z : ℕ → ι → ℂ)
    (hz : ∀ i, MeromorphicInfinity (fun n => z n i)) (j : ℕ) :
    MeromorphicInfinity (fun n => (rootBlock s (z n)).coeff j) := by
  choose f hf he using hz
  refine ⟨_,rootBlock.germ s f hf j,?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  rw [show z n = fun i => f i (n : ℂ)⁻¹ from _root_.funext hn]

end SynchronousBinary.Tsirelson.Word
