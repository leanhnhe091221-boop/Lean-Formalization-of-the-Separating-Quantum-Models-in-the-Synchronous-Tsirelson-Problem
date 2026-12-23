import SynchronousBinary.Eight.Words.BinaryWordScalarData
import Mathlib.GroupTheory.Perm.Fin

/-! Ordinary cyclic binary words use the actual rotation of Fin k; its full
orbit hypotheses are proved, not passed as extra assumptions. -/
noncomputable section
namespace SynchronousBinary.BinaryWord

theorem rotate_orbit_injective (k : ℕ) (hk : 2≤k) (i : Fin k) :
    Function.Injective (fun n : Fin k => (finRotate k^(n:ℕ)) i) := by
  have hc : Equiv.Perm.IsCycleOn (finRotate k) (Finset.univ : Finset (Fin k)) := by
    have h := (isCycle_finRotate_of_le hk).isCycleOn
    rw [←Equiv.Perm.coe_support_eq_set_support,support_finRotate_of_le hk] at h
    exact h
  intro n m he
  apply Fin.ext
  have hmod := (hc.pow_apply_eq_pow_apply (Finset.mem_univ i)).mp he
  simpa only [Nat.ModEq,Finset.card_univ,Fintype.card_fin,
    Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt m.isLt] using hmod

theorem mixed_word_length (k : ℕ) (e : Fin k → Bool)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) : 2≤k := by
  obtain ⟨i,hi⟩ := hzero
  obtain ⟨j,hj⟩ := hone
  have hne : i≠j := by intro h; subst j; simp_all
  have hc := Fintype.one_lt_card_iff.mpr ⟨i,j,hne⟩
  simp only [Fintype.card_fin] at hc
  omega

theorem primitive_cyclic_scalar_data (k : ℕ) (e : Fin k → Bool)
    (hp : Primitive k (finRotate k) e)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) :
    ∃ (r : ℝ) (x : Fin k → ℝ) (i₀ : Fin k),
      r=((2^k-1:ℕ):ℝ)/(numeral (orbitWord k (finRotate k) e i₀):ℝ) ∧
      (∀ i, x i=(numeral (orbitWord k (finRotate k) e i):ℝ)/
        (numeral (orbitWord k (finRotate k) e i₀):ℝ)) ∧
      1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if e i then 1 else 0)) ∧ x i₀=1 ∧
      Function.Injective (fun n : Fin k => (finRotate k^(n:ℕ)) i₀) := by
  have hcycle (i : Fin k) := rotate_orbit_injective k (mixed_word_length k e hzero hone) i
  obtain ⟨r,x,i₀,hrdef,hxdef,hr,hr2,hx,hx1,hi,hrec,h₀⟩ := primitive_scalar_data (finRotate k) e
    (fun i => by rw [Fintype.card_fin]; exact hcycle i)
    (by rw [Fintype.card_fin]; exact hp) hzero hone
  refine ⟨r,x,i₀,?_,?_,hr,hr2,hx,hx1,hi,hrec,h₀,hcycle i₀⟩
  · simpa only [Fintype.card_fin] using hrdef
  · simpa only [Fintype.card_fin] using hxdef

end SynchronousBinary.BinaryWord
