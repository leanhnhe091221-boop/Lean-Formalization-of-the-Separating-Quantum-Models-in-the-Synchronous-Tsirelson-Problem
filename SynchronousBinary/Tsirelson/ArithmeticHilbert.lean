import SynchronousBinary.Tsirelson.ArithmeticBase
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! An elementary one-variable specialization theorem for lines with
meromorphic branches at infinity. This suffices in place of one-variable
Hilbert irreducibility when the direction avoids branching at infinity.
No irreducibility hypothesis at a second point is needed. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {ι : Type*} [Fintype ι]

/-- Every integral factor seen at a good sample comes from a choice of
root labels whose coefficients are rational polynomials in the parameter. -/
theorem avoid_irrational_factors (z : ℕ → ι → ℂ)
    (hz : ∀ i, MeromorphicInfinity (fun n => z n i)) (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧
      ∀ (s : Finset ι) (f : ℤ[X]), f.map (Int.castRingHom ℂ) = rootBlock s (z n) →
        ∃ p : ℚ[X], p.Monic ∧ p.natDegree = s.card ∧
          FactorAtBase (fun k => rootBlock s (z k)) p := by
  classical
  let F (s : Finset ι) (j n : ℕ) := (rootBlock s (z n)).coeff j
  let I := {t : Finset ι × Fin (Fintype.card ι + 1) // LaurentObstruction (F t.1 t.2)}
  have h := avoid_laurent (fun t : I => F t.val.1 t.val.2) (fun t => t.property) r m hm
  apply h.mono
  rintro n ⟨hn,hg⟩
  refine ⟨hn,?_⟩
  intro s f he
  apply factor_at_base (fun k => rootBlock.monic s (z k)) (fun k => rootBlock.degree s (z k))
  intro j
  by_cases hj : j < Fintype.card ι + 1
  · rcases (rootBlock.meromorphic s z hz j).dichotomy with h | h
    · exact h
    exfalso
    apply hg ⟨(s,⟨j,hj⟩),h⟩
    exact ⟨f.coeff j, by change (rootBlock s (z n)).coeff j = _; rw [← he,coeff_map]; rfl⟩
  refine ⟨0,?_⟩
  filter_upwards with k
  have hd : (rootBlock s (z k)).natDegree < j := by
    rw [rootBlock.degree]
    exact (Finset.card_le_univ s).trans_lt (by omega)
  rw [coeff_eq_zero_of_natDegree_lt hd,eval_zero,Rat.cast_zero]

/-- Monic integral family, varying polynomially over ℚ with the line parameter. -/
def PolynomialFamily (P : ℕ → ℤ[X]) : Prop :=
  ∀ j, ∃ p : ℚ[X], ∀ n : ℕ, ((P n).coeff j : ℚ) = p.eval (n : ℚ)

theorem PolynomialFamily.base {P : ℕ → ℤ[X]} (hP : PolynomialFamily P) :
    FactorAtBase (fun n => (P n).map (Int.castRingHom ℂ)) ((P 0).map (algebraMap ℤ ℚ)) := by
  intro j
  obtain ⟨p,hp⟩ := hP j
  refine ⟨p,?_,?_⟩
  · rw [coeff_map]
    simpa using (hp 0).symm
  filter_upwards with n
  rw [coeff_map,← hp]
  simp

/-- A specialization avoiding any pair of nonconstant monic factors
carried by the meromorphic branches. -/
theorem irreducible_of_exclusion [Nonempty ι] (P : ℕ → ℤ[X]) (hP : PolynomialFamily P)
    (hmon : ∀ n, (P n).Monic)
    (z : ℕ → ι → ℂ) (hz : ∀ i, MeromorphicInfinity (fun n => z n i))
    (hsplit : ∀ᶠ n in atTop, (P n).map (Int.castRingHom ℂ) = rootBlock Finset.univ (z n))
    (hex : ∀ (s t : Finset ι) (F G : ℚ[X]), F.Monic → G.Monic →
      F.natDegree = s.card → G.natDegree = t.card →
      FactorAtBase (fun n => rootBlock s (z n)) F →
      FactorAtBase (fun n => rootBlock t (z n)) G →
      F * G = (P 0).map (algebraMap ℤ ℚ) → F.natDegree = 0 ∨ G.natDegree = 0)
    (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧
      Irreducible ((P n).map (algebraMap ℤ ℚ)) ∧
      ((P n).map (algebraMap ℤ ℚ)).natDegree = Fintype.card ι := by
  apply ((avoid_irrational_factors z hz r m hm).and_eventually hsplit).mono
  rintro n ⟨⟨hn,hg⟩,hs⟩
  have hd : (P n).natDegree = Fintype.card ι := by
    rw [← (hmon n).natDegree_map (Int.castRingHom ℂ),hs,rootBlock.degree,Finset.card_univ]
  refine ⟨hn,?_,((hmon n).natDegree_map (algebraMap ℤ ℚ)).trans hd⟩
  apply ((hmon n).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  rw [(hmon n).irreducible_iff_natDegree]
  refine ⟨fun he => ?_,?_⟩
  · rw [he,natDegree_one] at hd
    exact Fintype.card_pos.ne hd
  intro f g hf hg' he
  have hfg : f.map (Int.castRingHom ℂ) * g.map (Int.castRingHom ℂ) =
      rootBlock Finset.univ (z n) := by rw [← Polynomial.map_mul, he, hs]
  obtain ⟨a,b,_,_,ha,hb,hab⟩ := rootBlock.split _ (z n) _ _
    (hf.map _) (hg'.map _) hfg
  obtain ⟨F,hF,hFd,hFa⟩ := hg a f ha
  obtain ⟨G,hG,hGd,hGb⟩ := hg b g hb
  have hmul : F * G = (P 0).map (algebraMap ℤ ℚ) := by
    apply (hFa.mul hGb).unique hP.base
    filter_upwards [hsplit] with k hk
    exact (hab (z k)).trans hk.symm
  have hf' : f.natDegree = F.natDegree := by
    rw [← hf.natDegree_map (Int.castRingHom ℂ),ha,rootBlock.degree,hFd]
  have hg'' : g.natDegree = G.natDegree := by
    rw [← hg'.natDegree_map (Int.castRingHom ℂ),hb,rootBlock.degree,hGd]
  rw [hf',hg'']
  exact hex a b F G hF hG hFd hGd hFa hGb hmul

/-- One-variable Hilbert specialization in a prescribed arithmetic
progression. The irreducibility input is the polynomial at parameter zero.
The monic family only needs a meromorphic root labeling near infinity. -/
theorem irreducible_on_line [Nonempty ι] (P : ℕ → ℤ[X]) (hP : PolynomialFamily P)
    (hmon : ∀ n, (P n).Monic)
    (h0 : Irreducible ((P 0).map (algebraMap ℤ ℚ)))
    (z : ℕ → ι → ℂ) (hz : ∀ i, MeromorphicInfinity (fun n => z n i))
    (hsplit : ∀ᶠ n in atTop, (P n).map (Int.castRingHom ℂ) = rootBlock Finset.univ (z n))
    (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧
      Irreducible ((P n).map (algebraMap ℤ ℚ)) ∧
      ((P n).map (algebraMap ℤ ℚ)).natDegree = Fintype.card ι := by
  have hirr := ((hmon 0).map (algebraMap ℤ ℚ)).irreducible_iff_natDegree.mp h0
  exact irreducible_of_exclusion P hP hmon z hz hsplit
    (fun _ _ F G hF hG _ _ _ _ => hirr.2 F G hF hG) r m hm

end SynchronousBinary.Tsirelson.Word
