import SynchronousBinary.Tsirelson.ArithmeticFactor
import SynchronousBinary.Tsirelson.ArithmeticIndependence

/-! The first irreducible specialization in Appendix A.3. The direction
is fixed. The translations vary in a lattice coset. For each block of
root labels we use only its constant Laurent coefficients in the line
parameter, projected to the rationals. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial

variable {J ι : Type*}

def restrictTo (a d : Parameters J) : RationalParameters J →+* ℚ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i =>
    Polynomial.C (a i : ℚ) + Polynomial.X * Polynomial.C (d i : ℚ))

theorem eval_restrict (a d : Parameters J) (P : RationalParameters J) (n : ℕ) :
    (restrictTo a d P).eval (n : ℚ) = evalAt (affinePoint a d n) P := by
  have h : (evalRingHom (n : ℚ)).comp (restrictTo a d) = evalAt (affinePoint a d n) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [restrictTo,evalAt]
    · intro i
      simp [restrictTo,evalAt,affinePoint]
  exact DFunLike.congr_fun h P

theorem eventually_restrict (a d : Parameters J) (E : RationalParameters J)
    (hE : evalAt a E ≠ 0) :
    ∀ᶠ n in atTop, evalAt (affinePoint a d n) E ≠ 0 := by
  have h : restrictTo a d E ≠ 0 := by
    intro hz
    have hh := eval_restrict a d E 0
    simp [hz,show affinePoint a d 0 = a from _root_.funext fun i => by simp [affinePoint]] at hh
    exact hE hh.symm
  simpa only [eval_restrict] using eventually_nonzero _ h

variable [Fintype ι] [Nonempty ι]


/-- A fixed family of parallel lines. A coefficient which agrees with a
rational polynomial on a line has the stated value at its base. -/
def BlockConstants (z : Parameters J → ℕ → ι → ℂ) : Prop :=
  ∀ (s : Finset ι) (j : ℕ), ∃ c : RationalParameters J,
    ∀ (a : Parameters J) (x : ℚ),
      AtBase (fun n => (rootBlock s (z a n)).coeff j) x → evalAt a c = x

theorem irreducible_coset
    (P : Polynomial (RationalParameters J)) (hP : P.Monic) (hi : Irreducible P)
    (F : Parameters J → ℤ[X]) (hF : ∀ b, (F b).Monic)
    (heval : ∀ b, (F b).map (algebraMap ℤ ℚ) = P.map (evalAt b))
    (d : Parameters J) (z : Parameters J → ℕ → ι → ℂ)
    (hz : ∀ a i, MeromorphicInfinity (fun n => z a n i))
    (hsplit : ∀ a, ∀ᶠ n in atTop,
      (F (affinePoint a d n)).map (Int.castRingHom ℂ) = rootBlock Finset.univ (z a n))
    (hc : BlockConstants z)
    (E : RationalParameters J) (hE : E ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ b : Parameters J, (∀ j, b j ≡ 1 [MOD m]) ∧ evalAt b E ≠ 0 ∧
      Irreducible ((F b).map (algebraMap ℤ ℚ)) ∧
      ((F b).map (algebraMap ℤ ℚ)).natDegree = Fintype.card ι := by
  choose c h using hc
  let Q (s : Finset ι) := monicFrom s.card (c s)
  obtain ⟨a,ha,haE,ha'⟩ := avoid_decompositions P hP hi Q
    (fun s => monicFrom.spec _ _) E hE m hm
  let G := fun n => F (affinePoint a d n)
  have hG : PolynomialFamily G := by
    intro j
    refine ⟨restrictTo a d (P.coeff j),?_⟩
    intro n
    rw [eval_restrict]
    have ht := congrArg (fun p : ℚ[X] => p.coeff j) (heval (affinePoint a d n))
    simpa only [coeff_map,G,algebraMap_int_eq,Int.coe_castRingHom] using ht
  have h0 : (G 0).map (algebraMap ℤ ℚ) = P.map (evalAt a) := by
    unfold G
    rw [heval,show affinePoint a d 0 = a from _root_.funext fun i => by simp [affinePoint]]
  have hex : ∀ (s t : Finset ι) (U V : ℚ[X]), U.Monic → V.Monic →
      U.natDegree = s.card → V.natDegree = t.card →
      FactorAtBase (fun n => rootBlock s (z a n)) U →
      FactorAtBase (fun n => rootBlock t (z a n)) V →
      U * V = (G 0).map (algebraMap ℤ ℚ) → U.natDegree = 0 ∨ V.natDegree = 0 := by
    intro s t U V hU hV hu hv hs ht he
    rw [hu,hv]
    apply ha' s t
    unfold Q
    rw [monicFrom.specialize _ _ hU hu (fun j => h _ _ _ _ (hs j)),
      monicFrom.specialize _ _ hV hv (fun j => h _ _ _ _ (ht j)),he,h0]
  have ht := irreducible_of_exclusion G hG (fun _ => hF _) (z a) (hz a) (hsplit a) hex 0 m hm
  obtain ⟨n,⟨⟨l,hl⟩,hn⟩,he⟩ := (ht.and_eventually (eventually_restrict a d E haE)).exists
  refine ⟨affinePoint a d n,?_,he,hn⟩
  intro j
  have hd : m ∣ n * d j :=
    dvd_mul_of_dvd_left (by rw [hl,zero_add]; exact Nat.dvd_mul_left _ _) _
  simpa [affinePoint] using (ha j).add (Nat.modEq_zero_iff_dvd.mpr hd)

end SynchronousBinary.Tsirelson.Word
