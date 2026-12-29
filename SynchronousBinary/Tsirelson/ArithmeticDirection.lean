import SynchronousBinary.Tsirelson.WordProgression
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integer directions in Appendix A.3. A nonzero polynomial may encode
any finite family of algebraic exclusions. First find an integral point in
the prescribed coset away from its zero set. From this point take a ray
with integral direction close to the required positive reciprocal vector. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open MvPolynomial Filter Topology

section Algebra

variable {ι : Type*}

/-- Every product of positive arithmetic progressions is Zariski dense. -/
theorem coset_nonzero (b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (P : MvPolynomial ι ℤ) (hP : P ≠ 0) :
    ∃ u : ι → ℕ, eval (fun i => ((b i * u i + 1 : ℕ) : ℤ)) P ≠ 0 := by
  let f (i : ι) (m : ℕ) := ((b i * m + 1 : ℕ) : ℤ)
  have hf (i : ι) : (Set.range (f i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left (hb i) (Nat.add_right_cancel (Int.ofNat_inj.mp h))
  by_contra! he
  apply hP
  apply MvPolynomial.funext_set (fun i => Set.range (f i)) hf
  intro x hx
  have ht (i : ι) : ∃ u, f i u = x i := hx i (Set.mem_univ _)
  choose u hu using ht
  have : (fun i => f i (u i)) = x := funext hu
  rw [← this, map_zero]
  exact he u

/-- An algebraic exclusion valid at the base point remains valid at all
but finitely many natural parameters on any line through that point. -/
theorem line_nonzero (a d : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : eval (fun i => (a i : ℤ)) P ≠ 0) :
    ∀ᶠ n : ℕ in atTop, eval (fun i => ((a i + n * d i : ℕ) : ℤ)) P ≠ 0 := by
  let E : MvPolynomial ι ℤ →+* Polynomial ℤ := eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i : ℤ) + Polynomial.X * Polynomial.C (d i : ℤ))
  have hE (n : ℕ) : (Polynomial.evalRingHom (n : ℤ)).comp E =
      eval (fun i => ((a i + n * d i : ℕ) : ℤ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [E]
    · intro i
      simp [E]
  have hn (n : ℕ) : (E P).eval (n : ℤ) = eval (fun i => ((a i + n * d i : ℕ) : ℤ)) P :=
    DFunLike.congr_fun (hE n) P
  have hne : E P ≠ 0 := by
    intro hz
    have hh := hn 0
    simp [hz] at hh
    exact hP hh.symm
  obtain ⟨M,hM⟩ := (E P).roots.toFinset.finite_toSet.bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_gt_atTop M)]
    with n h
  rw [← hn]
  intro hz
  exact (not_le.mpr h) (hM (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)))

variable [Fintype ι] [DecidableEq ι]

/-- The additional exclusions only rule out parallel pairs of coordinates
of the affine line. -/
private def collisions (b : ι → ℕ) : MvPolynomial ι ℤ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (C (b i : ℤ) * X j - C (b j : ℤ) * X i)

private theorem collisions_ne (b : ι → ℕ) (hb : ∀ i, 0 < b i) :
    collisions b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  have hji := (Finset.mem_erase.mp hj).1
  have h := congrArg (eval fun l => if l = i then (0 : ℤ) else 1) hz
  simp [hji] at h
  exact (hb i).ne' h

private theorem collisions_imp (b d : ι → ℕ)
    (h : eval (fun i => (d i : ℤ)) (collisions b) ≠ 0) :
    ∀ i j, i ≠ j → b i * d j ≠ b j * d i := by
  intro i j hij
  simp only [collisions, map_prod, map_sub, map_mul, eval_C, eval_X] at h
  have ht := Finset.prod_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)) j
    (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
  exact_mod_cast sub_ne_zero.mp ht

end Algebra

/-- The gap determined by threshold n c and length a + n d. -/
theorem tendsto_gap (a d : ℕ) (hd : 0 < d) (c : ℝ) :
    Tendsto (fun n : ℕ => n * c / (↑(a + n * d) : ℝ)) atTop (𝓝 (c / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := (tendsto_const_nhds (x := (a : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv := (tendsto_const_nhds (x := c)).div
    (ht.add (tendsto_const_nhds (x := (d : ℝ)))) (by positivity)
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  push_cast
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp


/-- Approximate an arbitrary positive vector of gaps by a reciprocal vector
of integral direction with all requested congruences and algebraic exclusions. -/
theorem integer_direction {ι : Type*} [Fintype ι]
    (b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (P : MvPolynomial ι ℤ) (hP : P ≠ 0)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (U : Set (ι → ℝ)) (hU : U ∈ 𝓝 z) :
    ∃ (d : ι → ℕ) (c : ℝ), 0 < c ∧ (∀ i, 0 < d i) ∧
      (∀ i, Nat.Coprime (b i) (d i)) ∧
      (∀ i j, i ≠ j → b i * d j ≠ b j * d i) ∧
      eval (fun i => (d i : ℤ)) P ≠ 0 ∧ (fun i => c / d i) ∈ U := by
  classical
  obtain ⟨V,hVU,hV,hzV⟩ := mem_nhds_iff.mp hU
  let f (n : ℕ) (i : ι) := b i * ⌊((b i : ℝ) * z i)⁻¹ * n⌋₊
  have hf (i : ι) : Tendsto (fun n : ℕ => (f n i : ℝ) / n) atTop (𝓝 (z i)⁻¹) := by
    have hi : (0 : ℝ) < b i := by exact_mod_cast hb i
    have hz' := hz i
    have ht := (tendsto_nat_floor_mul_div_atTop
      (a := ((b i : ℝ) * z i)⁻¹) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hm := (tendsto_const_nhds (x := (b i : ℝ))).mul ht
    have he : (b i : ℝ) * ((b i : ℝ) * z i)⁻¹ = (z i)⁻¹ := by field_simp
    simpa only [f, Function.comp_apply, Nat.cast_mul, mul_div_assoc, he] using hm
  have hf' : ∀ᶠ n in atTop, ∀ i, 0 < f n i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(hf i).eventually_const_lt (inv_pos.mpr (hz i))] with n hn
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have hz' : Tendsto (fun n : ℕ => fun i => (n : ℝ) / f n i) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [inv_div, inv_inv] using (hf i).inv₀ (inv_pos.mpr (hz i)).ne'
  obtain ⟨N,⟨hN,hfN⟩,hNV⟩ := (((eventually_gt_atTop (0 : ℕ)).and hf').and
    (hz'.eventually_mem (hV.mem_nhds hzV))).exists
  obtain ⟨u,hu⟩ := coset_nonzero b hb (P * collisions b) (mul_ne_zero hP (collisions_ne b hb))
  let a := fun i => b i * u i + 1
  let d := fun m i => a i + m * f N i
  have ht : Tendsto (fun m : ℕ => fun i => m * (N : ℝ) / d m i) atTop
      (𝓝 fun i => (N : ℝ) / f N i) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_gap (a i) (f N i) (hfN i) N)
  obtain ⟨m,⟨hm,hPV⟩,hmV⟩ := (((eventually_gt_atTop (0 : ℕ)).and
    (line_nonzero a (f N) (P * collisions b) hu)).and (ht.eventually_mem (hV.mem_nhds hNV))).exists
  rw [map_mul] at hPV
  obtain ⟨hp,hs⟩ := mul_ne_zero_iff.mp hPV
  refine ⟨d m, m * (N : ℝ), by positivity, fun i => by unfold d a; omega, ?_,
    collisions_imp b (d m) hs, hp, hVU hmV⟩
  intro i
  have hd : d m i = b i * (u i + m * ⌊((b i : ℝ) * z i)⁻¹ * N⌋₊) + 1 := by
    unfold d a f
    ring
  rw [hd, Nat.coprime_mul_left_add_right]
  exact Nat.coprime_one_right _

end SynchronousBinary.Tsirelson.Word
