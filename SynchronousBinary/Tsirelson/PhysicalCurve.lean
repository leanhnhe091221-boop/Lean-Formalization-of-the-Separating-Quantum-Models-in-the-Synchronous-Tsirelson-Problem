import SynchronousBinary.Tsirelson.ContrastScore
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed

/-! The physical first and second variations of §13 along actual curves.
The first derivative only needs the derivative of the sum. The affine
constraint on a neighborhood forces the acceleration sum to vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

variable {d n : ℕ} {t : ℝ}

private lemma trace_deriv {X : ℝ → Mat d} {v : Mat d} (h : HasDerivAt X v t) :
    HasDerivAt (fun u => trace (X u)) (trace v) t :=
  (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private lemma transpose_deriv {X : ℝ → Mat d} {v : Mat d} (h : HasDerivAt X v t) :
    HasDerivAt (fun u => (X u)ᵀ) vᵀ t :=
  (transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private lemma pair_deriv {X Y : ℝ → Mat d} {v w : Mat d}
    (hX : HasDerivAt X v t) (hY : HasDerivAt Y w t) :
    HasDerivAt (fun u => trace (X u * Y u)) (trace (v * Y t) + trace (X t * w)) t := by
  rw [← trace_add]
  exact trace_deriv (hX.fun_mul hY)

private lemma square_deriv {X : ℝ → Mat d} {v : Mat d} (hX : HasDerivAt X v t) :
    HasDerivAt (fun u => trace (X u * X u)) (2 * trace (X t * v)) t := by
  simpa only [trace_mul_comm v (X t),two_mul] using pair_deriv hX hX

private lemma quad_deriv (c : Edges) {D B T R : ℝ → Mat d} {P Q L N : Mat d}
    (hD : HasDerivAt D P t) (hB : HasDerivAt B Q t)
    (hT : HasDerivAt T L t) (hR : HasDerivAt R N t) :
    HasDerivAt (fun u => quad c (D u) (B u) (T u) (R u))
      (diff c (D t) (B t) (T t) (R t) P Q L N) t := by
  have h := ((((( (square_deriv hD).const_mul (leftEdge c / 2)).add
    ((square_deriv hB).const_mul (rightEdge c / 2))).add
    ((pair_deriv hT (hD.fun_add hB)).const_mul (leftCross c))).add
    ((pair_deriv hR (hD.fun_add hB)).const_mul (rightCross c))).add
    ((pair_deriv hT hR).const_mul (mixedCross c))).add
    ((square_deriv (hD.fun_add hB)).const_mul (meanCross c / 2))
  convert h using 1 <;> try rfl
  unfold diff
  ring

private lemma diff_deriv (c : Edges) {D B T R P Q L N : ℝ → Mat d} {P' Q' L' N' : Mat d}
    (hD : HasDerivAt D (P t) t) (hB : HasDerivAt B (Q t) t)
    (hT : HasDerivAt T (L t) t) (hR : HasDerivAt R (N t) t)
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t)
    (hL : HasDerivAt L L' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun u => diff c (D u) (B u) (T u) (R u) (P u) (Q u) (L u) (N u))
      (diff c (D t) (B t) (T t) (R t) P' Q' L' N' +
        2 * quad c (P t) (Q t) (L t) (N t)) t := by
  have h := ((((((pair_deriv hD hP).const_mul (leftEdge c)).add
    ((pair_deriv hB hQ).const_mul (rightEdge c))).add
    (((pair_deriv hT (hP.fun_add hQ)).add (pair_deriv hL (hD.fun_add hB))).const_mul
      (leftCross c))).add
    (((pair_deriv hR (hP.fun_add hQ)).add (pair_deriv hN (hD.fun_add hB))).const_mul
      (rightCross c))).add
    (((pair_deriv hL hR).add (pair_deriv hT hN)).const_mul (mixedCross c))).add
    ((pair_deriv (hD.fun_add hB) (hP.fun_add hQ)).const_mul (meanCross c))
  convert h using 1 <;> try rfl
  unfold diff quad
  ring

private lemma tangent_deriv {X : ℝ → Mat d} {v : Mat d} (h : HasDerivAt X v t)
    (hs : ∀ᶠ u in 𝓝 t, X u * X u = 1) : anti (X t) v = 0 := by
  rw [anti,add_comm]
  exact (h.fun_mul h).unique ((hasDerivAt_const t (1 : Mat d)).congr_of_eventuallyEq hs)

private lemma acceleration_deriv {X Y : ℝ → Mat d} {a : Mat d} (hX : HasDerivAt X (Y t) t)
    (hY : HasDerivAt Y a t) (hs : ∀ᶠ u in 𝓝 t, anti (X u) (Y u) = 0) :
    anti (X t) a + (Y t * Y t + Y t * Y t) = 0 := by
  have h := ((hX.fun_mul hY).fun_add (hY.fun_mul hX)).unique
    ((hasDerivAt_const t (0 : Mat d)).congr_of_eventuallyEq hs)
  rw [anti]
  exact (show _ = _ from by ac_rfl).trans h

private lemma score_deriv (c : Edges) (s : ℝ → Fin 4 → Mat d)
    (v : Fin 4 → Mat d) (hs : ∀ i, HasDerivAt (fun u => s u i) (v i) t)
    (hh : ∀ᶠ u in 𝓝 t, ∀ i, s u i * s u i = 1) :
    HasDerivAt (fun u => symScore c (s u))
      (diff c (s t 0+s t 1) (s t 2+s t 3) (s t 0-s t 1) (s t 2-s t 3)
        (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3)) t := by
  have h := quad_deriv c ((hs 0).fun_add (hs 1)) ((hs 2).fun_add (hs 3))
    ((hs 0).fun_sub (hs 1)) ((hs 2).fun_sub (hs 3))
  exact (h.sub_const ((c 0 1+c 2 3)*trace (1 : Mat d))).congr_of_eventuallyEq
    (hh.mono fun u hu => symScore_eq c (s u) hu)

/-- The multiplier computes first variation for any differentiable
curve whose sum has the specified derivative. -/
theorem symScore_first (c : Edges) (X : Mat (2*n+1)) (s : ℝ → Fin 4 → Mat (2*n+1))
    (h0 : s 0 = sPhys n) (hs : ∀ i, DifferentiableAt ℝ (fun t => s t i) 0)
    (hh : ∀ᶠ t in 𝓝 0, ∀ i, s t i * s t i = 1)
    (hx : HasDerivAt (fun t => ∑ i, s t i) X 0) :
    HasDerivAt (fun t => symScore c (s t)) (trace (KPhys n c * X)) 0 := by
  let v (i : Fin 4) := deriv (fun t => s t i) 0
  have hv (i) : HasDerivAt (fun t => s t i) (v i) 0 := (hs i).hasDerivAt
  have hsum : ∑ i, v i = X := (HasDerivAt.fun_sum (fun i _ => hv i)).unique hx
  have ht (i) : anti (sPhys n i) (v i) = 0 := by
    rw [← h0]
    exact tangent_deriv (hv i) (hh.mono fun _ h => h i)
  have h := score_deriv c s v hv hh
  rw [h0,sPhys_sum_left,sPhys_sum_right,sPhys_dif_left,sPhys_dif_right,phys_diff c v ht,hsum] at h
  exact h

private lemma affine_deriv (X Y : Mat d) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Y + t • X) X u := by
  simpa only [one_smul] using! ((hasDerivAt_id' u).smul_const X).const_add Y

/-- The jet also records a possibly nonzero acceleration of the sum. -/
theorem symScore_jet_general (c : Edges) (X : Mat (2*n+1)) (s : ℝ → Fin 4 → Mat (2*n+1))
    (h0 : s 0 = sPhys n) (hs : ∀ i, ContDiffAt ℝ 2 (fun t => s t i) 0)
    (hh : ∀ᶠ t in 𝓝 0, ∀ i, (s t i)ᵀ = s t i ∧ s t i * s t i = 1)
    (hx : HasDerivAt (fun t => ∑ i, s t i) X 0) :
    ∃ v a, Jet n v a ∧ ∑ i, v i = X ∧
      HasDerivAt (fun t => deriv (fun u => ∑ i, s u i) t) (∑ i, a i) 0 ∧
      HasDerivAt (fun t => symScore c (s t)) (trace (KPhys n c * X)) 0 ∧
      HasDerivAt (deriv (fun t => symScore c (s t))) (Hess n c v a) 0 := by
  let v (t : ℝ) (i : Fin 4) := deriv (fun u => s u i) t
  let a (i : Fin 4) := deriv (fun u => v u i) 0
  have hv : ∀ᶠ t in 𝓝 0, ∀ i, HasDerivAt (fun u => s u i) (v t i) t := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(hs i).eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have hv₀ := hv.self_of_nhds
  have ha (i) : HasDerivAt (fun t => v t i) (a i) 0 :=
    ((hs i).derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hsq : ∀ᶠ t in 𝓝 0, ∀ i, s t i * s t i = 1 := hh.mono fun _ h i => (h i).2
  have ht : ∀ᶠ t in 𝓝 0, ∀ i, anti (s t i) (v t i) = 0 := by
    filter_upwards [hv,eventually_eventually_nhds.mpr hsq] with t ht he
    exact fun i => tangent_deriv (ht i) (he.mono fun _ h => h i)
  have hsum : ∑ i, v 0 i = X := (HasDerivAt.fun_sum fun i _ => hv₀ i).unique hx
  refine ⟨v 0,a,⟨?_,?_,?_⟩,hsum,?_,?_,?_⟩
  · intro i
    exact (transpose_deriv (hv₀ i)).unique
      ((hv₀ i).congr_of_eventuallyEq (hh.mono fun _ h => (h i).1))
  · rw [← h0]
    exact ht.self_of_nhds
  · intro i
    rw [← h0]
    exact acceleration_deriv (hv₀ i) (ha i) (ht.mono fun _ h => h i)
  · apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ha i).congr_of_eventuallyEq
    filter_upwards [hv] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ht i).deriv
  · exact symScore_first c X s h0 (fun i => (hv₀ i).differentiableAt) hsq hx
  · have h := diff_deriv c (P := fun t => v t 0 + v t 1) (Q := fun t => v t 2 + v t 3)
      (L := fun t => v t 0 - v t 1) (N := fun t => v t 2 - v t 3)
      ((hv₀ 0).fun_add (hv₀ 1)) ((hv₀ 2).fun_add (hv₀ 3))
      ((hv₀ 0).fun_sub (hv₀ 1)) ((hv₀ 2).fun_sub (hv₀ 3))
      ((ha 0).fun_add (ha 1)) ((ha 2).fun_add (ha 3))
      ((ha 0).fun_sub (ha 1)) ((ha 2).fun_sub (ha 3))
    rw [h0,sPhys_sum_left,sPhys_sum_right,sPhys_dif_left,sPhys_dif_right] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hv,eventually_eventually_nhds.mpr hsq] with t ht he
    exact (score_deriv c s (v t) ht he).deriv

/-- Differentiating the symmetry and affine sum constraints twice gives
the algebraic jet with the exact numerical second variation. -/
theorem symScore_jet (c : Edges) (X : Mat (2*n+1)) (s : ℝ → Fin 4 → Mat (2*n+1))
    (h0 : s 0 = sPhys n) (hs : ∀ i, ContDiffAt ℝ 2 (fun t => s t i) 0)
    (hh : ∀ᶠ t in 𝓝 0, ∀ i, (s t i)ᵀ = s t i ∧ s t i * s t i = 1)
    (hx : ∀ᶠ t in 𝓝 0, ∑ i, s t i = bPhys n • 1 + t • X) :
    ∃ v a, Jet n v a ∧ ∑ i, v i = X ∧ ∑ i, a i = 0 ∧
      deriv (fun t => symScore c (s t)) 0 = trace (KPhys n c * X) ∧
      deriv (deriv (fun t => symScore c (s t))) 0 = Hess n c v a := by
  obtain ⟨v,a,hjet,hv,ha,hfirst,hsecond⟩ := symScore_jet_general c X s h0 hs hh
    ((affine_deriv X _ 0).congr_of_eventuallyEq hx)
  refine ⟨v,a,hjet,hv,?_,hfirst.deriv,hsecond.deriv⟩
  apply ha.unique
  apply (hasDerivAt_const 0 X).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr hx] with t ht
  exact ((affine_deriv X _ t).congr_of_eventuallyEq ht).deriv

end SynchronousBinary.Tsirelson.Band.Contrast
