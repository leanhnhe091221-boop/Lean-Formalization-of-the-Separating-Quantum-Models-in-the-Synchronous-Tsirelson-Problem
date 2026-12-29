import SynchronousBinary.Tsirelson.FlowSectionConvergence
import SynchronousBinary.Tsirelson.FlowSectionWordGenerator
import SynchronousBinary.Tsirelson.FlowSectionRotate
import SynchronousBinary.Tsirelson.RigidMoving

/-! Continuity of the prescribed generator at any admissible parameter
and in a moving orthogonal eigenbasis. -/

noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson
open Matrix Filter Topology Physical
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

namespace Word.Generator

private theorem edge_convergence {q : ℕ → Rigid.Pair (Rigid.Site n)} {p : Rigid.Pair (Rigid.Site n)}
    (hu : Tendsto (fun k => (q k).u) atTop (𝓝 p.u))
    (hv : Tendsto (fun k => (q k).v) atTop (𝓝 p.v))
    (hx : ∀ i, Tendsto (fun k => (q k).x i) atTop (𝓝 (p.x i)))
    (he : ∀ k, (q k).endpt = p.endpt) (hf : ∀ k, (q k).flip = p.flip)
    (a : Rigid.Site n → ℝ) :
    Tendsto (fun k => Edge.A (q k) a) atTop (𝓝 (Edge.A p a)) ∧
    Tendsto (fun k => Edge.B (q k) a) atTop (𝓝 (Edge.B p a)) := by
  have hdiag (i : Rigid.Site n) : Tendsto (fun k => (q k).f i) atTop (𝓝 (p.f i)) := by
    simp only [Rigid.Pair.f,he]
    by_cases hi : i = p.endpt
    · simp only [if_pos hi]; exact tendsto_const_nhds
    simp only [if_neg hi]
    exact ((((hx i).pow 2).add (hu.pow 2)).sub (hv.pow 2)).div
      ((hu.const_mul 2).mul (hx i)) (mul_ne_zero (mul_ne_zero (by norm_num) p.hu.ne')
        (p.interior_ne_zero hi))
  have hamp (i : Rigid.Site n) : Tendsto (fun k => (q k).g i) atTop (𝓝 (p.g i)) :=
    ((hdiag i).pow 2 |>.const_sub 1).sqrt
  have hz (k : ℕ) : (q k).g p.endpt = 0 := by rw [← he k, Rigid.Pair.g_endpt]
  have hr (i : Rigid.Site n) :
      Tendsto (fun k => Edge.relative (q k) a i) atTop (𝓝 (Edge.relative p a i)) := by
    by_cases hi : i = p.endpt
    · subst i
      simp only [Edge.relative,hz,Rigid.Pair.g_endpt,mul_zero,div_zero]
      exact tendsto_const_nhds
    exact tendsto_const_nhds.div ((hu.const_mul 2).mul (hamp i))
      (mul_ne_zero (mul_ne_zero (by norm_num) p.hu.ne') (p.g_pos hi).ne')
  have hc (i : Rigid.Site n) :
      Tendsto (fun k => Edge.common (q k) a i) atTop (𝓝 (Edge.common p a i)) := by
    by_cases hi : i = p.endpt
    · subst i
      simp only [Edge.common,Edge.relative,hz,Rigid.Pair.g_endpt,mul_zero,div_zero,zero_mul,
        neg_zero,zero_div]
      exact tendsto_const_nhds
    exact (((hu.mul (hr i)).mul (hdiag i)).neg).div (hx i) (p.interior_ne_zero hi)
  constructor
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun k => if (q k).flip i = j then Edge.relative (q k) a i else 0)
      atTop (𝓝 (if p.flip i = j then Edge.relative p a i else 0))
    simp only [hf]
    split <;> first | exact hr _ | exact tendsto_const_nhds
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun k => if (q k).flip i = j then Edge.common (q k) a i else 0)
      atTop (𝓝 (if p.flip i = j then Edge.common p a i else 0))
    simp only [hf]
    split <;> first | exact hc _ | exact tendsto_const_nhds

variable {q : ℕ → Rigid.Weights n} {w : Rigid.Weights n}

theorem T_converges (h : Rigid.Converges q w) (i : Fin 4) (X : Rigid.Mat n) :
    Tendsto (fun k => T (q k) i X) atTop (𝓝 (T w i X)) := by
  obtain ⟨a,b⟩ := edge_convergence (q := fun k => (q k).first) (p := w.first)
    h.u h.v h.coords (fun _ => rfl) (fun _ => rfl) (leftVel n (centered n X))
  obtain ⟨c,d⟩ := edge_convergence (q := fun k => (q k).second) (p := w.second)
    h.w h.z (fun j => h.b.sub (h.coords j)) (fun _ => rfl) (fun _ => rfl)
      (rightVel n (centered n X))
  have j : Tendsto (fun k => J (q k) X) atTop (𝓝 (J w X)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun k => X i j / ((q k).x i - (q k).x j)) atTop
      (𝓝 (X i j / (w.x i - w.x j)))
    by_cases hij : i = j
    · subst j
      simp only [sub_self,div_zero]
      exact tendsto_const_nhds
    exact tendsto_const_nhds.div ((h.coords i).sub (h.coords j)) (sub_ne_zero.mpr
      (w.x_injective.ne hij))
  fin_cases i
  · exact a.add b
  · exact b
  · exact (c.add d).add j
  · exact d.add j


theorem generators_converge (h : Rigid.Converges q w) :
    Generators.Converges atTop (fun k => generators (q k)) (generators w) := by
  obtain ⟨h₁,h₂⟩ := Rigid.pair_converges (q := fun k => (q k).first) (p := w.first)
    h.u h.v h.coords (fun _ => rfl) (fun _ => rfl)
  obtain ⟨h₃,h₄⟩ := Rigid.pair_converges (q := fun k => (q k).second) (p := w.second)
    h.w h.z (fun j => h.b.sub (h.coords j)) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro j
    fin_cases j
    · exact h.u
    · exact h.v
    · exact h.w
    · exact h.z
  · intro j
    have hc : Rigid.MatConverges (fun k => realS (q k) j) (realS w j) := by
      fin_cases j
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (hc a b)
  · intro i j k
    have eb : Matrix.single j k (1:ℂ) = cplx (Matrix.single j k 1) := by
      ext a b
      simp [cplx_apply, Matrix.single_apply, apply_ite ((↑) : ℝ → ℂ)]
    simp only [eb, generators_apply]
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (T_converges h i (Matrix.single j k 1)) a) b)

end Word.Generator

namespace Physical.Generators.Converges
variable {J : Type*} {l : Filter J} {p : J → Block (Rigid.Site n)} {p₀ : Block (Rigid.Site n)}
  {g : ∀ a, Generators (p a)} {g₀ : Generators p₀} {U : J → Rigid.Mat n} {U₀ : Rigid.Mat n}

theorem rotate (h : Generators.Converges l g g₀)
    (hu : ∀ a, (U a)ᵀ * U a = 1) (hu₀ : U₀ᵀ * U₀ = 1) (ht : Tendsto U l (𝓝 U₀)) :
    Generators.Converges l (fun a => (g a).rotate (U a) (hu a)) (g₀.rotate U₀ hu₀) := by
  have hc : Tendsto (fun a => cplx (U a)) l (𝓝 (cplx U₀)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ht i) j)
  have hcT : Tendsto (fun a => cplx (U a)ᵀ) l (𝓝 (cplx U₀ᵀ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ht j) i)
  constructor
  · exact h.weights
  · exact fun i => (hcT.mul (h.anchor i)).mul hc
  · intro i j k
    have ha : Tendsto (fun a => Rotation.act (U a)ᵀ (Matrix.single j k 1)) l
        (𝓝 (Rotation.act U₀ᵀ (Matrix.single j k 1))) := by
      change Tendsto (fun a => cplx (U a)ᵀᵀ * Matrix.single j k 1 * cplx (U a)ᵀ) l
        (𝓝 (cplx U₀ᵀᵀ * Matrix.single j k 1 * cplx U₀ᵀ))
      simp only [transpose_transpose]
      exact (hc.mul tendsto_const_nhds).mul hcT
    exact (hcT.mul (h.op i ha)).mul hc

end Physical.Generators.Converges
end SynchronousBinary.Tsirelson
