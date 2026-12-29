import SynchronousBinary.Tsirelson.FiveDefinitions
import SynchronousBinary.Tsirelson.RestrictedClass
import SynchronousBinary.Tsirelson.WordVisible

/-! The source condition used by the deformation argument. The earlier full
amplification test is still a sufficient condition. The new branch only uses
the positive-weight affine test in a fixed factor's class. We do not lift an
exact affine constraint to the individual coordinates of an ultraproduct. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Five
open Restricted Filter MatrixAnalysis VonNeumannFactor
open scoped ComplexOrder CStarAlgebra Topology

abbrev space {I : Type} {m : Moments I} (r : NormalTracialRealization m) : Space.{0} :=
  ⟨r.Hilbert,r.algebra,r.trace,r.normalized,r.cyclic⟩

def Ready (Y : Space.{0}) : Prop :=
  AmplificationTest Y.tr 5 ∨
    ∃ F : Space.{0}, IsFactor F.M ∧ Tests (InClass F) ∧ InClass F Y

variable {X Y Z : Space.{0}}

lemma nested (h : InClass X Y) (g : InClass Y Z) : InClass X Z := by
  obtain ⟨k,hk,U,hU,f⟩ := g
  exact (InClass.ultraproduct (fun i => h.amp (k i) (hk i)) U hU).of_map f

lemma Ready.inClass (h : Ready X) (g : InClass X Y) : Ready Y := by
  rcases h with h | ⟨F,hf,ht,hx⟩
  · exact .inl (g.amplificationTest h)
  exact .inr ⟨F,hf,ht,nested hx g⟩

lemma Ready.amp (h : Ready X) (k : ℕ) (hk : 0 < k) : Ready (X.amp k hk) :=
  h.inClass (InClass.amplifications X k hk)

lemma Ready.of_map (h : Ready X) (f : Maps Y X) : Ready Y :=
  h.inClass ((InClass.refl X).of_map f)

lemma Ready.of_all (h : Tests allTracial) (hf : IsFactor X.M) : Ready X :=
  .inr ⟨X,hf,(fun Y _ => h Y trivial),InClass.refl _⟩

lemma face_iff (P : Fin 5 → X.Alg) (w : Fin 4 → ℝ) (σ t : ℝ) :
    Word.face P w σ t ↔
    (∑ i, w i • ((2:ℝ) • P i.castSucc - 1)) = σ • (1 : X.Alg) + t • P 4 := by
  rw [Word.face,Word.plus,Word.plus,Fin.sum_univ_four]
  simp only [Word.sym,two_smul,add_assoc]

theorem Ready.compare (h : Ready X) (hn : Normal X) (P : Fin 5 → X.Alg)
    (hp : ∀ i, IsStarProjection (P i)) (w : Fin 4 → ℝ) (σ t : ℝ)
    (hw : ∀ i, 0 < w i) (ht : 0 < t) (he : Word.face P w σ t) :
    MatrixApproximable (fun i j => (X.tr (P i * P j)).re) := by
  rcases h with h | ⟨F,_,hF,hX⟩
  · exact (InClass.refl X).test h P hp
  exact hF X hX hn P hp w σ t hw ht ((face_iff P w σ t).mp he)

end SynchronousBinary.Tsirelson.Five
