import SynchronousBinary.Tsirelson.RigidParameters
import SynchronousBinary.Tsirelson.AppendixAOpen

/-! A local analytic root chart through the actual diagonal field. Its
ordering agrees with the physical chain at the base point. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Filter Topology AppendixA
open Threshold.Physical (Legal)
variable {m : ℕ} {p : Weights m} {j : Fin 8 → ℕ}

def diagPoint (p : Weights m) : Word.GapVector := ![p.v,p.w,p.z,1,-100,0,0,0]

def diagRoots (p : Weights m) (i : Site m) := (p.x i)^2 - 100*p.x i

lemma GoodWeights.pair_ne (hp : GoodWeights p) : p.w ≠ p.z := by
  intro he
  exact hp.g_ne (by rw [Weights.g,he,sub_self])

lemma GoodWeights.diag_match (hp : GoodWeights p) : Matches p (pad8 (diagPoint p)) :=
  ⟨hp.first,rfl,rfl,rfl,hp.sign,hp.pair_ne,rfl,rfl⟩

lemma GoodWeights.no_multiple (hp : GoodWeights p) (k : ℕ) : p.a ≠ k*p.b := by
  rcases k.eq_zero_or_pos with e|h
  · rw [e,Nat.cast_zero,zero_mul]
    exact (add_pos p.hu p.hv).ne'
  intro e
  have ha : p.a ∈ Ends p.u p.v := Or.inl rfl
  apply hp.admissible.1 (2*k) (by omega) (by omega) _ ha _ ha
  rw [e,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma GoodWeights.regular (hp : GoodWeights p) : Regular (dim m) (pad8 (diagPoint p)) := by
  intro i
  have h₀ := hp.no_multiple i
  have h₁ := hp.no_multiple (i+1)
  rw [Nat.cast_succ] at h₁
  rw [realY,realX,hp.diag_match.balance]
  have he : 1 + pad8 (diagPoint p) 0 = p.a := by rw [Weights.a,hp.first]; rfl
  rw [he]
  split <;> constructor <;> intro hz
  · exact h₀ (by linarith)
  · exact h₁ (by linarith)
  · exact h₁ (by linarith)
  · exact h₀ (by linarith)

lemma GoodWeights.strict_least (hp : GoodWeights p) : StrictLeast (diagRoots p) 0 := by
  intro i hi
  apply sub_pos.mp
  simpa only [diagRoots,Word.diagonalGap,←p.x_site,p.x_zero] using p.diag_pos hp.small.le i hi

lemma GoodWeights.diag_charpoly (hp : GoodWeights p) :
    (fieldK (Fin.val : Site m → ℕ) (dim m) (pad8 (diagPoint p))).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (diagRoots p i)) := by
  rw [hp.diag_match.charpoly,←p.field_appendix]
  change (p.field 1 (-100) 0 0 0).charpoly = _
  rw [p.field_diagonal,Matrix.charpoly_diagonal]
  rfl

theorem GoodWeights.diag_branch (hp : GoodWeights p) :
    ∃ r : Word.GapVector → Site m → ℝ, AnalyticAt ℝ r (diagPoint p) ∧
      r (diagPoint p) = diagRoots p ∧ (∀ᶠ x in 𝓝 (diagPoint p), StrictLeast (r x) 0) ∧
      ∀ᶠ x in 𝓝 (diagPoint p), ∀ i,
        (fieldK (Fin.val : Site m → ℕ) (dim m) (pad8 x)).charpoly.eval (r x i) = 0 := by
  have h (i j : Site m) :
      AnalyticAt ℝ (fun y => fieldK Fin.val (dim m) (pad8 y) i j) (diagPoint p) :=
    (RationalAt.field Fin.val (padded_rational _) (size_pos m).ne' hp.regular i j).analytic
  obtain ⟨r,he,hr,hp'⟩ := analytic_roots
    (A := fun y => fieldK (Fin.val : Site m → ℕ) (dim m) (pad8 y)) h
      hp.diag_charpoly (p.diag_inj hp.small.le)
  exact ⟨r,hr,he,least_near hr.continuousAt (he.symm ▸ hp.strict_least),hp'⟩

lemma selected_diag (hj : Legal (Threshold.Physical.dim m) j) {r : Word.GapVector → Site m → ℝ}
    (he : r (diagPoint p) = diagRoots p) :
    selected r (labels hj) (diagPoint p) = diagonalZ p j := by
  funext i
  simp only [selected,he,diagRoots,labels,p.x_zero]
  rfl

end SynchronousBinary.Tsirelson.Rigid
