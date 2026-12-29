import SynchronousBinary.Tsirelson.WordGeneratorSpectralFixed

/-! The field, its derivative, and the rotation term are rational in
the five field coefficients over the field of the physical pair data.
Multiplying all five coefficients scales both the field and the form. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Generator Physical Shift
open scoped Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {n : ℕ} {L : Subfield ℝ} {σ : L ≃ₐ[ℚ] L}

structure FixedInput (σ : L ≃ₐ[ℚ] L) (q : Weights n) (a : Parameters) : Prop extends
    FixedWeights σ q where
  weights : a.w = realW q
  a₂ : Carries σ a.a₂ a.a₂
  a₁ : Carries σ a.a₁ a.a₁
  u : Carries σ a.u a.u
  v : Carries σ a.v a.v
  z : Carries σ a.z a.z

namespace FixedInput
variable {q : Weights n} {a : Parameters} (h : FixedInput σ q a)
include h

lemma sumPair {s : Fin 4 → Rigid.Mat n} (hs : ∀ i, CarriesMat σ (s i) (s i)) :
    CarriesMat σ (a.sumPair s) (a.sumPair s) := by
  rw [Parameters.sumPair,h.weights]
  exact (CarriesMat.smul (h.W 0) (hs 0)).add (CarriesMat.smul (h.W 1) (hs 1))

lemma diffPair {s : Fin 4 → Rigid.Mat n} (hs : ∀ i, CarriesMat σ (s i) (s i))
    (i j : Fin 4) : CarriesMat σ (a.diffPair s i j) (a.diffPair s i j) := by
  rw [Parameters.diffPair,h.weights]
  exact (CarriesMat.smul (h.W i) (hs i)).sub (CarriesMat.smul (h.W j) (hs j))

lemma eval : CarriesMat σ (a.eval (realS q)) (a.eval (realS q)) := by
  have p := h.sumPair h.S
  have d := h.diffPair h.S 0 1
  have g := h.diffPair h.S 2 3
  exact ((((CarriesMat.smul h.a₂ (p.mul p)).add (CarriesMat.smul h.a₁ p)).add
    (CarriesMat.smul h.u d)).add (CarriesMat.smul h.v g)).add
      (CarriesMat.smul h.z ((d.mul g).add (g.mul d)))

lemma derivative {s : Fin 4 → Rigid.Mat n} (hs : ∀ i, CarriesMat σ (s i) (s i)) :
    CarriesMat σ (a.derivative (realS q) s) (a.derivative (realS q) s) := by
  have p := h.sumPair h.S
  have d := h.diffPair h.S 0 1
  have g := h.diffPair h.S 2 3
  have dp := h.sumPair hs
  have dd := h.diffPair hs 0 1
  have dg := h.diffPair hs 2 3
  exact ((((CarriesMat.smul h.a₂ ((dp.mul p).add (p.mul dp))).add
    (CarriesMat.smul h.a₁ dp)).add (CarriesMat.smul h.u dd)).add (CarriesMat.smul h.v dg)).add
    (CarriesMat.smul h.z (((dd.mul g).add (d.mul dg)).add ((dg.mul d).add (g.mul dd))))

lemma form : CarriesForm σ (B q (Generator.T q) a) (B q (Generator.T q) a) := by
  intro i j k l
  have hX : CarriesMat σ (unitAt i j) (unitAt i j) := CarriesMat.unit σ i j
  have hY : CarriesMat σ (unitAt k l) (unitAt k l) := CarriesMat.unit σ k l
  have hZ (u) : CarriesMat σ (Z q (Generator.T q) (unitAt k l) u)
      (Z q (Generator.T q) (unitAt k l) u) := (h.T hY u).bracket (h.S u)
  rw [B_apply,raw,rho]
  refine ((Carries.two σ).mul (hX.mul (h.derivative hZ)).trace).add ?_
  exact Carries.sum _ fun u =>
    (h.W u).mul ((h.T (h.eval.bracket hX) u).mul (hZ u)).trace
end FixedInput

lemma scale_eval (q : Weights n) (t a b u v z : ℝ) :
    (q.parameters (t*a) (t*b) (t*u) (t*v) (t*z)).eval (realS q) =
      t • (q.parameters a b u v z).eval (realS q) := by
  simp only [Weights.parameters,Parameters.eval,Parameters.sumPair,Parameters.diffPair,
    smul_add,smul_smul,mul_assoc]

lemma scale_derivative (q : Weights n) (t a b u v z : ℝ) (s : Fin 4 → Rigid.Mat n) :
    (q.parameters (t*a) (t*b) (t*u) (t*v) (t*z)).derivative (realS q) s =
      t • (q.parameters a b u v z).derivative (realS q) s := by
  simp only [Weights.parameters,Parameters.derivative,Parameters.sumPair,Parameters.diffPair,
    smul_add,smul_smul,mul_assoc]

lemma scale_form (q : Weights n) (T : Gen n) (t a b u v z : ℝ) :
    B q T (q.parameters (t*a) (t*b) (t*u) (t*v) (t*z)) =
      t • B q T (q.parameters a b u v z) := by
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro Y
  have hr (K : Rigid.Mat n) : rho q T (t • K) X Y = t * rho q T K X Y := by
    have hz : rho q T 0 X Y = 0 := by simp [rho,Response.bracket]
    simpa only [hz,zero_add] using rho_perturb q T t 0 K X Y
  change raw q T _ X Y = t * raw q T (q.parameters a b u v z) X Y
  rw [raw,raw,scale_derivative,scale_eval,hr,mul_smul_comm,trace_smul,smul_eq_mul]
  ring

end SynchronousBinary.Tsirelson.Word.Rotation
