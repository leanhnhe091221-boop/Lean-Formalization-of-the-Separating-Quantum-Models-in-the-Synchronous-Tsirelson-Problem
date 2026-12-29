import SynchronousBinary.Tsirelson.BandRestriction
import SynchronousBinary.Tsirelson.BandDiscriminant
import SynchronousBinary.Tsirelson.ResponseContrast

/-! §13 input to §§14–15. The scalar face may be taken over all tracial
models or over a restricted class closed under the penalty arguments. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix Filter Topology Response

abbrev Predicate := ∀ d : ℕ, Response.Data d → Prop

structure FaceRules (F : Predicate) : Prop where
  congr {d : ℕ} {A B : Response.Data d} : F d A →
    (∀ i j, contrast A i j = contrast B i j) → F d B
  restrict {n d : ℕ} (e : Fin n ↪ Fin d) {A : Response.Data d} :
    F d A → F n (pull e A)
  scale {d : ℕ} {A : Response.Data d} {c : ℝ} :
    F d A → 0 < c → F d (fun i j => c * A i j)
  limit {d : ℕ} {A : ℕ → Response.Data d} {M : Response.Data d} :
    (∀ k, F d (A k)) → Tendsto A atTop (𝓝 M) → F d M

theorem universalRules : FaceRules (fun _ => FaceTransfers) where
  congr := fun h => h.congr
  restrict {_ _} e {_} h := face_pull e h
  scale := fun h hc => face_scale h hc
  limit := fun h hl => face_limit h hl

def ChainResponse (F : Predicate) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ z : Param, z.r₁ ≠ z.r₂ →
    (0 < z.r₁ ∧ 0 < z.r₂ ∧ 0 < z.r₃ ∧ 0 < z.r₄) →
    ∀ (v : Family (2*n+1)) (e : Fin (2*n+1) → ℝ),
      Function.Injective e → OrthoRows v → (∀ i, Eig (z.K n) (e i) (v i)) →
      ∃ M : Response.Data (2*n+1), F _ M ∧ ∀ i j, contrast M i j =
        z.Hess n (vecMulVec (v i) (v i) - vecMulVec (v j) (v j))

def MixedLimits (F : Predicate) (C : Moments (Fin 4)) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ γ L : ℝ, 0 < γ → γ < 1 → 20 < L →
    ∃ A : ℕ → Response.Data (slots n m), (∀ k, F _ (A k)) ∧
      ∀ i j, i ≠ j → Tendsto (fun k => A k i j - (L/4+1)) atTop
        (𝓝 (block n m C γ L i j))

end SynchronousBinary.Tsirelson.Band

