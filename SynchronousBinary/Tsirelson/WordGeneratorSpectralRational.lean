import SynchronousBinary.Tsirelson.WordGeneratorSpectralForm

/-! Rationality and independence of sign choices in (9.6). Any real
subfield containing the physical inputs and the labeled roots contains
the spectral coefficients. No eigenvector entries need to be adjoined. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Generator Physical Shift
open scoped Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {n : ℕ} {F : Subfield ℝ} {r : Site n → ℝ} {U V K : Rigid.Mat n}

lemma carries_refl_iff {a b : ℝ} : Carries (AlgEquiv.refl : F ≃ₐ[ℚ] F) a b ↔
    a ∈ F ∧ a = b := by
  constructor
  · rintro ⟨c,rfl,rfl⟩
    exact ⟨c.property,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl,rfl⟩

lemma carries_of_mem {a : ℝ} (ha : a ∈ F) : Carries (AlgEquiv.refl : F ≃ₐ[ℚ] F) a a :=
  carries_refl_iff.mpr ⟨ha,rfl⟩

theorem spectral_mem (hi : Function.Injective r) (hu : U * Uᵀ = 1)
    (hd : K * U = U * diagonal r) (B : Form n)
    (hr : ∀ i, r i ∈ F) (hK : ∀ i j, K i j ∈ F)
    (hB : ∀ i j k l, B (unitAt i j) (unitAt k l) ∈ F)
    (o i j : Site n) :
    M B U o i j ∈ F ∧ R B U o i j ∈ F := by
  let φ : F ≃ₐ[ℚ] F := AlgEquiv.refl
  have hK' : CarriesMat φ K K := fun a b => carries_of_mem (hK a b)
  have hB' : CarriesForm φ B B := fun a b c d => carries_of_mem (hB a b c d)
  have hP := carries_projector hi hi hu hu hd hd 1 hK' (fun k => carries_of_mem (hr k))
  exact ⟨(carries_refl_iff.mp (hB'.carries_M hP o i j)).1,
    (carries_refl_iff.mp (hB'.carries_R hP o i j)).1⟩

theorem spectral_congr (hi : Function.Injective r) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hd : K * U = U * diagonal r) (he : K * V = V * diagonal r) (B : Form n)
    (o i j : Site n) :
    M B U o i j = M B V o i j ∧ R B U o i j = R B V o i j := by
  let L : Subfield ℝ := ⊤
  let φ : L ≃ₐ[ℚ] L := AlgEquiv.refl
  have h (x : ℝ) : Carries φ x x := carries_of_mem (by simp [L])
  have hP := carries_projector hi hi hu hv hd he 1 (σ := φ)
    (fun a b => h (K a b)) (fun k => h (r k))
  have hB : CarriesForm φ B B := fun _ _ _ _ => h _
  exact ⟨(carries_refl_iff.mp (hB.carries_M hP o i j)).2,
    (carries_refl_iff.mp (hB.carries_R hP o i j)).2⟩

theorem physical_MR_mem {q : Weights n} {a b u v z : ℝ}
    (hs : q.sign = -1) (hw : ∀ i, realW q i ∈ F)
    (hf : ∀ i, q.first.g i ∈ F) (hg : ∀ i, q.second.g i ∈ F)
    (ha : a ∈ F) (hb : b ∈ F) (hu : u ∈ F) (hv : v ∈ F) (hz : z ∈ F)
    (hr : ∀ i, r i ∈ F) (hi : Function.Injective r) (hU : U * Uᵀ = 1)
    (hd : q.field a b u v z * U = U * diagonal r) (o i j : Site n) :
    let A := B q (Generator.T q) (q.parameters a b u v z)
    M A U o i j ∈ F ∧ R A U o i j ∈ F := by
  let φ : F ≃ₐ[ℚ] F := AlgEquiv.refl
  have hq : FixedWeights φ q := fixedWeights (carries_of_mem (hw 0)) (carries_of_mem (hw 1))
    (carries_of_mem (hw 2)) (carries_of_mem (hw 3)) hs
    (fun i => carries_of_mem (hf i)) (fun i => carries_of_mem (hg i))
  have hp : FixedInput φ q (q.parameters a b u v z) :=
    ⟨hq,rfl,carries_of_mem ha,carries_of_mem hb,carries_of_mem hu,carries_of_mem hv,carries_of_mem hz⟩
  have hk := hp.eval
  rw [q.field_eval] at hk
  exact spectral_mem hi hU hd _ hr (fun i j => (carries_refl_iff.mp (hk i j)).1)
    (fun i j k l => (carries_refl_iff.mp (hp.form i j k l)).1) o i j

end SynchronousBinary.Tsirelson.Word.Rotation
