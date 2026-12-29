import SynchronousBinary.Tsirelson.Threshold
import SynchronousBinary.DiffuseProjectionTraceRange
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! §16.2. Filling spectral atoms to obtain an upper spectral projection
of prescribed trace in a diffuse algebra. Only continuous functional
calculus, range projections and normality on projections are used. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual

open scoped ComplexOrder CStarAlgebra Topology
open Filter TracialPositivePart VonNeumannOrder OperatorSupport VonNeumannProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H)
local notation "A" => N.toStarSubalgebra

def above (X : A) (t : ℝ) : A := support N (X - t • (1 : A))⁺

def atLeast (X : A) (t : ℝ) : A := 1 - above N (-X) (-t)

theorem above_proj (X : A) (t : ℝ) : IsStarProjection (above N X t) :=
  support_isProjection N _

theorem atLeast_proj (X : A) (t : ℝ) : IsStarProjection (atLeast N X t) :=
  (above_proj N _ _).one_sub

theorem above_anti (X : A) (hX : IsSelfAdjoint X) : Antitone (above N X) := by
  intro t u h
  exact leftSupport_mono (((X - u • (1 : A))⁺ : A) : H →L[ℂ] H)
    (((X - t • (1 : A))⁺ : A) : H →L[ℂ] H) (CFC.posPart_nonneg (X - u • (1 : A)))
    (Threshold.shifted_positive_antitone _ hX h)

theorem atLeast_eq (X : A) (t : ℝ) :
    atLeast N X t = 1 - support N (X - t • (1 : A))⁻ := by
  simp only [atLeast, above, neg_smul, ← CFC.posPart_neg, neg_sub, sub_neg_eq_add,
    neg_add_eq_sub]

theorem above_le_atLeast (X : A) (t : ℝ) : above N X t ≤ atLeast N X t := by
  apply ((above_proj N X t).le_iff_mul_eq_left (atLeast_proj N X t)).mpr
  let Y := X - t • (1 : A)
  have h : support N Y⁺ * support N Y⁻ = 0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal ((Y⁺ : A) : H →L[ℂ] H) ((Y⁻ : A) : H →L[ℂ] H)
      ((CFC.posPart_nonneg Y).isSelfAdjoint.map N.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart Y))
  rw [atLeast_eq, above, mul_sub, mul_one, h, sub_zero]

theorem above_mul_of_le (X : A) (hX : IsSelfAdjoint X) {t u : ℝ} (h : t ≤ u) :
    (1 - above N X t) * (X - u • (1 : A))⁺ = 0 := by
  have he := ((above_proj N X u).le_iff_mul_eq_right
    (above_proj N X t)).mp (above_anti N X hX h)
  rw [← support_mul N (X - u • (1 : A))⁺, ← mul_assoc]
  change (1 - above N X t) * above N X u * _ = _
  rw [sub_mul, one_mul, he, sub_self, zero_mul]

theorem atLeast_le_above (X : A) (hX : IsSelfAdjoint X) {t u : ℝ} (h : t < u) :
    atLeast N X u ≤ above N X t := by
  let P := 1 - above N X t
  let Q := atLeast N X u
  have hz (v : ℝ) (ht : t ≤ v) (hu : v ≤ u) : P * (X - v • (1 : A)) * Q = 0 := by
    let Y := X - v • (1 : A)
    have hy : IsSelfAdjoint Y := hX.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
    have hq := congrArg star (above_mul_of_le N (-X) hX.neg (neg_le_neg hu))
    have hneg : -X - -v • (1 : A) = -Y := by unfold Y; rw [neg_smul]; abel
    rw [hneg, CFC.posPart_neg] at hq
    change star (Q * Y⁻) = star (0 : A) at hq
    rw [star_mul, (CFC.negPart_nonneg Y).isSelfAdjoint.star_eq,
      (atLeast_proj N X u).isSelfAdjoint.star_eq, star_zero] at hq
    change P * Y * Q = 0
    rw [← CFC.posPart_sub_negPart Y hy, mul_sub, above_mul_of_le N X hX ht,
      sub_mul, mul_assoc, hq, mul_zero, zero_mul, sub_zero]
  have h0 : (u-t) • (P * Q) = 0 := by
    calc
      _ = P * (X - t • (1 : A)) * Q - P * (X - u • (1 : A)) * Q := by
        rw [← sub_mul, ← mul_sub, sub_sub_sub_cancel_left, ← sub_smul,
          mul_smul_comm, mul_one, smul_mul_assoc]
      _ = 0 := by rw [hz t le_rfl h.le, hz u h.le le_rfl, sub_zero]
  have he := (smul_eq_zero.mp h0).resolve_left (sub_pos.mpr h).ne'
  change (1 - above N X t) * atLeast N X u = 0 at he
  rw [sub_mul, one_mul, sub_eq_zero] at he
  exact ((atLeast_proj N _ _).le_iff_mul_eq_right (above_proj N _ _)).mpr he.symm

theorem above_trace_bound (τ : A →ₚ[ℂ] ℂ) (hn : NormalOnProjections N τ)
    (X : A) (hX : IsSelfAdjoint X) (t c : ℝ)
    (bound : ∀ u > t, (τ (above N X u)).re ≤ c) :
    (τ (above N X t)).re ≤ c := by
  let p (u : ℝ) : Projection N := ⟨above N X u, above_proj N X u⟩
  let S := p '' Set.Ioi t
  have ne : S.Nonempty := (Set.nonempty_Ioi).image _
  have dir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨p (min u v), ⟨_, lt_min (show t < u from hu) (show t < v from hv), rfl⟩, above_anti N X hX (min_le_left _ _),
      above_anti N X hX (min_le_right _ _)⟩
  let P := VonNeumannProjection.join N S
  have hP : (τ P.val).re ≤ c := by
    apply (hn S ne dir).2
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact bound u hu
  have he (u : ℝ) (hu : t < u) : P.val * (X - u • (1 : A))⁺ = (X - u • (1 : A))⁺ := by
    have hp : above N X u ≤ P.val := le_join N S (p u) ⟨u, hu, rfl⟩
    have hmul := ((above_proj N X u).le_iff_mul_eq_right P.property).mp hp
    rw [← support_mul N (X - u • (1 : A))⁺, ← mul_assoc, show P.val *
      support N (X - u • (1 : A))⁺ = _ from hmul]
    rfl
  have cont : Continuous (fun u : ℝ => (X - u • (1 : A))⁺) := by
    have eqc (u : ℝ) : (X - u • (1 : A))⁺ = cfc (·⁺ : ℝ → ℝ) (X - u • (1 : A)) := by
      rw [CFC.posPart_def, cfcₙ_eq_cfc]
    simp_rw [eqc]
    exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (a := fun u : ℝ => X - u • (1 : A))
      (·⁺ : ℝ → ℝ) (by simp) (by fun_prop)
      (fun _ => hX.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))
  have hlim := cont.continuousWithinAt (x := t) (s := Set.Ioi t) |>.tendsto
  have eq : P.val * (X - t • (1 : A))⁺ = (X - t • (1 : A))⁺ := by
    apply tendsto_nhds_unique_of_eventuallyEq (hlim.const_mul P.val) hlim
    exact Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu => he u hu
  have hl : above N X t ≤ P.val :=
    leftSupport_minimal (((X - t • (1 : A))⁺ : A) : H →L[ℂ] H)
      (P.val : H →L[ℂ] H) (P.property.map N.toStarSubalgebra.subtype) (congrArg Subtype.val eq)
  exact (Complex.le_def.mp (τ.monotone hl)).1.trans hP

theorem above_top (X : A) (hX : IsSelfAdjoint X) : above N X ‖X‖ = 0 := by
  have he : X ≤ ‖X‖ • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hX.le_algebraMap_norm_self
  rw [above, (CFC.posPart_eq_zero_iff _
    (hX.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))).mpr (sub_nonpos.mpr he)]
  apply Subtype.ext
  exact leftSupport_zero

theorem atLeast_bot (X : A) (hX : IsSelfAdjoint X) : atLeast N X (-‖X‖) = 1 := by
  rw [atLeast, neg_neg, ← norm_neg X, above_top N _ hX.neg, sub_zero]

theorem quantile (τ : A →ₚ[ℂ] ℂ) (hn : NormalOnProjections N τ)
    (X : A) (hX : IsSelfAdjoint X) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ (τ 1).re) :
    ∃ t : ℝ, (τ (above N X t)).re ≤ a ∧ a ≤ (τ (atLeast N X t)).re := by
  let s := {u : ℝ | a < (τ (above N X u)).re}
  by_cases h : s.Nonempty
  · have hb : BddAbove s := by
      refine ⟨‖X‖, fun u hu => le_of_not_gt fun hlt => ?_⟩
      have e : (τ (above N X u)).re ≤ (τ (above N X ‖X‖)).re :=
        (Complex.le_def.mp (τ.monotone (above_anti N X hX hlt.le))).1
      rw [above_top N X hX, map_zero, Complex.zero_re] at e
      exact (not_lt.mpr (e.trans ha)) hu
    refine ⟨sSup s, above_trace_bound N τ hn X hX _ _ ?_, ?_⟩
    · intro u hu
      exact le_of_not_gt fun hgt => (not_le.mpr hu) (le_csSup hb (show u ∈ s from hgt))
    · have bound : (τ (above N (-X) (-sSup s))).re ≤ (τ 1).re - a := by
        apply above_trace_bound N τ hn (-X) hX.neg
        intro v hv
        obtain ⟨u, hu, hlt⟩ := exists_lt_of_lt_csSup h (show -v < sSup s by linarith)
        have e : (τ (above N X u)).re ≤ (τ (atLeast N X (-v))).re :=
          (Complex.le_def.mp (τ.monotone ((above_anti N X hX hlt.le).trans
            (above_le_atLeast N X (-v))))).1
        rw [atLeast, neg_neg, map_sub, Complex.sub_re] at e
        change a < (τ (above N X u)).re at hu
        linarith
      rw [atLeast, map_sub, Complex.sub_re]
      linarith
  · refine ⟨-‖X‖, le_of_not_gt fun hgt => h ⟨_, hgt⟩, ?_⟩
    rw [atLeast_bot N X hX]
    exact ha'

def Upper (X P : A) : Prop :=
  IsStarProjection P ∧ ∃ t : ℝ, above N X t ≤ P ∧ P ≤ atLeast N X t

theorem upper_one (X : A) (hX : IsSelfAdjoint X) : Upper N X 1 :=
  ⟨IsStarProjection.one _, -‖X‖, (above_proj N _ _).le_one, (atLeast_bot N X hX).symm.le⟩

theorem upper_cut (X P : A) (hX : IsSelfAdjoint X) (hP : Upper N X P) :
    ∃ t : ℝ, P * (X - t • (1 : A)) = (X - t • (1 : A))⁺ := by
  obtain ⟨hp, t, hlo, hhi⟩ := hP
  let Y := X - t • (1 : A)
  have hy : IsSelfAdjoint Y := hX.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have h1 : P * Y⁺ = Y⁺ := by
    have he := ((above_proj N X t).le_iff_mul_eq_right hp).mp hlo
    change P * support N Y⁺ = support N Y⁺ at he
    rw [← support_mul N Y⁺, ← mul_assoc, he]
  have h2 : P * Y⁻ = 0 := by
    have he := (hp.le_iff_mul_eq_left (atLeast_proj N X t)).mp hhi
    rw [atLeast_eq, mul_sub, mul_one, sub_eq_self] at he
    rw [← support_mul N Y⁻, ← mul_assoc, he, zero_mul]
  refine ⟨t, ?_⟩
  change P * Y = Y⁺
  calc
    _ = P * (Y⁺ - Y⁻) := by rw [CFC.posPart_sub_negPart Y hy]
    _ = _ := by rw [mul_sub, h1, h2, sub_zero]

theorem upper_subprojection (τ : A →ₚ[ℂ] ℂ) (hn : NormalOnProjections N τ)
    (hd : Diffuse N) (X : A) (hX : IsSelfAdjoint X) (P : A) (hP : Upper N X P)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ (τ P).re) :
    ∃ Q : A, Upper N X Q ∧ Q ≤ P ∧ (τ Q).re = a := by
  rcases ha'.eq_or_lt with h | h
  · exact ⟨P, hP, le_rfl, h.symm⟩
  obtain ⟨t, hlo, hhi⟩ := quantile N τ hn X hX a ha
    (ha'.trans (Complex.le_def.mp (τ.monotone hP.1.le_one)).1)
  obtain ⟨hp, u, hup, hpu⟩ := hP
  rcases lt_trichotomy t u with htu|htu|htu
  · have he : (τ P).re ≤ (τ (above N X t)).re :=
      (Complex.le_def.mp (τ.monotone (hpu.trans (atLeast_le_above N X hX htu)))).1
    linarith
  · subst u
    obtain ⟨Q, hq, h1, h2, h3⟩ := exists_projection_between N τ hd hn _ _ (above_proj N X t)
      hp hup _ hlo ha'
    exact ⟨Q, ⟨hq, t, h1, h2.trans hpu⟩, h2, by rw [h3, Complex.ofReal_re]⟩
  · obtain ⟨Q, hq, h1, h2, h3⟩ := exists_projection_between N τ hd hn _ _ (above_proj N X t)
      (atLeast_proj N X t) (above_le_atLeast N X t) _ hlo hhi
    exact ⟨Q, ⟨hq, t, h1, h2⟩, h2.trans ((atLeast_le_above N X hX htu).trans hup),
      by rw [h3, Complex.ofReal_re]⟩

/-- Finite nested family of optimizers with prescribed masses, including
zero masses and repeated masses. -/
theorem upper_flag (τ : A →ₚ[ℂ] ℂ) (hn : NormalOnProjections N τ) (hd : Diffuse N)
    (X : A) (hX : IsSelfAdjoint X) {n : ℕ} (a : Fin n → ℝ) (ha : Antitone a)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ (τ 1).re) :
    ∃ Q : Fin n → A, (∀ i, Upper N X (Q i)) ∧ Antitone Q ∧ ∀ i, (τ (Q i)).re = a i := by
  suffices aux : ∀ P : A, Upper N X P → (∀ i, a i ≤ (τ P).re) →
      ∃ Q : Fin n → A, (∀ i, Upper N X (Q i)) ∧ Antitone Q ∧
        (∀ i, (τ (Q i)).re = a i) ∧ ∀ i, Q i ≤ P by
    obtain ⟨Q, hq, hq', he, _⟩ := aux 1 (upper_one N X hX) h1
    exact ⟨Q, hq, hq', he⟩
  clear h1
  induction n with
  | zero =>
    intro P _ _
    exact ⟨fun _ => P, by intro i; exact Fin.elim0 i,
      by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
  | succ n ih =>
    intro P hp hP
    obtain ⟨Q, hq, hqp, hqa⟩ := upper_subprojection N τ hn hd X hX P hp (a 0) (h0 0) (hP 0)
    obtain ⟨R, hr, hr', he, hle⟩ := ih (fun i => a i.succ)
      (fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h)) (fun i => h0 _) Q hq
      (fun i => hqa.symm ▸ ha (Fin.zero_le i.succ))
    refine ⟨Fin.cons Q R, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hq
      | succ i => simpa using hr i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa using hle j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le.mpr (Fin.succ_pos i) hij).elim
        | succ j => simpa using hr' (Fin.succ_le_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact hqa
      | succ i => simpa using he i
    · intro i
      cases i using Fin.cases with
      | zero => exact hqp
      | succ i => simpa using (hle i).trans hqp

end SynchronousBinary.Tsirelson.Dual
