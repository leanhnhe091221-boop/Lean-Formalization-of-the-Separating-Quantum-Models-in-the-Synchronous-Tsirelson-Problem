import SynchronousBinary.Tsirelson.RestrictedDefinitions

/-! The quotient map and trace identities for products of tracial algebras. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter TracialGNS TracialUltrapower
open scoped ComplexOrder ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

universe u

variable (X : ℕ → Space.{u}) (U : Ultrafilter ℕ)

def mk : Sections X →⋆ₐ[ℂ] (product X U).Alg :=
  intoVonNeumann (state X U) (state_cyc X U)

theorem faithful (a : (product X U).Alg) (ha : (product X U).tr (star a*a) = 0) : a = 0 :=
  vonNeumannTrace_faithful _ _ a ha

theorem trace_mk (a : Sections X) : (product X U).tr (mk X U a) = state X U a :=
  vonNeumannTrace_into _ _ _

theorem trace_tendsto (a : Sections X) :
    Tendsto (fun n => (X n).tr (a n)) (U : Filter ℕ) (𝓝 ((product X U).tr (mk X U a))) := by
  rw [trace_mk]
  exact state_tendsto X U a

theorem norm_tendsto (a : Sections X) :
    Tendsto (fun n => ‖(X n).tr.toPreGNS (a n)‖) (U : Filter ℕ)
      (𝓝 ‖(product X U).tr.toPreGNS (mk X U a)‖) := by
  simp only [PositiveLinearMap.preGNS_norm_def]
  have h := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp
    (trace_tendsto X U (star a * a))
  rw [map_mul,map_star] at h
  exact h

theorem mk_eq_zero_iff (a : Sections X) :
    mk X U a = 0 ↔ Tendsto (fun n => ‖(X n).tr.toPreGNS (a n)‖)
      (U : Filter ℕ) (𝓝 0) := by
  constructor
  · intro h
    simpa only [h, map_zero, norm_zero] using norm_tendsto X U a
  · intro h
    apply faithful
    have hz := tendsto_nhds_unique (norm_tendsto X U a) h
    have hsq := (product X U).tr.preGNS_norm_sq ((product X U).tr.toPreGNS (mk X U a))
    simpa only [hz,Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      PositiveLinearMap.ofPreGNS_toPreGNS] using hsq.symm

theorem normal : VonNeumannProjection.NormalOnPositive (product X U).M (product X U).tr :=
  vonNeumannTrace_normal_positive (state X U) (state_cyc X U)

end SynchronousBinary.Tsirelson.Restricted
