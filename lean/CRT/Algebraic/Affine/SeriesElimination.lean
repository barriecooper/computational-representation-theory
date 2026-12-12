module

public import CRT.Algebraic.Affine.PathBoundary

@[expose] public section

namespace Incidence.AffineGraph

noncomputable section

def seriesConductance (a b : ℝ) : ℝ := a*b/(a+b)

theorem seriesConductance_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < seriesConductance a b := div_pos (mul_pos ha hb) (add_pos ha hb)

theorem seriesConductance_assoc (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    seriesConductance (seriesConductance a b) c =
      seriesConductance a (seriesConductance b c) := by
  have hab : 0 < a+b := add_pos ha hb
  have hbc : 0 < b+c := add_pos hb hc
  have hleft : 0 < seriesConductance a b+c :=
    add_pos (seriesConductance_pos a b ha hb) hc
  have hright : 0 < a+seriesConductance b c :=
    add_pos ha (seriesConductance_pos b c hb hc)
  apply (div_eq_div_iff hleft.ne' hright.ne').mpr
  unfold seriesConductance
  field_simp [hab.ne',hbc.ne']
  ring

def threeEdgePath : Graph (Fin 4) (Fin 3) := ⟨Fin.castSucc,Fin.succ⟩

theorem threeEdgePath_energy (a b c x u v z : ℝ) :
    threeEdgePath.energy (![a,b,c] : Fin 3 → ℝ) (![x,u,v,z] : Fin 4 → ℝ) =
      a*(u-x)^2+b*(v-u)^2+c*(z-v)^2 := by
  simp [Graph.energy, pairing, Graph.deltaOver, threeEdgePath, Fin.sum_univ_succ]
  ring

private theorem scalar_series_square (a b x u z : ℝ) (h : 0 < a+b) :
    a*(u-x)^2+b*(z-u)^2 =
      seriesConductance a b*(z-x)^2+(a+b)*(u-(a*x+b*z)/(a+b))^2 := by
  rw [← path_energy, path_elimination _ _ _ _ _ h]
  rfl

theorem threeEdgePath_eliminate_left (a b c x u v z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let d := seriesConductance a b
    threeEdgePath.energy (![a,b,c] : Fin 3 → ℝ) (![x,u,v,z] : Fin 4 → ℝ) =
      seriesConductance d c*(z-x)^2 +
        (d+c)*(v-(d*x+c*z)/(d+c))^2 +
        (a+b)*(u-(a*x+b*v)/(a+b))^2 := by
  intro d
  rw [threeEdgePath_energy, scalar_series_square a b x u v (add_pos ha hb)]
  change d*(v-x)^2 + (a+b)*(u-(a*x+b*v)/(a+b))^2 + c*(z-v)^2 = _
  rw [add_right_comm, scalar_series_square d c x v z (add_pos (seriesConductance_pos a b ha hb) hc)]

theorem threeEdgePath_eliminate_right (a b c x u v z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let d := seriesConductance b c
    threeEdgePath.energy (![a,b,c] : Fin 3 → ℝ) (![x,u,v,z] : Fin 4 → ℝ) =
      seriesConductance a d*(z-x)^2 +
        (a+d)*(u-(a*x+d*z)/(a+d))^2 +
        (b+c)*(v-(b*u+c*z)/(b+c))^2 := by
  intro d
  rw [threeEdgePath_energy, add_assoc, scalar_series_square b c u v z (add_pos hb hc)]
  change a*(u-x)^2 + (d*(z-u)^2 + (b+c)*(v-(b*u+c*z)/(b+c))^2) = _
  rw [← add_assoc, scalar_series_square a d x u z (add_pos ha (seriesConductance_pos b c hb hc))]

theorem threeEdgePath_minimum (a b c x z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃! uv : ℝ × ℝ, threeEdgePath.energy (![a,b,c] : Fin 3 → ℝ)
      (![x,uv.1,uv.2,z] : Fin 4 → ℝ) = seriesConductance (seriesConductance a b) c*(z-x)^2 := by
  let d := seriesConductance a b
  let v₀ := (d*x+c*z)/(d+c)
  let u₀ := (a*x+b*v₀)/(a+b)
  refine ⟨(u₀,v₀), ?_, ?_⟩
  · change threeEdgePath.energy (![a,b,c] : Fin 3 → ℝ) (![x,u₀,v₀,z] : Fin 4 → ℝ) = _
    rw [threeEdgePath_eliminate_left a b c x u₀ v₀ z ha hb hc]
    change seriesConductance d c*(z-x)^2+(d+c)*(v₀-v₀)^2+(a+b)*(u₀-u₀)^2 = _
    ring
  · rintro ⟨u,v⟩ h
    rw [threeEdgePath_eliminate_left a b c x u v z ha hb hc] at h
    change seriesConductance d c*(z-x)^2+(d+c)*(v-v₀)^2+
      (a+b)*(u-(a*x+b*v)/(a+b))^2 = seriesConductance d c*(z-x)^2 at h
    have h₁ : 0 < d+c := add_pos (seriesConductance_pos a b ha hb) hc
    have h₂ : 0 < a+b := add_pos ha hb
    have hv : v = v₀ := by
      by_contra hn
      have hp := mul_pos h₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      have hq := mul_nonneg h₂.le (sq_nonneg (u-(a*x+b*v)/(a+b)))
      linarith
    subst v
    have hu : u = u₀ := by
      by_contra hn
      have hp := mul_pos h₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      change seriesConductance d c*(z-x)^2+(d+c)*(v₀-v₀)^2+
        (a+b)*(u-u₀)^2 = _ at h
      rw [sub_self, zero_pow (by decide), mul_zero, add_zero] at h
      linarith
    rw [hu]

end

end Incidence.AffineGraph
