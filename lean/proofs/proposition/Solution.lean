import Target

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

private abbrev Fannes.Mat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Fannes.Vec := Fin 3 → ℂ
private def Fannes.u : Fannes.Vec := ![1,0,0]
private noncomputable def Fannes.v : Fin 4 → Fannes.Vec :=
  ![![0,1,0], ![0,3/5,4/5], ![0,0,1], ![0,-(4/5),3/5]]

private def Fannes.outer (v w : Fannes.Vec) : Fannes.Mat := Matrix.vecMulVec v (star w)

private theorem Fannes.outer_mul (v w a b : Fannes.Vec) :
    Fannes.outer v w * Fannes.outer a b =
      (star w ⬝ᵥ a) • Fannes.outer v b := by
  ext i j
  simp only [Fannes.outer, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem Fannes.outer_nonneg (v : Fannes.Vec) : 0 ≤ Fannes.outer v v :=
  (Matrix.posSemidef_vecMulVec_self_star v).nonneg

private theorem Fannes.unit_u : star Fannes.u ⬝ᵥ Fannes.u = 1 := by
  norm_num [Fannes.u, dotProduct, Fin.sum_univ_succ, map_ofNat]

private theorem Fannes.unit_v (i : Fin 4) : star (Fannes.v i) ⬝ᵥ Fannes.v i = 1 := by
  fin_cases i <;> norm_num [Fannes.v, dotProduct, Fin.sum_univ_succ, map_ofNat]

private theorem Fannes.u_v (i : Fin 4) : star Fannes.u ⬝ᵥ Fannes.v i = 0 := by
  fin_cases i <;> norm_num [Fannes.u, Fannes.v, dotProduct, Fin.sum_univ_succ, map_ofNat]

private theorem Fannes.v_u (i : Fin 4) : star (Fannes.v i) ⬝ᵥ Fannes.u = 0 := by
  fin_cases i <;> norm_num [Fannes.u, Fannes.v, dotProduct, Fin.sum_univ_succ, map_ofNat]

private def Fannes.P : Fannes.Mat := Fannes.outer Fannes.u Fannes.u
private noncomputable def Fannes.Q (i : Fin 4) : Fannes.Mat := Fannes.outer (Fannes.v i) (Fannes.v i)
private noncomputable def Fannes.base (i : Fin 4) : Fannes.Mat := Fannes.P + Fannes.Q i
private noncomputable def Fannes.ρ (i : Fin 4) : Fannes.Mat := (1 / 2 : ℝ) • Fannes.base i
private noncomputable def Fannes.s (i j : Fin 4) : ℝ := |(star (Fannes.v i) ⬝ᵥ Fannes.v j).re|

private theorem Fannes.pp : Fannes.P * Fannes.P = Fannes.P := by
  simp [Fannes.P, Fannes.outer_mul, Fannes.unit_u]

private theorem Fannes.qq (i : Fin 4) : Fannes.Q i * Fannes.Q i = Fannes.Q i := by
  simp [Fannes.Q, Fannes.outer_mul, Fannes.unit_v]

private theorem Fannes.pq (i : Fin 4) : Fannes.P * Fannes.Q i = 0 := by
  simp [Fannes.P, Fannes.Q, Fannes.outer_mul, Fannes.u_v]

private theorem Fannes.qp (i : Fin 4) : Fannes.Q i * Fannes.P = 0 := by
  simp [Fannes.P, Fannes.Q, Fannes.outer_mul, Fannes.v_u]

private theorem Fannes.base_sq (i : Fin 4) : Fannes.base i * Fannes.base i = Fannes.base i := by
  simp [Fannes.base, add_mul, mul_add, Fannes.pp, Fannes.pq, Fannes.qp, Fannes.qq]

private theorem Fannes.cross (i j : Fin 4) :
    Fannes.Q i * Fannes.Q j * Fannes.Q i = (Fannes.s i j)^2 • Fannes.Q i := by
  have h (i j : Fin 4) :
      (star (Fannes.v i) ⬝ᵥ Fannes.v j) * (star (Fannes.v j) ⬝ᵥ Fannes.v i) =
        ((Fannes.s i j)^2 : ℝ) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [Fannes.s, Fannes.v, dotProduct, Fin.sum_univ_succ, map_ofNat]
  unfold Fannes.Q
  rw [Fannes.outer_mul, Matrix.smul_mul, Fannes.outer_mul, smul_smul, h]
  rfl

private theorem Fannes.base_cross (i j : Fin 4) :
    Fannes.base i * Fannes.base j * Fannes.base i =
      Fannes.P + (Fannes.s i j)^2 • Fannes.Q i := by
  simp only [Fannes.base, add_mul, mul_add, Fannes.pp, Fannes.pq, Fannes.qp, zero_add, add_zero]
  rw [Matrix.mul_assoc (Fannes.Q i) (Fannes.Q j) Fannes.P, Fannes.qp, mul_zero,
    add_zero, Fannes.cross]

private theorem Fannes.trace_p : Fannes.P.trace = 1 := by
  simpa only [Fannes.P, Fannes.outer, Matrix.trace_vecMulVec, dotProduct, mul_comm] using Fannes.unit_u

private theorem Fannes.trace_q (i : Fin 4) : (Fannes.Q i).trace = 1 := by
  simpa only [Fannes.Q, Fannes.outer, Matrix.trace_vecMulVec, dotProduct, mul_comm] using Fannes.unit_v i

private theorem Fannes.state (i : Fin 4) : (Fannes.ρ i).PosSemidef ∧ (Fannes.ρ i).trace = 1 := by
  refine ⟨?_, ?_⟩
  · exact ((Fannes.outer_nonneg Fannes.u).posSemidef.add
      (Fannes.outer_nonneg (Fannes.v i)).posSemidef).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · rw [Fannes.ρ, Matrix.trace_smul, Fannes.base, Matrix.trace_add, Fannes.trace_p, Fannes.trace_q]
    norm_num [Complex.real_smul]

private theorem Fannes.state_root (i : Fin 4) :
    CFC.sqrt (Fannes.ρ i) = Real.sqrt (1 / 2) • Fannes.base i := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by norm_num),
      Fannes.base_sq, Fannes.ρ]
  · apply Matrix.PosSemidef.nonneg
    exact ((Fannes.outer_nonneg Fannes.u).posSemidef.add
      (Fannes.outer_nonneg (Fannes.v i)).posSemidef).smul (Real.sqrt_nonneg _)

private theorem Fannes.sandwich_root (i j : Fin 4) :
    CFC.sqrt (CFC.sqrt (Fannes.ρ i) * Fannes.ρ j * CFC.sqrt (Fannes.ρ i)) =
      (1 / 2 : ℝ) • (Fannes.P + Fannes.s i j • Fannes.Q i) := by
  rw [Fannes.state_root, Fannes.ρ]
  apply CFC.sqrt_unique
  · have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show Real.sqrt (1 / 2) * ((1 / 2) * Real.sqrt (1 / 2)) = (1 / 2 : ℝ) * (1 / 2) by
      linear_combination (1 / 2 : ℝ) * hsq, Fannes.base_cross]
    congr 1
    simp [add_mul, mul_add, smul_smul,
      Fannes.pp, Fannes.qp, Fannes.pq, Fannes.qq, pow_two]
  · apply Matrix.PosSemidef.nonneg
    exact ((Fannes.outer_nonneg Fannes.u).posSemidef.add
      ((Fannes.outer_nonneg (Fannes.v i)).posSemidef.smul (abs_nonneg _))).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem Fannes.fidelity_value (i j : Fin 4) :
    (CFC.sqrt (CFC.sqrt (Fannes.ρ i) * Fannes.ρ j * CFC.sqrt (Fannes.ρ i))).trace.re =
      (1 + Fannes.s i j) / 2 := by
  rw [Fannes.sandwich_root, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    Fannes.trace_p, Fannes.trace_q]
  simp [Complex.real_smul]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hpsd := h 3 Fannes.ρ (fun _ => 1 / 4) (by decide) Fannes.state
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_succ])
  simp only [Fannes.fidelity_value] at hpsd
  have hneg := hpsd.dotProduct_mulVec_nonneg ![1,-1,1,-1]
  have hroot : Real.sqrt (1 / 4 * (1 / 4)) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  simp only [dotProduct, Matrix.mulVec, hroot] at hneg
  norm_num [Fin.sum_univ_succ, Fannes.s, Fannes.v, dotProduct, Complex.nonneg_iff,
    map_ofNat] at hneg
  linarith
