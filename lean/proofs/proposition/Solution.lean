import Target

open Set Filter Topology
open Finset (range range_mono)
open scoped BigOperators Matrix Polynomial

private noncomputable def QGamma.prodRange (q a : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (1 - a * q ^ k)

private noncomputable def QGamma.prodLimit (q a : ℝ) : ℝ :=
  ∏' k : ℕ, (1 - a * q ^ k)

private theorem QGamma.factor_pos {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) (k : ℕ) : 0 < 1 - a * q ^ k := by
  have hp : q ^ k ≤ 1 := pow_le_one₀ hq hq'
  have h : a * q ^ k ≤ a := by simpa using mul_le_mul_of_nonneg_left hp ha
  linarith

private theorem QGamma.prodRange_pos {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) : 0 < QGamma.prodRange q a n :=
  Finset.prod_pos fun k _ => QGamma.factor_pos hq hq' ha ha' k

private theorem QGamma.prodLimit_spec {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 0 ≤ a) (ha' : a < 1) :
    HasProd (fun k : ℕ => 1 - a * q ^ k) (QGamma.prodLimit q a) ∧ 0 < QGamma.prodLimit q a := by
  have hsum : Summable (fun k : ℕ => -(a * q ^ k)) :=
    ((summable_geometric_of_lt_one hq hq').mul_left a).neg
  have hlog : Summable (fun k : ℕ => Real.log (1 - a * q ^ k)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum
  have hp := Real.hasProd_of_hasSum_log (QGamma.factor_pos hq hq'.le ha ha') hlog.hasSum
  refine ⟨hp.multipliable.hasProd, ?_⟩
  unfold QGamma.prodLimit
  rw [hp.tprod_eq]
  exact Real.exp_pos _

private theorem QGamma.prodLimit_le_prodRange {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    QGamma.prodLimit q a ≤ QGamma.prodRange q a n := by
  have hp := (QGamma.prodLimit_spec hq hq' ha ha').1
  apply le_of_tendsto hp.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop n] with m hm
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (range_mono hm)
  · intro k hk
    exact (QGamma.factor_pos hq hq'.le ha ha' k).le
  · intro k hk _
    exact sub_le_self _ (mul_nonneg ha (pow_nonneg hq _))

private noncomputable def ReciprocalQGamma.coeff (q s : ℝ) (n : ℕ) : ℝ :=
  QGamma.prodRange q s n / QGamma.prodRange q q n

private theorem ReciprocalQGamma.coeff_pos {q s : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) : 0 < ReciprocalQGamma.coeff q s n :=
  div_pos (QGamma.prodRange_pos hq hq'.le hs hs' n)
    (QGamma.prodRange_pos hq hq'.le hq hq' n)

private theorem ReciprocalQGamma.coeff_le {q s : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) : ReciprocalQGamma.coeff q s n ≤ (QGamma.prodLimit q q)⁻¹ := by
  unfold ReciprocalQGamma.coeff
  have hprod : QGamma.prodRange q s n ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (QGamma.factor_pos hq hq'.le hs hs' k).le)
      (fun k _ => sub_le_self _ (mul_nonneg hs (pow_nonneg hq _)))
  calc
    _ ≤ 1 / QGamma.prodRange q q n :=
      div_le_div_of_nonneg_right hprod (QGamma.prodRange_pos hq hq'.le hq hq' n).le
    _ ≤ _ := by
      rw [one_div]
      exact inv_anti₀ (QGamma.prodLimit_spec hq hq' hq hq').2
        (QGamma.prodLimit_le_prodRange hq hq' hq hq' n)

private theorem ReciprocalQGamma.coeff_step {q s : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (n : ℕ) : (1 - q ^ (n+1)) * ReciprocalQGamma.coeff q s (n+1) =
      (1 - s * q ^ n) * ReciprocalQGamma.coeff q s n := by
  have hp := (QGamma.prodRange_pos hq hq'.le hq hq' n).ne'
  have hf := (QGamma.factor_pos hq hq'.le hq hq' n).ne'
  unfold ReciprocalQGamma.coeff QGamma.prodRange
  rw [Finset.prod_range_succ (fun k => 1 - s * q ^ k),
    Finset.prod_range_succ (fun k => 1 - q * q ^ k), pow_succ']
  change (1 - q * q ^ n) * ((∏ k ∈ range n, (1 - s * q ^ k)) * (1 - s * q ^ n) /
    (QGamma.prodRange q q n * (1 - q * q ^ n))) =
      (1 - s * q ^ n) * ((∏ k ∈ range n, (1 - s * q ^ k)) / QGamma.prodRange q q n)
  field_simp

private theorem ReciprocalQGamma.series_summable {q s a : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s < 1) (ha : 0 ≤ a)
    (ha' : a < 1) : Summable (fun n : ℕ => ReciprocalQGamma.coeff q s n * a ^ n) := by
  refine ((summable_geometric_of_lt_one ha ha').mul_left (QGamma.prodLimit q q)⁻¹).of_nonneg_of_le
    (fun n => mul_nonneg (ReciprocalQGamma.coeff_pos hq hq' hs hs' n).le (pow_nonneg ha n)) ?_
  exact fun n => mul_le_mul_of_nonneg_right (ReciprocalQGamma.coeff_le hq hq' hs hs' n) (pow_nonneg ha n)

private noncomputable def ReciprocalQGamma.series (q s a : ℝ) : ℝ :=
  ∑' n : ℕ, ReciprocalQGamma.coeff q s n * a ^ n

private theorem ReciprocalQGamma.series_step {q s a : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s < 1) (ha : 0 ≤ a)
    (ha' : a < 1) : (1 - a) * ReciprocalQGamma.series q s a = (1 - s * a) * ReciprocalQGamma.series q s (a * q) := by
  have haq : 0 ≤ a * q := mul_nonneg ha hq
  have haq' : a * q < 1 :=
    (show a * q ≤ a by simpa using mul_le_mul_of_nonneg_left hq'.le ha).trans_lt ha'
  have h := ReciprocalQGamma.series_summable hq hq' hs hs' ha ha'
  have ht := ReciprocalQGamma.series_summable hq hq' hs hs' haq haq'
  have hzero : ReciprocalQGamma.coeff q s 0 = 1 := by simp [ReciprocalQGamma.coeff, QGamma.prodRange]
  have hterm (n : ℕ) :
      ReciprocalQGamma.coeff q s (n + 1) * a ^ (n + 1) =
        ReciprocalQGamma.coeff q s (n + 1) * (a * q) ^ (n + 1) +
        (a * (ReciprocalQGamma.coeff q s n * a ^ n) -
          s * a * (ReciprocalQGamma.coeff q s n * (a * q) ^ n)) := by
    rw [mul_pow, mul_pow]
    linear_combination a ^ (n + 1) * ReciprocalQGamma.coeff_step (s := s) hq hq' n
  have ht' : Summable (fun n : ℕ => ReciprocalQGamma.coeff q s (n + 1) * (a * q) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr ht
  have hdecomp : ReciprocalQGamma.series q s a = ReciprocalQGamma.series q s (a * q) +
      (a * ReciprocalQGamma.series q s a - s * a * ReciprocalQGamma.series q s (a * q)) := by
    unfold ReciprocalQGamma.series
    calc
      _ = 1 + ∑' n : ℕ, ReciprocalQGamma.coeff q s (n + 1) * a ^ (n + 1) := by
        simpa only [Finset.sum_range_one, pow_zero, mul_one, hzero] using (h.sum_add_tsum_nat_add 1).symm
      _ = 1 + (∑' n : ℕ, ReciprocalQGamma.coeff q s (n + 1) * (a * q) ^ (n + 1)) +
          (a * (∑' n : ℕ, ReciprocalQGamma.coeff q s n * a ^ n) -
            s * a * (∑' n : ℕ, ReciprocalQGamma.coeff q s n * (a * q) ^ n)) := by
        simp_rw [hterm]
        rw [ht'.tsum_add ((h.mul_left _).sub (ht.mul_left _)),
          (h.mul_left _).tsum_sub (ht.mul_left _), tsum_mul_left, tsum_mul_left]
        ring
      _ = _ := by
        have htail : 1 + (∑' n : ℕ, ReciprocalQGamma.coeff q s (n + 1) * (a * q) ^ (n + 1)) =
            ∑' n : ℕ, ReciprocalQGamma.coeff q s n * (a * q) ^ n := by
          simpa only [Finset.sum_range_one, pow_zero, mul_one, hzero] using ht.sum_add_tsum_nat_add 1
        rw [htail]
  linear_combination hdecomp

private theorem ReciprocalQGamma.series_zero (q s : ℝ) : ReciprocalQGamma.series q s 0 = 1 := by
  unfold ReciprocalQGamma.series
  rw [tsum_eq_single 0]
  · simp [ReciprocalQGamma.coeff, QGamma.prodRange]
  · intro b hb
    simp [zero_pow hb]

private theorem ReciprocalQGamma.series_tendsto_zero_argument {q s : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    Tendsto (ReciprocalQGamma.series q s) (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
  have hhalf : Summable (fun n : ℕ => ReciprocalQGamma.coeff q s n * (1 / 2 : ℝ) ^ n) :=
    ReciprocalQGamma.series_summable hq hq' hs hs' (by norm_num) (by norm_num)
  have hc : ContinuousOn (ReciprocalQGamma.series q s) (Icc 0 (1 / 2)) := by
    refine continuousOn_tsum ?_ hhalf ?_
    · intro n
      exact (continuous_const.mul (continuous_id.pow n)).continuousOn
    · intro n a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ReciprocalQGamma.coeff_pos hq hq' hs hs' n).le (pow_nonneg ha.1 _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) (ReciprocalQGamma.coeff_pos hq hq' hs hs' n).le
  have ht := hc 0 (show (0 : ℝ) ∈ Icc 0 (1 / 2) from ⟨le_rfl, by norm_num⟩)
  rw [ContinuousWithinAt, ReciprocalQGamma.series_zero] at ht
  exact ht.mono_left (by
    rw [show Icc (0 : ℝ) (1 / 2) = Ici 0 ∩ Iic (1 / 2) by ext; rfl, nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))])


private theorem ReciprocalQGamma.series_eq_ratio {q s t : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    ReciprocalQGamma.series q s t = QGamma.prodLimit q (s * t) / QGamma.prodLimit q t := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hst' : s * t < 1 :=
    (by simpa using mul_le_mul_of_nonneg_right hs'.le ht : s * t ≤ t).trans_lt ht'
  have hfun (n : ℕ) : QGamma.prodRange q t n * ReciprocalQGamma.series q s t =
      QGamma.prodRange q (s * t) n * ReciprocalQGamma.series q s (t * q ^ n) := by
    induction n with
    | zero => simp [QGamma.prodRange]
    | succ n ih =>
      have htn : 0 ≤ t * q ^ n := mul_nonneg ht (pow_nonneg hq _)
      have htn' : t * q ^ n < 1 :=
        (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq'.le) ht :
          t * q ^ n ≤ t).trans_lt ht'
      rw [show QGamma.prodRange q t (n+1) = QGamma.prodRange q t n * (1 - t * q ^ n)
          from Finset.prod_range_succ _ _,
        show QGamma.prodRange q (s*t) (n+1) =
          QGamma.prodRange q (s*t) n * (1 - (s*t) * q ^ n) from Finset.prod_range_succ _ _,
        mul_right_comm, ih, mul_assoc, mul_comm (ReciprocalQGamma.series q s (t * q ^ n)),
        ReciprocalQGamma.series_step hq hq' hs hs' htn htn', pow_succ, ← mul_assoc,
        ← mul_assoc, ← mul_assoc]
  have hzero : Tendsto (fun n : ℕ => t * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq')
      (f := fun _ : ℕ => t)
  have hzero' : Tendsto (fun n : ℕ => t * q ^ n) atTop (𝓝[≥] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall fun n => mul_nonneg ht (pow_nonneg hq n)⟩
  have hl := (QGamma.prodLimit_spec hq hq' ht ht').1.tendsto_prod_nat.mul_const
    (ReciprocalQGamma.series q s t)
  have hr := (QGamma.prodLimit_spec hq hq' hst hst').1.tendsto_prod_nat.mul
    ((ReciprocalQGamma.series_tendsto_zero_argument hq hq' hs hs').comp hzero')
  have he := tendsto_nhds_unique hl (hr.congr fun n => (hfun n).symm)
  apply (eq_div_iff (QGamma.prodLimit_spec hq hq' ht ht').2.ne').2
  simpa only [mul_one, mul_comm (ReciprocalQGamma.series q s t)] using he


open scoped BigOperators Matrix Polynomial

private noncomputable def NewtonKernel.bidiagonal {n : ℕ} (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if i = j then 1 else 0) + (if i.val = j.val + 1 then a else 0)

private theorem NewtonKernel.bidiagonal_minors {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (NewtonKernel.bidiagonal (n := n) a).IsTotallyNonneg := by
  classical
  intro m r c hr hc
  rw [Matrix.det_apply']
  apply Finset.sum_nonneg
  intro σ _
  by_cases h : ∃ i, NewtonKernel.bidiagonal a (r (σ i)) (c i) = 0
  · obtain ⟨i, hi⟩ := h
    simp only [Matrix.submatrix_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  · push Not at h
    have hadj (i : Fin m) :
        (c i).val ≤ (r (σ i)).val ∧ (r (σ i)).val ≤ (c i).val + 1 := by
      have H := h i
      simp only [NewtonKernel.bidiagonal] at H
      by_cases he : r (σ i) = c i
      · simp [he]
      · simp only [he, ite_false, zero_add] at H
        split at H
        · omega
        · exact (H rfl).elim
    have hmono : StrictMono σ := by
      intro i j hij
      by_contra! hle
      have hrev : σ j < σ i := lt_of_le_of_ne hle
        (fun hEq => hij.ne (σ.injective hEq.symm))
      have hrow := hr hrev
      have hcol := hc hij
      have hi := hadj i
      have hj := hadj j
      change (r (σ j)).val < (r (σ i)).val at hrow
      change (c i).val < (c j).val at hcol
      omega
    have hσ : σ = 1 := by
      have hEq : (⟨σ, hmono.le_iff_le⟩ : Fin m ≃o Fin m) = OrderIso.refl _ := Subsingleton.elim _ _
      exact Equiv.ext fun i => congrArg (fun e : Fin m ≃o Fin m => e i) hEq
    subst σ
    have H (i : Fin m) : 0 ≤ NewtonKernel.bidiagonal a (r i) (c i) := by
      unfold NewtonKernel.bidiagonal
      split_ifs <;> positivity
    simpa using Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => H i)

private def NewtonKernel.block {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (C i') j) i

private theorem NewtonKernel.block_minors {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsTotallyNonneg) : (NewtonKernel.block C).IsTotallyNonneg := by
  intro m r c hr hc
  cases m with
  | zero => simp
  | succ m =>
    have rpos {i : Fin (m+1)} (hi : i ≠ 0) : r i ≠ 0 :=
      (Fin.zero_le (r 0) |>.trans_lt (hr (pos_iff_ne_zero.mpr hi))).ne'
    have cpos {i : Fin (m+1)} (hi : i ≠ 0) : c i ≠ 0 :=
      (Fin.zero_le (c 0) |>.trans_lt (hc (pos_iff_ne_zero.mpr hi))).ne'
    by_cases hr0 : r 0 = 0 <;> by_cases hc0 : c 0 = 0
    · let r' (i : Fin m) := (r i.succ).pred (rpos (Fin.succ_ne_zero i))
      let c' (i : Fin m) := (c i.succ).pred (cpos (Fin.succ_ne_zero i))
      have hM : (NewtonKernel.block C).submatrix r c = NewtonKernel.block (C.submatrix r' c') := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [NewtonKernel.block, hr0, hc0]
        · rw [Matrix.submatrix_apply, show c j'.succ = (c' j').succ from (Fin.succ_pred _ _).symm]
          simp [NewtonKernel.block, hr0]
        · rw [Matrix.submatrix_apply, show r i'.succ = (r' i').succ from (Fin.succ_pred _ _).symm]
          simp [NewtonKernel.block, hc0]
        · rw [Matrix.submatrix_apply, show r i'.succ = (r' i').succ from (Fin.succ_pred _ _).symm,
              show c j'.succ = (c' j').succ from (Fin.succ_pred _ _).symm]
          rfl
      rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hTail : (NewtonKernel.block (C.submatrix r' c')).submatrix Fin.succ Fin.succ =
          C.submatrix r' c' := rfl
      simp [Fin.succAbove_zero, hTail, NewtonKernel.block]
      apply hC <;> intro i j hij
      · exact Fin.lt_def.mpr (by
          have H := hr (Fin.succ_lt_succ_iff.mpr hij)
          rw [← Fin.succ_pred (r i.succ) (rpos (Fin.succ_ne_zero i)),
              ← Fin.succ_pred (r j.succ) (rpos (Fin.succ_ne_zero j))] at H
          exact Fin.succ_lt_succ_iff.mp H)
      · exact Fin.lt_def.mpr (by
          have H := hc (Fin.succ_lt_succ_iff.mpr hij)
          rw [← Fin.succ_pred (c i.succ) (cpos (Fin.succ_ne_zero i)),
              ← Fin.succ_pred (c j.succ) (cpos (Fin.succ_ne_zero j))] at H
          exact Fin.succ_lt_succ_iff.mp H)
    · have hn (i : Fin (m+1)) : c i ≠ 0 := fun h =>
        hc0 (le_antisymm (h ▸ hc.monotone (Fin.zero_le i)) (Fin.zero_le _))
      rw [Matrix.det_eq_zero_of_row_eq_zero 0]
      intro j
      rw [Matrix.submatrix_apply, hr0, ← Fin.succ_pred (c j) (hn j)]
      rfl
    · have hn (i : Fin (m+1)) : r i ≠ 0 := fun h =>
        hr0 (le_antisymm (h ▸ hr.monotone (Fin.zero_le i)) (Fin.zero_le _))
      rw [Matrix.det_eq_zero_of_column_eq_zero 0]
      intro i
      rw [Matrix.submatrix_apply, hc0, ← Fin.succ_pred (r i) (hn i)]
      rfl
    · have hrn (i : Fin (m+1)) : r i ≠ 0 := fun h =>
        hr0 (le_antisymm (h ▸ hr.monotone (Fin.zero_le i)) (Fin.zero_le _))
      have hcn (i : Fin (m+1)) : c i ≠ 0 := fun h =>
        hc0 (le_antisymm (h ▸ hc.monotone (Fin.zero_le i)) (Fin.zero_le _))
      let r' (i : Fin (m+1)) := (r i).pred (hrn i)
      let c' (i : Fin (m+1)) := (c i).pred (hcn i)
      have hM : (NewtonKernel.block C).submatrix r c = C.submatrix r' c' := by
        ext i j
        change NewtonKernel.block C (r i) (c j) = C (r' i) (c' j)
        rw [show r i = (r' i).succ from (Fin.succ_pred _ _).symm,
            show c j = (c' j).succ from (Fin.succ_pred _ _).symm]
        rfl
      rw [hM]
      exact hC (rows := r') (cols := c')
        (fun i j hij => Fin.succ_lt_succ_iff.mp (by simpa [r'] using hr hij))
        (fun i j hij => Fin.succ_lt_succ_iff.mp (by simpa [c'] using hc hij))

private noncomputable def NewtonKernel.poly (a : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.range k, (Polynomial.X + Polynomial.C (a r))

private theorem NewtonKernel.poly_succ (a : ℕ → ℝ) (k : ℕ) :
    NewtonKernel.poly a (k+1) =
      NewtonKernel.poly (fun r => a (r+1)) k * (Polynomial.X + Polynomial.C (a 0)) :=
  Finset.prod_range_succ' _ _

private noncomputable def NewtonKernel.coeffs (a : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (NewtonKernel.poly a i).coeff j

private theorem NewtonKernel.coeffs_factor (a : ℕ → ℝ) (n : ℕ) :
    NewtonKernel.coeffs a (n+1) =
      NewtonKernel.block (NewtonKernel.coeffs (fun r => a (r+1)) n) *
        NewtonKernel.bidiagonal (a 0) := by
  classical
  let C := NewtonKernel.block (NewtonKernel.coeffs (fun r => a (r+1)) n)
  have hmul (i j : Fin (n+1)) : (C * NewtonKernel.bidiagonal (n := n+1) (a 0)) i j =
      C i j + ∑ k : Fin (n+1), if k.val = j.val + 1 then C i k * a 0 else 0 := by
    simp only [Matrix.mul_apply, NewtonKernel.bidiagonal, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hjLast (i : Fin (n+1)) :
      (C * NewtonKernel.bidiagonal (n := n+1) (a 0)) i (Fin.last n) = C i (Fin.last n) := by
    rw [hmul]
    have h (k : Fin (n+1)) : ¬ k.val = n + 1 := k.isLt.ne
    simp [h]
  have hjCast (i : Fin (n+1)) (j : Fin n) :
      (C * NewtonKernel.bidiagonal (n := n+1) (a 0)) i j.castSucc = C i j.castSucc + C i j.succ * a 0 := by
    rw [hmul]
    simp only [Fin.val_castSucc, ← Fin.val_succ, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  ext i j
  change NewtonKernel.coeffs a (n+1) i j = (C * NewtonKernel.bidiagonal (n := n+1) (a 0)) i j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [hjLast]
    refine Fin.cases ?_ (fun i' => ?_) i
    · cases n with
      | zero => simp [NewtonKernel.coeffs, NewtonKernel.poly, C, NewtonKernel.block]
      | succ n =>
        change (NewtonKernel.poly a 0).coeff (n+1) = 0
        simp [NewtonKernel.poly, Polynomial.coeff_one]
    · cases n with
      | zero => exact Fin.elim0 i'
      | succ n =>
        change (NewtonKernel.poly a (i'.val+1)).coeff (n+1) =
          (NewtonKernel.poly (fun r => a (r+1)) i').coeff n
        rw [NewtonKernel.poly_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C]
        have hdeg : (NewtonKernel.poly (fun r => a (r+1)) i').natDegree = i'.val := by
          simp [NewtonKernel.poly, Polynomial.natDegree_prod', Polynomial.monic_X_add_C]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt i'.isLt), zero_mul, add_zero]
  · cases n with
    | zero => exact Fin.elim0 j'
    | succ n =>
      rw [hjCast]
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun k => ?_) j'
        · change (NewtonKernel.poly a 0).coeff 0 = 1 + 0 * a 0
          simp [NewtonKernel.poly]
        · change (NewtonKernel.poly a 0).coeff (k.val+1) = 0 + 0 * a 0
          simp [NewtonKernel.poly, Polynomial.coeff_one]
      · refine Fin.cases ?_ (fun k => ?_) j'
        · change (NewtonKernel.poly a (i'.val+1)).coeff 0 =
            0 + (NewtonKernel.poly (fun r => a (r+1)) i').coeff 0 * a 0
          simp [NewtonKernel.poly_succ, mul_add]
        · simp [NewtonKernel.coeffs, NewtonKernel.poly_succ, C, NewtonKernel.block, mul_add,
            Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]


open scoped BigOperators Matrix

private theorem QGamma.sign_square {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> norm_num [h]

private theorem QGamma.rect_det_expand {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ) :
    (A * Bᵀ).det =
      ∑ f : Fin m → Fin N, (A.submatrix id f).det * ∏ i, B i (f i) := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]
  ring

private theorem QGamma.rect_det_symmetrize {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ) :
    (m.factorial : ℝ) * (A * Bᵀ).det =
        ∑ f : Fin m → Fin N, (A.submatrix id f).det * (B.submatrix id f).det := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin m), (A * Bᵀ).det := by simp [Fintype.card_perm]
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin N,
        (A.submatrix id f).det * ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, B (σ i) (f i)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [QGamma.rect_det_expand A B]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) _ _ fun f => ?_
      change (A.submatrix id f).det * (∏ i, B i (f i)) =
        (A.submatrix id (f ∘ σ)).det * ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i, B (σ i) (f (σ i)))
      have hA : A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ := rfl
      have hprod : (∏ i, B (σ i) (f (σ i))) = ∏ i, B i (f i) :=
        Equiv.prod_comp σ (fun i => B i (f i))
      rw [hA, Matrix.det_permute', hprod]
      symm
      calc
        _ = (A.submatrix id f).det *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
              (∏ i, B i (f i)) := by ring
        _ = _ := by rw [QGamma.sign_square, mul_one]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.det_apply' (B.submatrix id f), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq]
      ring


open Set Filter Topology
open scoped BigOperators Matrix

private theorem QGamma.pow_sum_injective (m : ℕ) (x : Fin m → ℝ) (e : Fin m → ℕ)
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) (c : Fin m → ℝ)
    (hzero : ∀ i, (∑ j, c j * x i ^ e j) = 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let f := fun t : ℝ => ∑ j : Fin (n + 1), c j * t ^ (e j - e 0)
    have hf (i : Fin (n + 1)) : f (x i) = 0 := by
      have hx0 : x i ^ e 0 ≠ 0 := (pow_pos (hp i) _).ne'
      apply (mul_left_cancel₀ hx0)
      rw [mul_zero, ← hzero i]
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm (x i ^ e 0) (c j), mul_assoc, ← pow_add,
        Nat.add_sub_of_le (he.monotone (Fin.zero_le j))]
    let d := fun j : Fin n => e j.succ - e 0
    let e' := fun j : Fin n => d j - 1
    let c' := fun j : Fin n => c j.succ * (d j : ℝ)
    have hd j : 0 < d j := Nat.sub_pos_of_lt (he (Fin.succ_pos j))
    have he' : StrictMono e' := by
      intro i j hij
      have h1 := he (Fin.succ_lt_succ_iff.mpr hij)
      have h2 := he (Fin.succ_pos i)
      dsimp [e', d]
      omega
    have hdf (t : ℝ) : HasDerivAt f (∑ j : Fin n, c' j * t ^ e' j) t := by
      have hterms (j : Fin n) :
          HasDerivAt (fun t : ℝ => c j.succ * t ^ d j) (c' j * t ^ e' j) t := by
        simpa [c', e', mul_assoc, id] using
          (((hasDerivAt_id t).pow (d j)).const_mul (c j.succ))
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterms j
      have H := (hasDerivAt_const t (c 0)).add hsum
      convert H using 1
      · ext s
        simp [f, d, Fin.sum_univ_succ]
      · simp
    have hR (i : Fin n) :
        ∃ t ∈ Ioo (x i.castSucc) (x i.succ), (∑ j : Fin n, c' j * t ^ e' j) = 0 := by
      exact exists_hasDerivAt_eq_zero (hx (Fin.castSucc_lt_succ_iff.mpr le_rfl))
        (fun t _ => (hdf t).continuousAt.continuousWithinAt)
        ((hf i.castSucc).trans (hf i.succ).symm) (fun t _ => hdf t)
    choose y hy hroot using hR
    have hymono : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)
    have hypos (i : Fin n) : 0 < y i := (hp i.castSucc).trans (hy i).1
    have hc' := ih y e' hymono hypos he' c' hroot
    have hcs (i : Fin n) : c i.succ = 0 := by
      have h := congrFun hc' i
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (hd i).ne')
    have h0 : c 0 = 0 := by
      simpa [f, Fin.sum_univ_succ, hcs] using hf 0
    funext i
    exact Fin.cases h0 hcs i

private noncomputable def QGamma.powerMatrix {m : ℕ} (x : Fin m → ℝ) (e : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => x i ^ e j

private theorem QGamma.power_det_ne_zero {m : ℕ} {x : Fin m → ℝ} {e : Fin m → ℕ}
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) :
    (QGamma.powerMatrix x e).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hc
  refine QGamma.pow_sum_injective m x e hx hp he c fun i => ?_
  simpa [QGamma.powerMatrix, Matrix.mulVec, dotProduct, mul_comm] using congrFun hz i

private theorem QGamma.power_det_pos (m : ℕ) (x : Fin m → ℝ) (e : Fin m → ℕ)
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) :
    0 < (QGamma.powerMatrix x e).det := by
  induction m with
  | zero => simp
  | succ n ih =>
    let E := fun i : Fin (n + 1) => e i - e 0
    have hE : StrictMono E := by
      intro i j hij
      have hi := he.monotone (Fin.zero_le i)
      have hj := he hij
      dsimp [E]
      omega
    have hnorm : QGamma.powerMatrix x e =
        Matrix.diagonal (fun i => x i ^ e 0) * QGamma.powerMatrix x E := by
      ext i j
      simp only [Matrix.diagonal_mul, QGamma.powerMatrix]
      rw [← pow_add, Nat.add_sub_of_le (he.monotone (Fin.zero_le j))]
    rw [hnorm, Matrix.det_mul, Matrix.det_diagonal]
    apply mul_pos (Finset.prod_pos fun i _ => pow_pos (hp i) _)
    let X (t : ℝ) : Fin (n + 1) → ℝ := Fin.cons t (fun i : Fin n => x i.succ)
    let D := fun t : ℝ => (QGamma.powerMatrix (X t) E).det
    have hmat : Continuous (fun t : ℝ => QGamma.powerMatrix (X t) E) := by
      apply continuous_matrix
      intro i j
      refine Fin.cases ?_ (fun k => ?_) i
      · change Continuous (fun t : ℝ => t ^ E j)
        exact continuous_id.pow _
      · change Continuous (fun _ : ℝ => x k.succ ^ E j)
        exact continuous_const
    have hD : Continuous D := hmat.matrix_det
    have heal (i : Fin n) : E i.succ ≠ 0 :=
      (Nat.sub_pos_of_lt (he (Fin.succ_pos i))).ne'
    have hD0 : 0 < D 0 := by
      have H := ih (fun i : Fin n => x i.succ) (fun j : Fin n => E j.succ)
        (hx.comp Fin.strictMono_succ) (fun i => hp i.succ) (hE.comp Fin.strictMono_succ)
      unfold D
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [QGamma.powerMatrix, X, Fin.cons_zero, E, Nat.sub_self, pow_zero, Fin.val_zero,
        pow_zero, mul_one, one_mul, zero_pow (heal _), mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      convert H using 2
      ext i j
      rfl
    have hX : X (x 0) = x := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hz (t : ℝ) (htt : 0 < t) (htx : t ≤ x 0) : D t ≠ 0 := by
      apply QGamma.power_det_ne_zero (he := hE)
      · exact Fin.strictMono_cons.mpr
          ⟨fun i => htx.trans_lt (hx (Fin.succ_pos i)), hx.comp Fin.strictMono_succ⟩
      · intro i
        exact Fin.cases htt (fun j => hp j.succ) i
    suffices h : 0 < D (x 0) by simpa only [D, hX] using h
    by_contra! h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (hp 0).le hD.continuousOn
      (show (0 : ℝ) ∈ Icc (D (x 0)) (D 0) from ⟨h, hD0.le⟩)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun he => hD0.ne' (he ▸ ht0)
    exact hz t htpos ht.2 ht0

private theorem NewtonKernel.minor_product_nonneg {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ f : Fin m → Fin n, StrictMono f → 0 ≤ (A.submatrix id f).det)
    (hB : ∀ f : Fin m → Fin n, StrictMono f → 0 ≤ (B.submatrix id f).det)
    (f : Fin m → Fin n) : 0 ≤ (A.submatrix id f).det * (B.submatrix id f).det := by
  classical
  by_cases hf : Function.Injective f
  · let σ := Tuple.sort f
    have hsort : StrictMono (f ∘ σ) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
    have h := mul_nonneg (hA (f ∘ σ) hsort) (hB (f ∘ σ) hsort)
    change 0 ≤ ((A.submatrix id f).submatrix id σ).det *
      ((B.submatrix id f).submatrix id σ).det at h
    rwa [Matrix.det_permute', Matrix.det_permute', mul_mul_mul_comm, QGamma.sign_square, one_mul] at h
  · obtain ⟨i, j, heq, hij⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective] using hf
    rw [Matrix.det_zero_of_column_eq hij (M := A.submatrix id f)
      (fun k => by simp [heq]), zero_mul]

private theorem NewtonKernel.det_mul_lower {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ f : Fin m → Fin n, StrictMono f → 0 ≤ (A.submatrix id f).det)
    (hB : ∀ f : Fin m → Fin n, StrictMono f → 0 ≤ (B.submatrix id f).det)
    (f : Fin m → Fin n) :
    (A.submatrix id f).det * (B.submatrix id f).det ≤
      (m.factorial : ℝ) * (A * Bᵀ).det := by
  rw [QGamma.rect_det_symmetrize]
  exact Finset.single_le_sum
    (fun g _ => NewtonKernel.minor_product_nonneg A B hA hB g) (Finset.mem_univ f)

private theorem NewtonKernel.mul_minors {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg := by
  intro m r c hr hc
  let L : Matrix (Fin m) (Fin n) ℝ := A.submatrix r id
  let R : Matrix (Fin m) (Fin n) ℝ := Bᵀ.submatrix c id
  have he : (A * B).submatrix r c = L * Rᵀ := by
    simpa [L, R, ← Matrix.transpose_submatrix] using
      (Matrix.submatrix_mul_equiv A B r (Equiv.refl (Fin n)) c).symm
  rw [he]
  have hl (f : Fin m → Fin n) (hf : StrictMono f) : 0 ≤ (L.submatrix id f).det :=
    hA hr hf
  have hr' (f : Fin m → Fin n) (hf : StrictMono f) : 0 ≤ (R.submatrix id f).det :=
    hB.transpose hc hf
  have h : 0 ≤ (m.factorial : ℝ) * (L * Rᵀ).det := by
    rw [QGamma.rect_det_symmetrize]
    exact Finset.sum_nonneg fun f _ => NewtonKernel.minor_product_nonneg L R hl hr' f
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Nat.factorial_pos m)

private theorem NewtonKernel.coeffs_minors (a : ℕ → ℝ) (ha : ∀ r, 0 ≤ a r) (n : ℕ) :
    (NewtonKernel.coeffs a n).IsTotallyNonneg := by
  induction n generalizing a with
  | zero =>
    have he : NewtonKernel.coeffs a 0 = 0 := Subsingleton.elim _ _
    simp [he]
  | succ n ih =>
    rw [NewtonKernel.coeffs_factor]
    exact NewtonKernel.mul_minors (NewtonKernel.block_minors (ih _ (fun r => ha (r+1))))
      (NewtonKernel.bidiagonal_minors (ha 0))

private theorem NewtonKernel.poly_degree (a : ℕ → ℝ) (k : ℕ) :
    (NewtonKernel.poly a k).natDegree = k := by
  simp [NewtonKernel.poly, Polynomial.natDegree_prod', Polynomial.monic_X_add_C]

private theorem NewtonKernel.poly_monic (a : ℕ → ℝ) (k : ℕ) :
    (NewtonKernel.poly a k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

private theorem NewtonKernel.coeffs_diagonal_minor {m n : ℕ} (a : ℕ → ℝ)
    (d : Fin m → Fin n) (hd : StrictMono d) :
    ((NewtonKernel.coeffs a n).submatrix d d).det = 1 := by
  have htri : ((NewtonKernel.coeffs a n).submatrix d d).IsLowerTriangular := by
    intro i j hij
    change (NewtonKernel.poly a (d i)).coeff (d j) = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [NewtonKernel.poly_degree]
    exact hd hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hone (i : Fin m) : (NewtonKernel.coeffs a n).submatrix d d i i = 1 := by
    change (NewtonKernel.poly a (d i)).coeff (d i) = 1
    have h := NewtonKernel.poly_monic a (d i)
    simpa only [Polynomial.Monic, Polynomial.leadingCoeff, NewtonKernel.poly_degree] using h
  change (∏ i, (NewtonKernel.coeffs a n).submatrix d d i i) = 1
  simp only [hone, Finset.prod_const_one]

private noncomputable def NewtonKernel.evalMatrix {m : ℕ}
    (a : ℕ → ℝ) (x : Fin m → ℝ) (d : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (NewtonKernel.poly a (d j)).eval (x i)

private theorem NewtonKernel.eval_det_pos {m : ℕ}
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (x : Fin m → ℝ) (d : Fin m → ℕ)
    (hx : StrictMono x) (hxp : ∀ i, 0 < x i) (hd : StrictMono d) :
    0 < (NewtonKernel.evalMatrix a x d).det := by
  let n := (Finset.univ.image d).sup id + 1
  have hb (i : Fin m) : d i < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  let e (i : Fin m) : Fin n := ⟨d i, hb i⟩
  have hm : StrictMono e := fun i j hij => hd hij
  let A : Matrix (Fin m) (Fin n) ℝ := fun i k => x i ^ k.val
  let B : Matrix (Fin m) (Fin n) ℝ := (NewtonKernel.coeffs a n).submatrix e id
  have he : NewtonKernel.evalMatrix a x d = A * Bᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    change (NewtonKernel.poly a (d j)).eval (x i) =
      ∑ k : Fin n, x i ^ k.val * (NewtonKernel.poly a (d j)).coeff k
    rw [Polynomial.eval_eq_sum_range' (by simpa [NewtonKernel.poly_degree] using hb j),
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hA (f : Fin m → Fin n) (hf : StrictMono f) : 0 < (A.submatrix id f).det :=
    QGamma.power_det_pos m x (fun j => (f j).val) hx hxp (fun i j hij => hf hij)
  have hB (f : Fin m → Fin n) (hf : StrictMono f) : 0 ≤ (B.submatrix id f).det :=
    NewtonKernel.coeffs_minors a ha n hm hf
  have h := NewtonKernel.det_mul_lower A B (fun f hf => (hA f hf).le) hB e
  change (A.submatrix id e).det * ((NewtonKernel.coeffs a n).submatrix e e).det ≤ _ at h
  rw [NewtonKernel.coeffs_diagonal_minor a e hm, mul_one] at h
  rw [he]
  exact pos_of_mul_pos_right ((hA e hm).trans_le h) (Nat.cast_nonneg _)

private noncomputable def ReciprocalQGamma.shift (q : ℝ) (r : ℕ) : ℝ := (q ^ r)⁻¹ - 1

private noncomputable def ReciprocalQGamma.weight (q : ℝ) (k : ℕ) : ℝ :=
  (∏ r ∈ range k, q ^ r) / QGamma.prodRange q q k

private theorem ReciprocalQGamma.shift_nonneg {q : ℝ} (hq : 0 < q) (hq' : q < 1) (r : ℕ) :
    0 ≤ ReciprocalQGamma.shift q r := by
  apply sub_nonneg.mpr
  simpa using inv_anti₀ (pow_pos hq r) (pow_le_one₀ hq.le hq'.le (n := r))

private theorem ReciprocalQGamma.weight_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) (k : ℕ) :
    0 < ReciprocalQGamma.weight q k :=
  div_pos (Finset.prod_pos fun r _ => pow_pos hq r)
    (QGamma.prodRange_pos hq.le hq'.le hq.le hq' k)

private theorem ReciprocalQGamma.coeff_eval {q : ℝ} (hq : 0 < q) (s : ℝ) (k : ℕ) :
    ReciprocalQGamma.coeff q s k =
      (NewtonKernel.poly (ReciprocalQGamma.shift q) k).eval (1-s) * ReciprocalQGamma.weight q k := by
  unfold ReciprocalQGamma.coeff ReciprocalQGamma.weight
  rw [← mul_div_assoc]
  congr 1
  simp only [NewtonKernel.poly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, QGamma.prodRange, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  unfold ReciprocalQGamma.shift
  field_simp [(pow_pos hq r).ne']
  ring

private noncomputable def ReciprocalQGamma.seriesMatrix {m : ℕ}
    (q : ℝ) (s t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ReciprocalQGamma.series q (s i) (t j)

private theorem ReciprocalQGamma.series_det_pos {m : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (s t : Fin m → ℝ) (hs : StrictAnti s) (ht : StrictMono t)
    (hsp : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i < 1) (htp : ∀ j, 0 < t j) (ht' : ∀ j, t j < 1) :
    0 < (ReciprocalQGamma.seriesMatrix q s t).det := by
  let x : Fin m → ℝ := fun i => 1 - s i
  have hx : StrictMono x := fun i j hij => sub_lt_sub_left (hs hij) 1
  have hxp (i : Fin m) : 0 < x i := sub_pos.mpr (hs' i)
  let A (n : ℕ) : Matrix (Fin m) (Fin n) ℝ := fun i k => ReciprocalQGamma.coeff q (s i) k.val
  let B (n : ℕ) : Matrix (Fin m) (Fin n) ℝ := fun j k => t j ^ k.val
  have hA {n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) : 0 < ((A n).submatrix id f).det := by
    have hEq : (A n).submatrix id f = NewtonKernel.evalMatrix (ReciprocalQGamma.shift q) x
        (fun i => (f i).val) * Matrix.diagonal (fun i => ReciprocalQGamma.weight q (f i).val) := by
      ext i j
      rw [Matrix.mul_diagonal]
      exact ReciprocalQGamma.coeff_eval hq (s i) (f j).val
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos (NewtonKernel.eval_det_pos _ (ReciprocalQGamma.shift_nonneg hq hq') x _ hx hxp
      (fun i j hij => hf hij))
      (Finset.prod_pos fun i _ => ReciprocalQGamma.weight_pos hq hq' (f i).val)
  have hB {n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) : 0 < ((B n).submatrix id f).det :=
    QGamma.power_det_pos m t (fun j => (f j).val) ht htp (fun i j hij => hf hij)
  let lower := ((A m).submatrix id id).det * ((B m).submatrix id id).det
  have hlower : 0 < lower := mul_pos (hA id strictMono_id) (hB id strictMono_id)
  have hbound : ∀ᶠ n in atTop, lower ≤ (m.factorial : ℝ) * (A n * (B n)ᵀ).det := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact NewtonKernel.det_mul_lower (A n) (B n) (fun f hf => (hA f hf).le)
      (fun f hf => (hB f hf).le) (Fin.castLE hn)
  have hlim : Tendsto (fun n => A n * (B n)ᵀ) atTop (𝓝 (ReciprocalQGamma.seriesMatrix q s t)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hEq (n : ℕ) : (A n * (B n)ᵀ) i j =
        ∑ k ∈ range n, ReciprocalQGamma.coeff q (s i) k * t j ^ k := by
      rw [Matrix.mul_apply]
      exact Fin.sum_univ_eq_sum_range (fun k => ReciprocalQGamma.coeff q (s i) k * t j ^ k) n
    simpa only [hEq, ReciprocalQGamma.seriesMatrix, ReciprocalQGamma.series] using
      (ReciprocalQGamma.series_summable hq.le hq' (hsp i) (hs' i) (htp j).le (ht' j)).hasSum.tendsto_sum_nat
  have hlimDet := tendsto_const_nhds.mul
    (continuous_id.matrix_det.continuousAt.tendsto.comp hlim) (f := fun _ : ℕ => (m.factorial : ℝ))
  exact pos_of_mul_pos_right (hlower.trans_le (ge_of_tendsto hlimDet hbound)) (Nat.cast_nonneg _)

noncomputable def ReciprocalQGamma.kernel (q z : ℝ) : ℝ :=
  1 / ((1 - q) ^ (1 - z) * QGamma.prodLimit q q / QGamma.prodLimit q (q ^ z))

private theorem ReciprocalQGamma.factor {q x y : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ReciprocalQGamma.kernel q (x+y) =
      (1-q) ^ (x-1) * (QGamma.prodLimit q q)⁻¹ * (1-q) ^ y * QGamma.prodLimit q (q^x * q^y) := by
  have h := sub_pos.mpr hq'
  unfold ReciprocalQGamma.kernel
  rw [Real.rpow_add hq, show 1 - (x+y) = -(x-1) + -y by ring, Real.rpow_add h,
    Real.rpow_neg h.le, Real.rpow_neg h.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring


theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro q hq hq'
  dsimp only
  intro m _
  let ε : ℝ := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : ℝ)
  refine ⟨ε, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m))) with h | h
    · left
      norm_num [ε, h]
    · right
      norm_num [ε, h]
  intro x y hx hy hxp hyp
  let s : Fin m → ℝ := fun i => q ^ x i
  let t : Fin m → ℝ := fun j => q ^ y j.rev
  have hsp (i : Fin m) : 0 < s i := Real.rpow_pos_of_pos hq _
  have htp (j : Fin m) : 0 < t j := Real.rpow_pos_of_pos hq _
  have hs' (i : Fin m) : s i < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hq hq' (hxp i)
  have ht' (j : Fin m) : t j < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hq hq' (hyp j.rev)
  have hs : StrictAnti s := fun _ _ hij => Real.rpow_lt_rpow_of_exponent_gt hq hq' (hx hij)
  have ht : StrictMono t := fun _ _ hij =>
    Real.rpow_lt_rpow_of_exponent_gt hq hq' (hy (Fin.rev_lt_rev.mpr hij))
  have hSeries := ReciprocalQGamma.series_det_pos hq hq' s t hs ht (fun i => (hsp i).le)
    hs' htp ht'
  let l : Fin m → ℝ := fun i => (1-q) ^ (x i - 1) * (QGamma.prodLimit q q)⁻¹
  let r : Fin m → ℝ := fun j => (1-q) ^ y j.rev * QGamma.prodLimit q (t j)
  have hqsub := sub_pos.mpr hq'
  have hl (i : Fin m) : 0 < l i := mul_pos (Real.rpow_pos_of_pos hqsub _)
    (inv_pos.mpr (QGamma.prodLimit_spec hq.le hq' hq.le hq').2)
  have hr (j : Fin m) : 0 < r j := mul_pos (Real.rpow_pos_of_pos hqsub _)
    (QGamma.prodLimit_spec hq.le hq' (htp j).le (ht' j)).2
  let K : Matrix (Fin m) (Fin m) ℝ := fun i j => ReciprocalQGamma.kernel q (x i + y j)
  change 0 < ε * K.det
  have hK : K.submatrix id Fin.revPerm =
      Matrix.diagonal l * ReciprocalQGamma.seriesMatrix q s t * Matrix.diagonal r := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change ReciprocalQGamma.kernel q (x i + y j.rev) =
      l i * ReciprocalQGamma.series q (s i) (t j) * r j
    rw [ReciprocalQGamma.factor hq hq',
      ReciprocalQGamma.series_eq_ratio hq.le hq' (hsp i).le (hs' i) (htp j).le (ht' j)]
    have hn := (QGamma.prodLimit_spec hq.le hq' (htp j).le (ht' j)).2.ne'
    dsimp only [l, r, s] at *
    change _ = _ * (_ / QGamma.prodLimit q (t j)) * _
    have harg : q ^ x i * q ^ y j.rev = s i * t j := rfl
    rw [harg]
    field_simp
  have hdet := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin m)) K
  change (K.submatrix id Fin.revPerm).det = ε * K.det at hdet
  rw [← hdet, hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => hl i) hSeries) (Finset.prod_pos fun j _ => hr j)
