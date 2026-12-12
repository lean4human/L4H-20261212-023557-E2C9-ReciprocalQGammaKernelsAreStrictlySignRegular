import Mathlib

def wishpool_target_prop : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    let qPochhammer : ℝ → ℝ :=
      fun a => tprod (fun k : ℕ => 1 - a * q ^ k)
    let qGamma : ℝ → ℝ :=
      fun z => Real.rpow (1 - q) (1 - z) * qPochhammer q /
        qPochhammer (Real.rpow q z)
    ∀ m : ℕ, 0 < m →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ x y : Fin m → ℝ,
          StrictMono x → StrictMono y →
          (∀ i, 0 < x i) → (∀ j, 0 < y j) →
          0 < ε * Matrix.det (fun i j : Fin m => 1 / qGamma (x i + y j))
