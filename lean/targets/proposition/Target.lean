import Mathlib

private abbrev hardinA229585Row (q k : ℕ) := Fin k → Fin q

private def hardinA229585Horizontal : Finset (Fin 7 × Fin 7) :=
  Finset.univ.image fun j : Fin 6 => (j.castSucc, j.succ)

private def hardinA229585Antidiagonal : Finset (Fin 7 × Fin 7) :=
  Finset.univ.image fun j : Fin 6 => (j.succ, j.castSucc)

private def hardinA229585BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : hardinA229585Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

private def hardinA229585TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    hardinA229585Row q k → List (hardinA229585Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      hardinA229585BondDefects V r t + hardinA229585BondDefects H t t +
        hardinA229585TailDefects H V t ts

/-- Count each horizontal bond and each antidiagonal bond between consecutive rows once. -/
private def hardinA229585Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (hardinA229585Row q k) → ℕ
  | [] => 0
  | r :: rs => hardinA229585BondDefects H r r + hardinA229585TailDefects H V r rs

private abbrev hardinA229585CellOrder (n : ℕ) : LinearOrder (Fin n × Fin 7) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

/-- Each smaller colour already occurs at a cell earlier in row-major order. -/
private def hardinA229585Normal {n : ℕ} (A : Fin n × Fin 7 → Fin 3) : Prop :=
  ∀ (i : Fin n × Fin 7) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 7, @LT.lt _ (hardinA229585CellOrder n).toLT j i ∧ A j = b

private instance hardinA229585DecidableNormal {n : ℕ} (A : Fin n × Fin 7 → Fin 3) :
    Decidable (hardinA229585Normal A) := by
  unfold hardinA229585Normal
  change Decidable (∀ (i : Fin n × Fin 7) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 7, finProdFinEquiv j < finProdFinEquiv i ∧ A j = b)
  infer_instance

/-- The number of row-major normalized three-colour arrays with exactly one defect. -/
def hardinA229585Count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin 7 → Fin 3 =>
    hardinA229585Defects hardinA229585Horizontal hardinA229585Antidiagonal
      (List.ofFn fun i j => A (i, j)) = 1 ∧ hardinA229585Normal A).card

/-- The empirical recurrence in OEIS A229585, starting with nine rows. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardinA229585Count (n + 9) : ℤ) = 84 * hardinA229585Count (n + 8) -
      2466 * hardinA229585Count (n + 7) + 31428 * hardinA229585Count (n + 6) -
      206469 * hardinA229585Count (n + 5) + 750384 * hardinA229585Count (n + 4) -
      1513404 * hardinA229585Count (n + 3) + 1574640 * hardinA229585Count (n + 2) -
      656100 * hardinA229585Count (n + 1)
