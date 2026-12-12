-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsWidth7.HardinA229585Strip

open private hardinA229585Horizontal hardinA229585Antidiagonal
  hardinA229585BondDefects hardinA229585TailDefects hardinA229585Defects from Target

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects defects)
open D5.S3.StatisticalMechanics.Potts.StripDefectsWidth7
open HardinA229585StripData

private theorem hardin_bondDefects_eq (E : Finset (Fin 7 × Fin 7))
    (r t : Fin 7 → Fin 3) :
    hardinA229585BondDefects E r t = bondDefects E r t := by
  unfold hardinA229585BondDefects bondDefects
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, eq_comm]

private theorem hardin_defects_eq (H V : Finset (Fin 7 × Fin 7))
    (rows : List (Fin 7 → Fin 3)) :
    hardinA229585Defects H V rows = defects H V rows := by
  induction rows with
  | nil =>
    simp only [hardinA229585Defects, defects]
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp only [hardinA229585Defects, hardinA229585TailDefects, defects,
        DefectTransfer.tailDefects, hardin_bondDefects_eq, Nat.add_zero]
    | cons t ts =>
      simpa only [hardinA229585Defects, hardinA229585TailDefects, defects,
        DefectTransfer.tailDefects, hardin_bondDefects_eq, Nat.add_assoc] using
        congrArg (fun count => bondDefects H r r + (bondDefects V r t + count)) ih

private theorem hardin_count_eq (n : ℕ) :
    hardinA229585Count n = HardinA229585Strip.a n := by
  have horizontal_eq : hardinA229585Horizontal = horizontal := by decide +kernel
  have antidiagonal_eq : hardinA229585Antidiagonal = antidiagonal := by decide +kernel
  unfold hardinA229585Count HardinA229585Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, horizontal_eq, antidiagonal_eq,
    hardin_defects_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin_count_eq] using HardinA229585Strip.result n
