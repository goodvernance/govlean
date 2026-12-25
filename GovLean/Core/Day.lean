/-!
# Calendar days

Statutory windows ("not less than 10 nor more than 60 days before") are arithmetic on
calendar days, so a day is an integer: days since 1970-01-01 in the Gregorian calendar.
-/

namespace GovLean

/-- A calendar day, counted from 1970-01-01. -/
structure Day where
  n : Int
deriving DecidableEq, Repr, Inhabited

namespace Day

instance : LE Day := ⟨fun a b => a.n ≤ b.n⟩
instance : LT Day := ⟨fun a b => a.n < b.n⟩
instance (a b : Day) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.n ≤ b.n))
instance (a b : Day) : Decidable (a < b) := inferInstanceAs (Decidable (a.n < b.n))

theorem le_def {a b : Day} : a ≤ b ↔ a.n ≤ b.n := Iff.rfl
theorem lt_def {a b : Day} : a < b ↔ a.n < b.n := Iff.rfl

/-- Gregorian date to day number. -/
def ymd (y m d : Nat) : Day :=
  let y' : Int := if m ≤ 2 then (y : Int) - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  ⟨era * 146097 + doe - 719468⟩

/-- Day number back to `(year, month, day)`. -/
def toYMD (x : Day) : Int × Int × Int :=
  let z := x.n + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- The same date `k` years later; 29 February becomes 1 March in a common year. -/
def addYears (x : Day) (k : Nat) : Day :=
  let (y, m, d) := x.toYMD
  ymd (y.toNat + k) m.toNat d.toNat

/-- `a.until b` is the number of days from `a` to `b` (negative if `b` is earlier). -/
def «until» (a b : Day) : Int := b.n - a.n

/-- `d` falls at least `lo` and at most `hi` days before `target`. -/
def Within (d target : Day) (lo hi : Int) : Prop := lo ≤ d.until target ∧ d.until target ≤ hi

instance (d t : Day) (lo hi : Int) : Decidable (Within d t lo hi) :=
  inferInstanceAs (Decidable (_ ∧ _))

example : ymd 1970 1 1 = ⟨0⟩ := by decide
example : ymd 2000 3 1 = ⟨11017⟩ := by decide
example : (ymd 2024 2 28).until (ymd 2024 3 1) = 2 := by decide   -- leap year
example : (ymd 2023 2 28).until (ymd 2023 3 1) = 1 := by decide
example : (ymd 1900 2 28).until (ymd 1900 3 1) = 1 := by decide   -- not a leap year

example : (ymd 2024 2 29).toYMD = (2024, 2, 29) := by decide
example : (ymd 1999 12 31).toYMD = (1999, 12, 31) := by decide
example : (ymd 2023 1 10).addYears 3 = ymd 2026 1 10 := by decide
example : (ymd 2025 1 10).addYears 3 = ymd 2028 1 10 := by decide
example : (ymd 2024 2 29).addYears 1 = ymd 2025 3 1 := by decide

end Day
end GovLean
